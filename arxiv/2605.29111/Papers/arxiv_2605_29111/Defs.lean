module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander P. Mangerel, "On a conjecture of
   Goldmakher", arXiv:2605.29111, https://arxiv.org/abs/2605.29111. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Pretentious.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Zeta

import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Nat.Factorization.PrimePow

/-!
# Core Definitions and Elementary Convolution Estimate for Goldmakher's Conjecture

Foundational arithmetic definitions, conjecture statements, and the elementary Dirichlet-convolution
comparison for Section 1 of Alexander P. Mangerel, *"On a conjecture of Goldmakher"*
(`arXiv:2605.29111`):

* `Papers.arxiv_2605_29111.ofPrimes`: construction of a complex-valued completely multiplicative
  arithmetic function from its values at primes, with prime evaluation, complete multiplicativity,
  $1$-boundedness, and prime-agreement uniqueness.
* `Papers.arxiv_2605_29111.IsOneBoundedCompMult`: the class $\mathcal{F}$ of $1$-bounded,
  completely multiplicative arithmetic functions, with global and initial-segment uniqueness from
  prime values.
* `Papers.arxiv_2605_29111.logPartialSum`, `Papers.arxiv_2605_29111.partialSum`,
  `Papers.arxiv_2605_29111.avgPartialSum`, `Papers.arxiv_2605_29111.primeReSum`,
  `Papers.arxiv_2605_29111.smoothNumbersFinset`, and
  `Papers.arxiv_2605_29111.smoothLogPartialSum`: logarithmic and unweighted partial sums $L_f(x)$,
  $M_h(x)$, $\tilde{M}_h(x)$, the prime real-part sum $\mathcal{R}_f(x)$, and $y$-smooth logarithmic
  partial sums.
* `Papers.arxiv_2605_29111.GoldmakherConjecture` and
  `Papers.arxiv_2605_29111.AltGoldmakherConjecture`: formal statements of Goldmakher's conjecture
  and its $y = x$ Dirichlet-convolution consequence.
* `Papers.arxiv_2605_29111.norm_logPartialSum_sub_avgPartialSum_le`: the elementary bound
  $\|L_f(x) - \tilde{M}_{1 \ast f}(x)\| \le 1$ for $1$-bounded arithmetic functions $f$ and
  $x \ge 1$.

## Main declarations

* `Papers.arxiv_2605_29111.ofPrimes`, `Papers.arxiv_2605_29111.ofPrimes_apply_of_ne_zero`,
  `Papers.arxiv_2605_29111.ofPrimes_one`, `Papers.arxiv_2605_29111.ofPrimes_prime`,
  `Papers.arxiv_2605_29111.isCompletelyMultiplicative_ofPrimes`,
  `Papers.arxiv_2605_29111.norm_ofPrimes_le_one`,
  `Papers.arxiv_2605_29111.ofPrimes_eq_of_eq_on_primes`
* `Papers.arxiv_2605_29111.IsOneBoundedCompMult`,
  `Papers.arxiv_2605_29111.isOneBoundedCompMult_ofPrimes`,
  `Papers.arxiv_2605_29111.IsOneBoundedCompMult.eq_of_eq_on_primes`,
  `Papers.arxiv_2605_29111.IsOneBoundedCompMult.eq_on_Icc_of_eq_on_primes`
* `Papers.arxiv_2605_29111.logPartialSum`, `Papers.arxiv_2605_29111.partialSum`,
  `Papers.arxiv_2605_29111.avgPartialSum`, `Papers.arxiv_2605_29111.primeReSum`,
  `Papers.arxiv_2605_29111.smoothNumbersFinset`,
  `Papers.arxiv_2605_29111.smoothLogPartialSum`,
  `Papers.arxiv_2605_29111.smoothLogPartialSum_self_eq_logPartialSum`
* `Papers.arxiv_2605_29111.GoldmakherConjecture`,
  `Papers.arxiv_2605_29111.AltGoldmakherConjecture`
* `Papers.arxiv_2605_29111.norm_logPartialSum_sub_avgPartialSum_le`

## Source correspondence

Corresponds to Section 1 of `GoldConjV3.tex`:
* `conj:Gold`: `Papers.arxiv_2605_29111.GoldmakherConjecture`
* `eq:triv`: `Papers.arxiv_2605_29111.norm_logPartialSum_sub_avgPartialSum_le`
* `conj:altGold`: `Papers.arxiv_2605_29111.AltGoldmakherConjecture`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_29111

open Complex Finset
open scoped BigOperators

/-! ### Completely Multiplicative Functions from Primes and the Class $\mathcal{F}$ -/

/-- The completely multiplicative arithmetic function `ℕ → ℂ` vanishing at `0` and taking value
`g p` at each prime `p`. -/
noncomputable def ofPrimes (g : ℕ → ℂ) : ArithmeticFunction ℂ where
  toFun n := if n = 0 then 0 else n.factorization.prod fun p k ↦ g p ^ k
  map_zero' := ite_eq_left rfl

/-- Definitional unfolding of `ofPrimes`. -/
theorem ofPrimes_def (g : ℕ → ℂ) :
    ofPrimes g =
      ⟨fun n ↦ if n = 0 then 0 else n.factorization.prod fun p k ↦ g p ^ k,
        ite_eq_left rfl⟩ :=
  rfl

/-- Evaluation of `ofPrimes g` at a nonzero natural number `n`. -/
theorem ofPrimes_apply_of_ne_zero (g : ℕ → ℂ) {n : ℕ} (hn : n ≠ 0) :
    ofPrimes g n = n.factorization.prod fun p k ↦ g p ^ k :=
  ite_eq_right hn

/-- At `1`, `ofPrimes g` evaluates to `1`. -/
@[simp]
theorem ofPrimes_one (g : ℕ → ℂ) : ofPrimes g 1 = 1 := by
  rw [ofPrimes_apply_of_ne_zero g one_ne_zero, Nat.factorization_one, Finsupp.prod_zero_index]

/-- At any prime `p`, `ofPrimes g` evaluates to `g p`. -/
@[simp]
theorem ofPrimes_prime (g : ℕ → ℂ) {p : ℕ} (hp : p.Prime) : ofPrimes g p = g p := by
  simp [ofPrimes_apply_of_ne_zero g hp.ne_zero, hp.factorization, Finsupp.prod_single_index]

/-- For any `g : ℕ → ℂ`, `ofPrimes g` is completely multiplicative. -/
theorem isCompletelyMultiplicative_ofPrimes (g : ℕ → ℂ) :
    (ofPrimes g).IsCompletelyMultiplicative := by
  refine ArithmeticFunction.IsCompletelyMultiplicative.iff_ne_zero.mpr ⟨ofPrimes_one g, ?_⟩
  intro m n hm hn
  rw [ofPrimes_apply_of_ne_zero g (mul_ne_zero hm hn), ofPrimes_apply_of_ne_zero g hm,
    ofPrimes_apply_of_ne_zero g hn, Nat.factorization_mul hm hn]
  exact Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)

/-- If `‖g p‖ ≤ 1` for every prime `p`, then `‖ofPrimes g n‖ ≤ 1` for all `n : ℕ`. -/
theorem norm_ofPrimes_le_one {g : ℕ → ℂ} (hg : ∀ p : ℕ, p.Prime → ‖g p‖ ≤ 1) (n : ℕ) :
    ‖ofPrimes g n‖ ≤ 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [ofPrimes_apply_of_ne_zero g hn, Finsupp.prod, norm_prod]
    refine Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun p hp ↦ ?_
    rw [norm_pow]
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (Nat.support_factorization n ▸ hp)
    exact pow_le_one₀ (norm_nonneg _) (hg p hp_prime)

/-- Two arithmetic functions `ofPrimes g₁` and `ofPrimes g₂` agree everywhere if `g₁` and `g₂`
agree on all primes. -/
theorem ofPrimes_eq_of_eq_on_primes {g₁ g₂ : ℕ → ℂ}
    (h : ∀ p : ℕ, p.Prime → g₁ p = g₂ p) : ofPrimes g₁ = ofPrimes g₂ := by
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [ofPrimes_apply_of_ne_zero g₁ hn, ofPrimes_apply_of_ne_zero g₂ hn]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    dsimp only
    rw [h p (Nat.prime_of_mem_primeFactors (Nat.support_factorization n ▸ hp))]

/-- Predicate characterizing $1$-bounded, completely multiplicative complex-valued arithmetic
functions (the class $\mathcal{F}$). -/
def IsOneBoundedCompMult (f : ArithmeticFunction ℂ) : Prop :=
  f.IsCompletelyMultiplicative ∧ ∀ n, ‖f n‖ ≤ 1

/-- Definitional unfolding of `IsOneBoundedCompMult`. -/
theorem isOneBoundedCompMult_def (f : ArithmeticFunction ℂ) :
    IsOneBoundedCompMult f = (f.IsCompletelyMultiplicative ∧ ∀ n, ‖f n‖ ≤ 1) :=
  rfl

/-- Characterization of `IsOneBoundedCompMult`. -/
@[simp, grind =]
theorem isOneBoundedCompMult_iff {f : ArithmeticFunction ℂ} :
    IsOneBoundedCompMult f ↔ f.IsCompletelyMultiplicative ∧ ∀ n, ‖f n‖ ≤ 1 :=
  Iff.rfl

/-- If `‖g p‖ ≤ 1` for every prime `p`, then `ofPrimes g` belongs to `IsOneBoundedCompMult`. -/
theorem isOneBoundedCompMult_ofPrimes {g : ℕ → ℂ}
    (hg : ∀ p : ℕ, p.Prime → ‖g p‖ ≤ 1) : IsOneBoundedCompMult (ofPrimes g) :=
  ⟨isCompletelyMultiplicative_ofPrimes g, norm_ofPrimes_le_one hg⟩

/-- Two `1`-bounded completely multiplicative arithmetic functions that agree on all primes are
equal. -/
theorem IsOneBoundedCompMult.eq_of_eq_on_primes {f₁ f₂ : ArithmeticFunction ℂ}
    (hf₁ : IsOneBoundedCompMult f₁) (hf₂ : IsOneBoundedCompMult f₂)
    (h : ∀ p : ℕ, p.Prime → f₁ p = f₂ p) : f₁ = f₂ := by
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [hf₁.1.isMultiplicative.multiplicative_factorization f₁ hn,
      hf₂.1.isMultiplicative.multiplicative_factorization f₂ hn]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    dsimp only
    rw [hf₁.1.map_pow, hf₂.1.map_pow,
      h p (Nat.prime_of_mem_primeFactors (Nat.support_factorization n ▸ hp))]

/-- Two `1`-bounded completely multiplicative arithmetic functions that agree on all primes `p ≤ x`
agree on all integers `n ∈ Finset.Icc 1 ⌊x⌋₊`. -/
theorem IsOneBoundedCompMult.eq_on_Icc_of_eq_on_primes {f₁ f₂ : ArithmeticFunction ℂ}
    (hf₁ : IsOneBoundedCompMult f₁) (hf₂ : IsOneBoundedCompMult f₂) {x : ℝ}
    (h : ∀ p : ℕ, p.Prime → (p : ℝ) ≤ x → f₁ p = f₂ p) :
    ∀ n ∈ Finset.Icc 1 ⌊x⌋₊, f₁ n = f₂ n := by
  intro n hn
  rcases Finset.mem_Icc.mp hn with ⟨hn1, hnx⟩
  have hn0 : n ≠ 0 := by omega
  have hx0 : 0 ≤ x := by
    by_contra hx
    push Not at hx
    rw [Nat.floor_of_nonpos hx.le] at hnx
    omega
  have hnx_real : (n : ℝ) ≤ x := (Nat.le_floor_iff hx0).mp hnx
  rw [hf₁.1.isMultiplicative.multiplicative_factorization f₁ hn0,
    hf₂.1.isMultiplicative.multiplicative_factorization f₂ hn0]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  dsimp only
  have hp_mem : p ∈ n.primeFactors := Nat.support_factorization n ▸ hp
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hp_le_n : p ≤ n := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp_mem)
  have hp_le_x : (p : ℝ) ≤ x := (Nat.cast_le.mpr hp_le_n).trans hnx_real
  rw [hf₁.1.map_pow, hf₂.1.map_pow, h p hp_prime hp_le_x]

/-! ### Partial Sums, Smooth Logarithmic Sums, and Conjecture Statements -/

/-- The logarithmically-weighted partial sum $L_f(x) = \sum_{1 \le n \le x} \frac{f(n)}{n}$. -/
noncomputable def logPartialSum (f : ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n / (n : ℂ)

/-- Definitional unfolding of `logPartialSum`. -/
theorem logPartialSum_def (f : ℕ → ℂ) (x : ℝ) :
    logPartialSum f x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n / (n : ℂ) :=
  rfl

/-- The unweighted partial sum $M_h(x) = \sum_{1 \le n \le x} h(n)$. -/
noncomputable def partialSum (h : ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, h n

/-- Definitional unfolding of `partialSum`. -/
theorem partialSum_def (h : ℕ → ℂ) (x : ℝ) :
    partialSum h x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, h n :=
  rfl

/-- The averaged partial sum $\tilde{M}_h(x) = \frac{1}{x} M_h(x)$. -/
noncomputable def avgPartialSum (h : ℕ → ℂ) (x : ℝ) : ℂ :=
  partialSum h x / (x : ℂ)

/-- Definitional unfolding of `avgPartialSum`. -/
theorem avgPartialSum_def (h : ℕ → ℂ) (x : ℝ) :
    avgPartialSum h x = partialSum h x / (x : ℂ) :=
  rfl

/-- The prime real-part sum $\mathcal{R}_f(x) = \sum_{p \le x} \frac{\mathrm{Re}(f(p))}{p}$. -/
noncomputable def primeReSum (f : ℕ → ℂ) (x : ℝ) : ℝ :=
  ∑ p ∈ Pretentious.primesInRange 0 x, (f p).re / (p : ℝ)

/-- Definitional unfolding of `primeReSum`. -/
theorem primeReSum_def (f : ℕ → ℂ) (x : ℝ) :
    primeReSum f x = ∑ p ∈ Pretentious.primesInRange 0 x, (f p).re / (p : ℝ) :=
  rfl

/-- The finite set of $y$-smooth positive integers $n \le x$. -/
noncomputable def smoothNumbersFinset (x y : ℝ) : Finset ℕ :=
  @Finset.filter ℕ (fun n ↦ ∀ p : ℕ, p.Prime → p ∣ n → (p : ℝ) ≤ y)
    (Classical.decPred _) (Finset.Icc 1 ⌊x⌋₊)

/-- Definitional unfolding of `smoothNumbersFinset`. -/
theorem smoothNumbersFinset_def (x y : ℝ) :
    smoothNumbersFinset x y =
      @Finset.filter ℕ (fun n ↦ ∀ p : ℕ, p.Prime → p ∣ n → (p : ℝ) ≤ y)
        (Classical.decPred _) (Finset.Icc 1 ⌊x⌋₊) :=
  rfl

/-- Membership characterization for `smoothNumbersFinset`. -/
@[simp, grind =]
theorem mem_smoothNumbersFinset {x y : ℝ} {n : ℕ} :
    n ∈ smoothNumbersFinset x y ↔
      n ∈ Finset.Icc 1 ⌊x⌋₊ ∧ ∀ p : ℕ, p.Prime → p ∣ n → (p : ℝ) ≤ y := by
  rw [smoothNumbersFinset_def, @Finset.mem_filter]

/-- The $y$-smooth logarithmically-weighted partial sum
$\sum_{n \le x,\, p \mid n \Rightarrow p \le y} \frac{f(n)}{n}$. -/
noncomputable def smoothLogPartialSum (f : ℕ → ℂ) (x y : ℝ) : ℂ :=
  ∑ n ∈ smoothNumbersFinset x y, f n / (n : ℂ)

/-- Definitional unfolding of `smoothLogPartialSum`. -/
theorem smoothLogPartialSum_def (f : ℕ → ℂ) (x y : ℝ) :
    smoothLogPartialSum f x y = ∑ n ∈ smoothNumbersFinset x y, f n / (n : ℂ) :=
  rfl

/-- For `1 ≤ x`, the `x`-smooth logarithmic partial sum up to `x` equals `logPartialSum f x`. -/
theorem smoothLogPartialSum_self_eq_logPartialSum (f : ℕ → ℂ) {x : ℝ} (hx : 1 ≤ x) :
    smoothLogPartialSum f x x = logPartialSum f x := by
  rw [smoothLogPartialSum_def, logPartialSum_def]
  congr 1
  ext n
  rw [mem_smoothNumbersFinset, Finset.mem_Icc, and_iff_left_iff_imp]
  rintro ⟨hn1, hnx⟩ p _ hpn
  have hx0 : 0 ≤ x := le_trans zero_le_one hx
  have hpn_le : (p : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.le_of_dvd (by omega) hpn)
  exact hpn_le.trans ((Nat.le_floor_iff hx0).mp hnx)

/-- Goldmakher's conjecture: for every $1$-bounded completely multiplicative function $f$, there
exists $C > 0$ such that for all $1 \le y \le x$,
$\|L_f(x, y)\| \le C (1 + (\log y) e^{-\mathbb{D}(f, 1; y)^2})$. -/
def GoldmakherConjecture : Prop :=
  ∀ (f : ArithmeticFunction ℂ), IsOneBoundedCompMult f →
    ∃ C > 0, ∀ {x y : ℝ}, 1 ≤ y → y ≤ x →
      ‖smoothLogPartialSum f x y‖ ≤
        C * (1 + Real.log y * Real.exp (-Pretentious.distance f (Pretentious.archTwist 0) y ^ 2))

/-- Definitional unfolding of `GoldmakherConjecture`. -/
theorem GoldmakherConjecture_def :
    GoldmakherConjecture =
      (∀ (f : ArithmeticFunction ℂ), IsOneBoundedCompMult f →
        ∃ C > 0, ∀ {x y : ℝ}, 1 ≤ y → y ≤ x →
          ‖smoothLogPartialSum f x y‖ ≤
            C * (1 + Real.log y *
              Real.exp (-Pretentious.distance f (Pretentious.archTwist 0) y ^ 2))) :=
  rfl

/-- The $y = x$ Dirichlet-convolution consequence of Goldmakher's conjecture: for every
$1$-bounded completely multiplicative function $f$,
$\|\tilde{M}_{1 \ast f}(x)\| \ll 1 + \exp(\mathcal{R}_f(x))$ for all $x \ge 1$. -/
def AltGoldmakherConjecture : Prop :=
  ∀ (f : ArithmeticFunction ℂ), IsOneBoundedCompMult f →
    ∃ C > 0, ∀ {x : ℝ}, 1 ≤ x →
      ‖avgPartialSum (fun n ↦ ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * f) n) x‖ ≤
        C * (1 + Real.exp (primeReSum f x))

/-- Definitional unfolding of `AltGoldmakherConjecture`. -/
theorem AltGoldmakherConjecture_def :
    AltGoldmakherConjecture =
      (∀ (f : ArithmeticFunction ℂ), IsOneBoundedCompMult f →
        ∃ C > 0, ∀ {x : ℝ}, 1 ≤ x →
          ‖avgPartialSum (fun n ↦ ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * f) n) x‖ ≤
            C * (1 + Real.exp (primeReSum f x))) :=
  rfl

/-! ### Elementary Dirichlet-Convolution Comparison -/

/-- Elementary hyperbola comparison between the logarithmic partial sum $L_f(x)$ and the averaged
convolution partial sum $\tilde{M}_{1 \ast f}(x)$: for any $1$-bounded arithmetic function $f$ and
any $x \ge 1$, $\|L_f(x) - \tilde{M}_{1 \ast f}(x)\| \le 1$. -/
theorem norm_logPartialSum_sub_avgPartialSum_le (f : ArithmeticFunction ℂ)
    (hf : ∀ n, ‖f n‖ ≤ 1) {x : ℝ} (hx : 1 ≤ x) :
    ‖logPartialSum f x -
      avgPartialSum (fun n ↦ ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * f) n) x‖ ≤ 1 := by
  have hx_pos : (0 : ℝ) < x := lt_of_lt_of_le zero_lt_one hx
  have hconv :
      avgPartialSum (fun n ↦ ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * f) n) x =
        ∑ a ∈ Finset.Icc 1 ⌊x⌋₊, (((⌊x⌋₊ / a : ℕ) : ℝ) / x : ℂ) * f a := by
    rw [avgPartialSum_def, partialSum_def]
    simp_rw [ArithmeticFunction.coe_zeta_mul_apply]
    rw [Nat.sum_Icc_sum_divisors ⌊x⌋₊ (fun a _ ↦ f a), Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    push_cast
    ring
  have hlog :
      logPartialSum f x = ∑ a ∈ Finset.Icc 1 ⌊x⌋₊, ((1 / (a : ℝ) : ℝ) : ℂ) * f a := by
    rw [logPartialSum_def]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    push_cast
    ring
  rw [hlog, hconv, ← Finset.sum_sub_distrib]
  have hsub :
      (∑ a ∈ Finset.Icc 1 ⌊x⌋₊,
        (((1 / (a : ℝ) : ℝ) : ℂ) * f a - (((⌊x⌋₊ / a : ℕ) : ℝ) / x : ℂ) * f a)) =
      ∑ a ∈ Finset.Icc 1 ⌊x⌋₊,
        ((1 / (a : ℝ) - ((⌊x⌋₊ / a : ℕ) : ℝ) / x : ℝ) : ℂ) * f a := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    push_cast
    ring
  rw [hsub]
  calc
    ‖∑ a ∈ Finset.Icc 1 ⌊x⌋₊,
        ((1 / (a : ℝ) - ((⌊x⌋₊ / a : ℕ) : ℝ) / x : ℝ) : ℂ) * f a‖
      ≤ ∑ a ∈ Finset.Icc 1 ⌊x⌋₊,
          ‖((1 / (a : ℝ) - ((⌊x⌋₊ / a : ℕ) : ℝ) / x : ℝ) : ℂ) * f a‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _a ∈ Finset.Icc 1 ⌊x⌋₊, (1 / x : ℝ) := by
        refine Finset.sum_le_sum fun a ha ↦ ?_
        have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
        have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha1
        have hmul_le : (a : ℝ) * ((⌊x⌋₊ / a : ℕ) : ℝ) ≤ x := by
          have hnat : (a * (⌊x⌋₊ / a) : ℕ) ≤ ⌊x⌋₊ := Nat.mul_div_le ⌊x⌋₊ a
          have hreal : ((a * (⌊x⌋₊ / a) : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := Nat.cast_le.mpr hnat
          push_cast at hreal
          exact hreal.trans (Nat.floor_le hx_pos.le)
        have hr_nn : 0 ≤ 1 / (a : ℝ) - ((⌊x⌋₊ / a : ℕ) : ℝ) / x := by
          rw [sub_nonneg, div_le_div_iff₀ hx_pos ha_pos]
          linarith
        have hr_le : 1 / (a : ℝ) - ((⌊x⌋₊ / a : ℕ) : ℝ) / x ≤ 1 / x := by
          have hmod_lt : ⌊x⌋₊ % a < a := Nat.mod_lt ⌊x⌋₊ ha1
          have hdiv_add : a * (⌊x⌋₊ / a) + ⌊x⌋₊ % a = ⌊x⌋₊ := Nat.div_add_mod ⌊x⌋₊ a
          have hnat_le : ⌊x⌋₊ + 1 ≤ a * (⌊x⌋₊ / a) + a := by omega
          have hreal_le : (⌊x⌋₊ : ℝ) + 1 ≤ (a : ℝ) * ((⌊x⌋₊ / a : ℕ) : ℝ) + (a : ℝ) := by
            exact_mod_cast hnat_le
          have hx_le : x ≤ (a : ℝ) * ((⌊x⌋₊ / a : ℕ) : ℝ) + (a : ℝ) :=
            (Nat.lt_floor_add_one x).le.trans hreal_le
          have hdiv_le : 1 / (a : ℝ) ≤ (((⌊x⌋₊ / a : ℕ) : ℝ) + 1) / x :=
            (div_le_div_iff₀ ha_pos hx_pos).mpr (by linarith)
          rw [add_div] at hdiv_le
          linarith
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_nn]
        calc
          (1 / (a : ℝ) - ((⌊x⌋₊ / a : ℕ) : ℝ) / x) * ‖f a‖
            ≤ (1 / (a : ℝ) - ((⌊x⌋₊ / a : ℕ) : ℝ) / x) * 1 :=
              mul_le_mul_of_nonneg_left (hf a) hr_nn
          _ = 1 / (a : ℝ) - ((⌊x⌋₊ / a : ℕ) : ℝ) / x := mul_one _
          _ ≤ 1 / x := hr_le
    _ = (⌊x⌋₊ : ℝ) * (1 / x) := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    _ ≤ x * (1 / x) :=
        mul_le_mul_of_nonneg_right (Nat.floor_le hx_pos.le) (by positivity)
    _ = 1 := mul_one_div_cancel hx_pos.ne'

end Papers.arxiv_2605_29111
