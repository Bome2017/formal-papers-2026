module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amirali Fatehizadeh, "A generalization of
   the Erdős-Sierpiński conjecture", arXiv:2605.21524, https://arxiv.org/abs/2605.21524.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Amirali Fatehizadeh,
"A generalization of the Erdős-Sierpiński conjecture", arXiv:2605.21524 (v1),
https://arxiv.org/abs/2605.21524. Original paper copyright (c) 2026 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied.
See Papers/arxiv_2605_21524/README.md.
-/

public import PaperLib.Dynamics.AverageShadowing.BesicovitchMetric
public import PaperLib.NumberTheory.ArithmeticFunction.CompletelyMultiplicative
public import PaperLib.NumberTheory.EulerProduct.MeisselMertens
public import PaperLib.Probability.Exchangeability.AsymptoticDensity
public import Mathlib.NumberTheory.Chebyshev

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ClassicalPNT
import Mathlib.Data.Finset.NatDivisors

/-!
# Analytic Preliminaries for the Generalized Erdős–Sierpiński Equation

This module develops the arithmetic, analytic, and prime-distribution foundations for the
generalized Erdős–Sierpiński equation $\sigma(n + 1) = k \sigma(n)$ from `arXiv:2605.21524v1`
(Sections 1–3), proved under standard Lean axioms:

1. **Solution set, finite counting sets, and density bridges (`Nat`)**:
   `erdosSierpinskiGenSet`, `erdosSierpinskiGenFinset`, and the real-cutoff counting
   function `erdosSierpinskiGenCount` ($A_k(x) = \#\{n \le x : \sigma(n + 1) = k \sigma(n)\}$),
   together with unconditional exclusion of `0`, exact `(N + 1)` and `≤ 1` discrepancy bridges to
   `ProbabilityTheory.natInitialCount`, and zero-density transfer criteria to
   `ProbabilityTheory.HasAsymptoticDensity` and `Dynamics.upperAsymptoticDensity`.
2. **Elementary logarithmic Taylor bounds (`Real`)**:
   `div_one_add_le_log_one_add`, `log_one_add_le`, `half_mul_le_log_one_add`, and
   `abs_log_one_add_sub_self_le_sq` establishing $\frac{x}{2} \le \log(1 + x) \le x$ on
   $[0, 1]$ and $|\log(1 + x) - x| \le x^2$ on $[0, \infty)$.
3. **Additive log-abundancy $g(n) = \log(\sigma(n)/n)$ and prime-power evaluation $\ell(p^a)$**:
   `logAbundancy`, its bundled additive arithmetic function
   `logAbundancyFn` (`isAdditive_logAbundancyFn`),
   prime-factorization decompositions, `primePowLogAbundancy` matching
   $\ell(p^a) = \log\bigl(\frac{1 - p^{-(a+1)}}{1 - p^{-1}}\bigr)$, strict monotonicity in the
   exponent, the uniform bound $\ell(p^a) \le \log\bigl(\frac{p}{p - 1}\bigr) \le \frac{2}{p}$,
   prime asymptotics $g(p) = p^{-1} + O(p^{-2})$ and $g(p) \sim p^{-1}$, and the logarithmic
   equivalence `mem_erdosSierpinskiGenSet_iff_logAbundancy_sub`
   ($g(n + 1) - g(n) = \log k - \log(1 + 1 / n)$).
4. **Chebyshev and Mertens prime-distribution inputs (`Chebyshev`, `EulerProduct`)**:
   the Prime Number Theorem upper bound $\vartheta(x) < 1.02 x$ for sufficiently large $x$
   (`exists_theta_lt_102`, `eventually_theta_lt_102`), period-modulus identity
   $\prod_{p \le y} p^r = \exp(r \vartheta(y))$, prime-tail bound
   $\sum_{p > y} \frac{1}{p(p - 1)} \le \frac{8 \log 4}{y \log y}$ for $y > e$, and effective-prime
   reciprocal asymptotics and quantitative lower bound
   $\log \log y \le \sum_{5 \le p \le y} \frac{2}{p}$ for large $y$.

## Main declarations

- `erdosSierpinskiGenSet`, `erdosSierpinskiGenFinset`, `erdosSierpinskiGenCount`,
  `mem_erdosSierpinskiGenSet_iff_sigma_eq`, `erdosSierpinskiGenSet_zero`
- `natInitialCount_erdosSierpinskiGenSet_succ`,
  `abs_natInitialCount_sub_erdosSierpinskiGenCount_le_one`,
  `hasAsymptoticDensity_zero_of_tendsto_erdosSierpinskiGenCount_div`,
  `upperAsymptoticDensity_eq_zero_of_tendsto_erdosSierpinskiGenCount_div`
- `div_one_add_le_log_one_add`, `log_one_add_le`, `half_mul_le_log_one_add`,
  `abs_log_one_add_sub_self_le_sq`
- `logAbundancy`, `logAbundancy_nonneg`, `logAbundancy_pos_iff`,
  `logAbundancy_mul_of_coprime`, `logAbundancyFn`,
  `isAdditive_logAbundancyFn`, `logAbundancy_eq_sum_primeFactors`,
  `logAbundancy_eq_sum_primesLE_add_sum_gt`
- `primePowLogAbundancy`, `logAbundancy_prime_pow`, `logAbundancy_prime_pow_zpow`,
  `logAbundancy_prime`, `logAbundancy_prime_pow_strictMono`,
  `logAbundancy_prime_pow_le_log_div_sub_one`, `logAbundancy_prime_pow_le_two_div`,
  `logAbundancy_prime_bounds`, `abs_logAbundancy_prime_sub_inv_le`,
  `isBigO_logAbundancy_sub_inv_prime`, `isEquivalent_logAbundancy_inv_prime`,
  `mem_erdosSierpinskiGenSet_iff_logAbundancy_sub`
- `exists_theta_lt_102`, `eventually_theta_lt_102`,
  `log_prod_primesLE_pow_eq_mul_theta`, `prod_primesLE_pow_eq_exp_mul_theta`
- `tsum_one_div_prime_pow_succ_succ`,
  `summable_prime_gt_one_div_mul_sub_one`,
  `tsum_prime_gt_one_div_mul_sub_one_le`,
  `isEquivalent_mertensSecondSum_log_log`,
  `isEquivalent_sum_primesLE_two_div`,
  `isEquivalent_sum_prime_Icc_five_two_div`,
  `exists_log_log_le_sum_prime_Icc_five_two_div`

## Source correspondence

- `arXiv:2605.21524v1`, Section 1 (Introduction & Main Theorem statement):
  `erdosSierpinskiGenSet`, `erdosSierpinskiGenFinset`, `erdosSierpinskiGenCount`,
  `mem_erdosSierpinskiGenSet_iff_sigma_eq`, `five_mem_erdosSierpinskiGenSet_two`,
  `one_mem_erdosSierpinskiGenSet_three`.
- `arXiv:2605.21524v1`, Section 2 (Preliminaries — additive log-abundancy, Taylor bounds,
  Chebyshev and Mertens estimates):
  `log_one_add_le`, `half_mul_le_log_one_add`, `abs_log_one_add_sub_self_le_sq`,
  `logAbundancy`, `primePowLogAbundancy`, `logAbundancy_prime_pow_zpow`,
  `logAbundancy_prime`, `isBigO_logAbundancy_sub_inv_prime`,
  `isEquivalent_logAbundancy_inv_prime`, `eventually_theta_lt_102`,
  `isEquivalent_sum_primesLE_two_div`.
- `arXiv:2605.21524v1`, Section 3 (`\label{eq:1}` logarithmic reformulation, prime-power upper
  bound, prime-tail bound, period modulus, effective-prime reciprocal sum, and upper-density
  deduction):
  `mem_erdosSierpinskiGenSet_iff_logAbundancy_sub`,
  `logAbundancy_prime_pow_le_log_div_sub_one`, `logAbundancy_prime_pow_le_two_div`,
  `tsum_prime_gt_one_div_mul_sub_one_le`,
  `prod_primesLE_pow_eq_exp_mul_theta`,
  `exists_log_log_le_sum_prime_Icc_five_two_div`,
  `hasAsymptoticDensity_zero_of_tendsto_erdosSierpinskiGenCount_div`,
  `upperAsymptoticDensity_eq_zero_of_tendsto_erdosSierpinskiGenCount_div`.

## Formalization Notes

None.
-/

@[expose] public section

open Asymptotics Filter Finset
open scoped ArithmeticFunction.sigma Topology

namespace Papers.arxiv_2605_21524

/-! ### 1. Generalized Erdős–Sierpiński Solution Set, Counting Function, and Density Bridges -/

section SolutionSet

/-- Solution set of $\sigma(n + 1) = k \sigma(n)$ over positive integers `n ≥ 1`. -/
def erdosSierpinskiGenSet (k : ℕ) : Set ℕ := {n : ℕ | 1 ≤ n ∧ σ 1 (n + 1) = k * σ 1 n}

/-- Defining equation for `erdosSierpinskiGenSet`. -/
theorem erdosSierpinskiGenSet_def (k : ℕ) :
    erdosSierpinskiGenSet k = {n : ℕ | 1 ≤ n ∧ σ 1 (n + 1) = k * σ 1 n} := rfl

@[simp, grind =]
theorem mem_erdosSierpinskiGenSet_iff {k n : ℕ} :
    n ∈ erdosSierpinskiGenSet k ↔ 1 ≤ n ∧ σ 1 (n + 1) = k * σ 1 n := Iff.rfl

/-- `0` never belongs to `erdosSierpinskiGenSet k`. -/
theorem zero_notMem_erdosSierpinskiGenSet (k : ℕ) : 0 ∉ erdosSierpinskiGenSet k := by simp

/-- Because `σ 1 1 = 1 ≠ 0 = k * σ 1 0` for every `k : ℕ`, membership in
`erdosSierpinskiGenSet k` is unconditionally equivalent to `σ 1 (n + 1) = k * σ 1 n`. -/
theorem mem_erdosSierpinskiGenSet_iff_sigma_eq {k n : ℕ} :
    n ∈ erdosSierpinskiGenSet k ↔ σ 1 (n + 1) = k * σ 1 n := by
  rw [mem_erdosSierpinskiGenSet_iff]
  refine ⟨And.right, fun h ↦ ⟨?_, h⟩⟩
  rcases eq_or_ne n 0 with rfl | hn; · simp at h
  omega

/-- Unconditional set identity `erdosSierpinskiGenSet k = {n : ℕ | σ 1 (n + 1) = k * σ 1 n}`. -/
theorem erdosSierpinskiGenSet_eq_setOf_sigma_eq (k : ℕ) :
    erdosSierpinskiGenSet k = {n : ℕ | σ 1 (n + 1) = k * σ 1 n} :=
  Set.ext fun _ ↦ mem_erdosSierpinskiGenSet_iff_sigma_eq

private lemma self_le_sigma_one (n : ℕ) : n ≤ σ 1 n := by
  rcases eq_or_ne n 0 with rfl | hn; · simp
  rw [ArithmeticFunction.sigma_one_apply]
  exact single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _) (Nat.mem_divisors_self n hn)

/-- At multiplier `k = 0`, `erdosSierpinskiGenSet 0 = ∅` since `σ 1 (n + 1) ≥ n + 1 ≥ 1`. -/
theorem erdosSierpinskiGenSet_zero : erdosSierpinskiGenSet 0 = ∅ := by
  ext n; rw [mem_erdosSierpinskiGenSet_iff_sigma_eq, zero_mul]
  simp only [Set.mem_empty_iff_false, iff_false]
  have hle : n + 1 ≤ σ 1 (n + 1) := self_le_sigma_one (n + 1); omega

/-- Concrete solution witness for `k = 2`: `5 ∈ erdosSierpinskiGenSet 2`. -/
theorem five_mem_erdosSierpinskiGenSet_two : 5 ∈ erdosSierpinskiGenSet 2 := by
  rw [mem_erdosSierpinskiGenSet_iff, ArithmeticFunction.sigma_one_apply,
    ArithmeticFunction.sigma_one_apply]; decide

/-- Concrete solution witness for `k = 3`: `1 ∈ erdosSierpinskiGenSet 3`. -/
theorem one_mem_erdosSierpinskiGenSet_three : 1 ∈ erdosSierpinskiGenSet 3 := by
  rw [mem_erdosSierpinskiGenSet_iff, ArithmeticFunction.sigma_one_apply,
    ArithmeticFunction.sigma_one_apply]; decide

/-- Concrete non-membership witness for `k = 2`: `2 ∉ erdosSierpinskiGenSet 2`. -/
theorem two_notMem_erdosSierpinskiGenSet_two : 2 ∉ erdosSierpinskiGenSet 2 := by
  rw [mem_erdosSierpinskiGenSet_iff_sigma_eq, ArithmeticFunction.sigma_one_apply,
    ArithmeticFunction.sigma_one_apply]; decide

/-- Finite solution set `{m ∈ [1, n] : σ 1 (m + 1) = k * σ 1 m}` up to an integer bound `n`. -/
def erdosSierpinskiGenFinset (k n : ℕ) : Finset ℕ :=
  (Icc 1 n).filter (fun m ↦ σ 1 (m + 1) = k * σ 1 m)

/-- Defining equation for `erdosSierpinskiGenFinset`. -/
theorem erdosSierpinskiGenFinset_def (k n : ℕ) :
    erdosSierpinskiGenFinset k n = (Icc 1 n).filter (fun m ↦ σ 1 (m + 1) = k * σ 1 m) := rfl

@[simp, grind =]
theorem mem_erdosSierpinskiGenFinset_iff {k n m : ℕ} :
    m ∈ erdosSierpinskiGenFinset k n ↔ (1 ≤ m ∧ m ≤ n) ∧ σ 1 (m + 1) = k * σ 1 m := by
  rw [erdosSierpinskiGenFinset_def, mem_filter, mem_Icc]

/-- Membership in `erdosSierpinskiGenFinset k n` is equivalent to `m ≤ n` and
`m ∈ erdosSierpinskiGenSet k`. -/
theorem mem_erdosSierpinskiGenFinset_iff_mem_erdosSierpinskiGenSet {k n m : ℕ} :
    m ∈ erdosSierpinskiGenFinset k n ↔ m ≤ n ∧ m ∈ erdosSierpinskiGenSet k := by
  rw [mem_erdosSierpinskiGenFinset_iff, mem_erdosSierpinskiGenSet_iff]; tauto

@[simp, grind =]
theorem erdosSierpinskiGenFinset_zero_right (k : ℕ) : erdosSierpinskiGenFinset k 0 = ∅ := by
  ext m; simp only [mem_erdosSierpinskiGenFinset_iff, notMem_empty, iff_false]; omega

theorem erdosSierpinskiGenFinset_zero_left (n : ℕ) : erdosSierpinskiGenFinset 0 n = ∅ := by
  ext m; rw [mem_erdosSierpinskiGenFinset_iff_mem_erdosSierpinskiGenSet, erdosSierpinskiGenSet_zero]
  simp

/-- `erdosSierpinskiGenFinset k` is monotone in the upper bound `n`. -/
theorem erdosSierpinskiGenFinset_mono (k : ℕ) : Monotone (erdosSierpinskiGenFinset k) := by
  intro a b hab m hm; rw [mem_erdosSierpinskiGenFinset_iff] at hm ⊢
  exact ⟨⟨hm.1.1, hm.1.2.trans hab⟩, hm.2⟩

/-- The number of generalized Erdős–Sierpiński solutions in `[1, n]` is at most `n`. -/
theorem card_erdosSierpinskiGenFinset_le (k n : ℕ) :
    (erdosSierpinskiGenFinset k n).card ≤ n := (card_filter_le _ _).trans (by simp)

/-- Real-cutoff counting function $A_k(x) := \#\{n \le x : \sigma(n + 1) = k \sigma(n)\}$. -/
noncomputable def erdosSierpinskiGenCount (k : ℕ) (x : ℝ) : ℕ :=
  (erdosSierpinskiGenFinset k ⌊x⌋₊).card

/-- Defining equation for `erdosSierpinskiGenCount`. -/
theorem erdosSierpinskiGenCount_def (k : ℕ) (x : ℝ) :
    erdosSierpinskiGenCount k x = (erdosSierpinskiGenFinset k ⌊x⌋₊).card := rfl

/-- For `x < 1`, there are no positive integers `n ≤ x`, so `erdosSierpinskiGenCount k x = 0`. -/
theorem erdosSierpinskiGenCount_of_lt_one {k : ℕ} {x : ℝ} (hx : x < 1) :
    erdosSierpinskiGenCount k x = 0 := by
  rw [erdosSierpinskiGenCount_def]
  have hfl : ⌊x⌋₊ = 0 := if hx0 : 0 ≤ x then Nat.floor_eq_zero.mpr hx
    else Nat.floor_of_nonpos (le_of_not_ge hx0)
  rw [hfl, erdosSierpinskiGenFinset_zero_right, card_empty]

@[simp, grind =]
theorem erdosSierpinskiGenCount_zero_left (x : ℝ) : erdosSierpinskiGenCount 0 x = 0 := by
  rw [erdosSierpinskiGenCount_def, erdosSierpinskiGenFinset_zero_left, card_empty]

@[simp, grind =]
theorem erdosSierpinskiGenCount_natCast (k N : ℕ) :
    erdosSierpinskiGenCount k (N : ℝ) = (erdosSierpinskiGenFinset k N).card := by
  rw [erdosSierpinskiGenCount_def, Nat.floor_natCast]

/-- For fixed `k`, the counting function `erdosSierpinskiGenCount k` is monotone on `ℝ`. -/
theorem erdosSierpinskiGenCount_mono (k : ℕ) : Monotone (erdosSierpinskiGenCount k) :=
  fun _ _ hxy ↦ card_le_card (erdosSierpinskiGenFinset_mono k (Nat.floor_mono hxy))

/-- `erdosSierpinskiGenCount k x` never exceeds `⌊x⌋₊`. -/
theorem erdosSierpinskiGenCount_le_floor (k : ℕ) (x : ℝ) : erdosSierpinskiGenCount k x ≤ ⌊x⌋₊ :=
  card_erdosSierpinskiGenFinset_le k ⌊x⌋₊

/-- For `0 ≤ x`, `(erdosSierpinskiGenCount k x : ℝ) ≤ x`. -/
theorem cast_erdosSierpinskiGenCount_le (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (erdosSierpinskiGenCount k x : ℝ) ≤ x :=
  (Nat.cast_le.mpr (erdosSierpinskiGenCount_le_floor k x)).trans (Nat.floor_le hx)

/-- Exact bridge between `ProbabilityTheory.natInitialCount` on `{0, ..., N}` and
`erdosSierpinskiGenCount` at `(N : ℝ)`: since `0 ∉ erdosSierpinskiGenSet k`,
`natInitialCount (erdosSierpinskiGenSet k) (N + 1) = erdosSierpinskiGenCount k N`. -/
theorem natInitialCount_erdosSierpinskiGenSet_succ (k N : ℕ) :
    ProbabilityTheory.natInitialCount (erdosSierpinskiGenSet k) (N + 1) =
      erdosSierpinskiGenCount k (N : ℝ) := by
  classical
  rw [ProbabilityTheory.natInitialCount_eq_card_filter, erdosSierpinskiGenCount_natCast]
  congr 1; ext m
  rw [mem_filter, mem_range, mem_erdosSierpinskiGenFinset_iff_mem_erdosSierpinskiGenSet]
  exact and_congr_left' Nat.lt_succ_iff

/-- Because `ProbabilityTheory.natInitialCount` up to `N` omits the endpoint `N`, it is at most
`erdosSierpinskiGenCount k N`. -/
theorem natInitialCount_erdosSierpinskiGenSet_le (k N : ℕ) :
    ProbabilityTheory.natInitialCount (erdosSierpinskiGenSet k) N ≤
      erdosSierpinskiGenCount k (N : ℝ) := by
  rcases eq_or_ne N 0 with rfl | hN; · simp
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN
  rw [natInitialCount_erdosSierpinskiGenSet_succ]
  exact erdosSierpinskiGenCount_mono k (by exact_mod_cast Nat.le_succ M)

/-- `erdosSierpinskiGenCount k N` exceeds `natInitialCount (erdosSierpinskiGenSet k) N` by at most
the single endpoint `N`. -/
theorem erdosSierpinskiGenCount_natCast_le_natInitialCount_add_one (k N : ℕ) :
    erdosSierpinskiGenCount k (N : ℝ) ≤
      ProbabilityTheory.natInitialCount (erdosSierpinskiGenSet k) N + 1 := by
  classical
  rw [ProbabilityTheory.natInitialCount_eq_card_filter, erdosSierpinskiGenCount_natCast]
  have hsub : erdosSierpinskiGenFinset k N ⊆
      insert N ((range N).filter (· ∈ erdosSierpinskiGenSet k)) := fun m hm ↦ by
    rw [mem_erdosSierpinskiGenFinset_iff_mem_erdosSierpinskiGenSet] at hm
    rw [mem_insert, mem_filter, mem_range]
    exact (eq_or_lt_of_le hm.1).imp id fun hlt ↦ ⟨hlt, hm.2⟩
  exact (card_le_card hsub).trans (card_insert_le _ _)

/-- Off-by-one discrepancy bound between `ProbabilityTheory.natInitialCount` and
`erdosSierpinskiGenCount` at integer cutoffs `N : ℕ`. -/
theorem abs_natInitialCount_sub_erdosSierpinskiGenCount_le_one (k N : ℕ) :
    |((ProbabilityTheory.natInitialCount (erdosSierpinskiGenSet k) N : ℝ) -
        (erdosSierpinskiGenCount k (N : ℝ) : ℝ))| ≤ 1 := by
  have h₁ : (ProbabilityTheory.natInitialCount (erdosSierpinskiGenSet k) N : ℝ) ≤
      (erdosSierpinskiGenCount k (N : ℝ) : ℝ) :=
    Nat.cast_le.mpr (natInitialCount_erdosSierpinskiGenSet_le k N)
  have h₂ : (erdosSierpinskiGenCount k (N : ℝ) : ℝ) ≤
      (ProbabilityTheory.natInitialCount (erdosSierpinskiGenSet k) N : ℝ) + 1 := by
    exact_mod_cast erdosSierpinskiGenCount_natCast_le_natInitialCount_add_one k N
  rw [abs_le]; constructor <;> linarith

/-- If $A_k(x) / x \to 0$ as $x \to \infty$, then `erdosSierpinskiGenSet k` has asymptotic
natural density `0` (`ProbabilityTheory.HasAsymptoticDensity`). -/
theorem hasAsymptoticDensity_zero_of_tendsto_erdosSierpinskiGenCount_div {k : ℕ}
    (h : Tendsto (fun x : ℝ ↦ (erdosSierpinskiGenCount k x : ℝ) / x) atTop (𝓝 0)) :
    ProbabilityTheory.HasAsymptoticDensity (erdosSierpinskiGenSet k) 0 := by
  rw [ProbabilityTheory.hasAsymptoticDensity_iff]
  refine squeeze_zero (ProbabilityTheory.natInitialDensity_nonneg (erdosSierpinskiGenSet k))
    (fun N ↦ ?_) (h.comp tendsto_natCast_atTop_atTop)
  rw [ProbabilityTheory.natInitialDensity_def]
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (natInitialCount_erdosSierpinskiGenSet_le k N)) (Nat.cast_nonneg N)

/-- If $A_k(x) / x \to 0$ as $x \to \infty$, then `erdosSierpinskiGenSet k` has upper
asymptotic density `0` (`Dynamics.upperAsymptoticDensity`). -/
theorem upperAsymptoticDensity_eq_zero_of_tendsto_erdosSierpinskiGenCount_div {k : ℕ}
    (h : Tendsto (fun x : ℝ ↦ (erdosSierpinskiGenCount k x : ℝ) / x) atTop (𝓝 0)) :
    Dynamics.upperAsymptoticDensity (erdosSierpinskiGenSet k) = 0 := by
  classical
  have hd : Tendsto (ProbabilityTheory.natInitialDensity (erdosSierpinskiGenSet k))
      atTop (𝓝 0) :=
    ProbabilityTheory.hasAsymptoticDensity_iff.mp
      (hasAsymptoticDensity_zero_of_tendsto_erdosSierpinskiGenCount_div h)
  have hcongr : (fun n : ℕ ↦
      ((range n).filter (fun m ↦ m ∈ erdosSierpinskiGenSet k)).card / (n : ℝ)) =
      ProbabilityTheory.natInitialDensity (erdosSierpinskiGenSet k) := by
    ext n
    rw [ProbabilityTheory.natInitialDensity_def, ProbabilityTheory.natInitialCount_eq_card_filter]
  rw [Dynamics.upperAsymptoticDensity_eq_limsup_filter, hcongr]
  exact hd.limsup_eq

end SolutionSet

/-! ### 2. Elementary Taylor Bounds for `Real.log (1 + x)` -/

/-- Rational lower bound for the natural logarithm: for every `x > -1`,
`x / (1 + x) ≤ Real.log (1 + x)`. -/
theorem div_one_add_le_log_one_add {x : ℝ} (hx : -1 < x) :
    x / (1 + x) ≤ Real.log (1 + x) := by
  have hpos : 0 < 1 + x := by linarith
  have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at hinv
  have heq : 1 - (1 + x)⁻¹ = x / (1 + x) := by
    have : 1 + x ≠ 0 := hpos.ne'
    field_simp
    ring
  linarith

/-- For every nonnegative real number `x ≥ 0`, `Real.log (1 + x) ≤ x`. -/
theorem log_one_add_le {x : ℝ} (hx : 0 ≤ x) : Real.log (1 + x) ≤ x := by
  linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + x)]

/-- For every `x ∈ [0, 1]`, `x / 2 ≤ Real.log (1 + x)`. -/
theorem half_mul_le_log_one_add {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x / 2 ≤ Real.log (1 + x) :=
  (div_le_div_of_nonneg_left hx0 (by linarith) (by linarith)).trans
    (div_one_add_le_log_one_add (by linarith))

/-- Quadratic Taylor error bound for `Real.log (1 + x)` on `[0, ∞)`: for every `x ≥ 0`,
`|Real.log (1 + x) - x| ≤ x ^ 2`. -/
theorem abs_log_one_add_sub_self_le_sq {x : ℝ} (hx : 0 ≤ x) :
    |Real.log (1 + x) - x| ≤ x ^ 2 := by
  have hup : Real.log (1 + x) ≤ x := log_one_add_le hx
  have hlow : x - x ^ 2 ≤ Real.log (1 + x) := by
    have hpos : 0 < 1 + x := by linarith
    have h1 : x - x ^ 2 ≤ x / (1 + x) := by
      rw [le_div_iff₀ hpos]; nlinarith [pow_nonneg hx 3]
    exact h1.trans (div_one_add_le_log_one_add (by linarith))
  rw [abs_le]; constructor <;> linarith [sq_nonneg x]

/-! ### 3. Additive Log-Abundancy Function and Prime-Power Evaluation -/

section LogAbundancy

/-- Additive log-abundancy function $g(n) = \log(\sigma_1(n) / n)$ for `n ≥ 1`, taking the value
`0` at `n = 0` and `n = 1`. -/
noncomputable def logAbundancy (n : ℕ) : ℝ :=
  Real.log ((σ 1 n : ℝ) / (n : ℝ))

/-- Defining equation for `logAbundancy`. -/
theorem logAbundancy_def (n : ℕ) :
    logAbundancy n = Real.log ((σ 1 n : ℝ) / (n : ℝ)) := rfl

@[simp, grind =]
theorem logAbundancy_zero : logAbundancy (0 : ℕ) = 0 := by simp [logAbundancy_def]

@[simp, grind =]
theorem logAbundancy_one : logAbundancy (1 : ℕ) = 0 := by simp [logAbundancy_def]

private lemma sigma_one_pos {n : ℕ} (hn : n ≠ 0) : 0 < σ 1 n := by
  have hle : n ≤ σ 1 n := self_le_sigma_one n; omega

/-- Exponentiating `logAbundancy n` for `n ≠ 0` recovers the abundancy ratio
`(σ 1 n : ℝ) / (n : ℝ)`. -/
theorem exp_logAbundancy {n : ℕ} (hn : n ≠ 0) :
    Real.exp (logAbundancy n) = (σ 1 n : ℝ) / (n : ℝ) := by
  rw [logAbundancy_def]
  have hn_pos : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hσ_pos : 0 < (σ 1 n : ℝ) := by exact_mod_cast sigma_one_pos hn
  exact Real.exp_log (_root_.div_pos hσ_pos hn_pos)

/-- Since `σ 1 n ≥ n` for every natural number `n`, `0 ≤ logAbundancy n` holds unconditionally. -/
theorem logAbundancy_nonneg (n : ℕ) : 0 ≤ logAbundancy n := by
  rcases eq_or_ne n 0 with rfl | hn; · simp
  rw [logAbundancy_def]
  have hn_pos : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hle : (n : ℝ) ≤ (σ 1 n : ℝ) := by exact_mod_cast self_le_sigma_one n
  exact Real.log_nonneg ((one_le_div hn_pos).mpr hle)

/-- `logAbundancy n` is strictly positive if and only if `2 ≤ n`. -/
theorem logAbundancy_pos_iff {n : ℕ} : 0 < logAbundancy n ↔ 2 ≤ n := by
  refine ⟨fun h ↦ ?_, fun hn ↦ ?_⟩
  · by_contra hlt
    have hn2 : n < 2 := Nat.lt_of_not_ge hlt
    interval_cases n <;> simp at h
  · rw [logAbundancy_def]
    have hn_ne : n ≠ 0 := by omega
    have hn_pos : 0 < (n : ℝ) := by positivity
    have hsub : ({1, n} : Finset ℕ) ⊆ n.divisors := fun d hd ↦ by
      simp only [mem_insert, mem_singleton] at hd
      rcases hd with rfl | hd
      · exact Nat.one_mem_divisors.mpr hn_ne
      · exact hd ▸ Nat.mem_divisors_self n hn_ne
    have hσ_gt : n < σ 1 n := by
      rw [ArithmeticFunction.sigma_one_apply]
      have hle := sum_le_sum_of_subset_of_nonneg hsub (f := id) (fun _ _ _ ↦ Nat.zero_le _)
      rw [sum_pair (by omega : 1 ≠ n)] at hle
      dsimp only [id] at hle; omega
    exact Real.log_pos ((one_lt_div hn_pos).mpr (by exact_mod_cast hσ_gt))

/-- `logAbundancy n` vanishes if and only if `n ≤ 1`. -/
theorem logAbundancy_eq_zero_iff {n : ℕ} : logAbundancy n = 0 ↔ n ≤ 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by interval_cases n <;> simp⟩
  by_contra hlt
  linarith [logAbundancy_pos_iff.mpr (show 2 ≤ n by omega)]

/-- Coprime additivity of `logAbundancy`: if `m` and `n` are coprime natural numbers, then
`logAbundancy (m * n) = logAbundancy m + logAbundancy n`. -/
theorem logAbundancy_mul_of_coprime {m n : ℕ} (hcop : m.Coprime n) :
    logAbundancy (m * n) = logAbundancy m + logAbundancy n := by
  rcases eq_or_ne m 0 with rfl | hm
  · rw [(Nat.coprime_zero_left n).mp hcop]; simp
  rcases eq_or_ne n 0 with rfl | hn
  · rw [(Nat.coprime_zero_right m).mp hcop]; simp
  rw [logAbundancy_def, logAbundancy_def, logAbundancy_def,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop]
  have hm_pos : 0 < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
  have hn_pos : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hσm_pos : 0 < (σ 1 m : ℝ) := by exact_mod_cast sigma_one_pos hm
  have hσn_pos : 0 < (σ 1 n : ℝ) := by exact_mod_cast sigma_one_pos hn
  push_cast
  rw [mul_div_mul_comm,
    Real.log_mul (_root_.div_pos hσm_pos hm_pos).ne' (_root_.div_pos hσn_pos hn_pos).ne']

end LogAbundancy

/-- `logAbundancy` bundled as an `ArithmeticFunction ℝ`. -/
noncomputable def logAbundancyFn : ArithmeticFunction ℝ :=
  ⟨logAbundancy, logAbundancy_zero⟩

/-- Defining equation for `logAbundancyFn`. -/
theorem logAbundancyFn_def :
    logAbundancyFn = ⟨logAbundancy, logAbundancy_zero⟩ := rfl

@[simp, grind =]
theorem logAbundancyFn_apply (n : ℕ) : logAbundancyFn n = logAbundancy n := rfl

/-- `logAbundancyFn` is an additive arithmetic function
(`ArithmeticFunction.IsAdditive`). -/
theorem isAdditive_logAbundancyFn : logAbundancyFn.IsAdditive :=
  ArithmeticFunction.isAdditive_iff.mpr
    ⟨logAbundancy_one, fun _ _ hcop ↦ logAbundancy_mul_of_coprime hcop⟩

section PrimePowerLogAbundancy

/-- Prime-factorization expansion of `logAbundancy`: for every `n : ℕ`,
`logAbundancy n = ∑ p ∈ n.primeFactors, logAbundancy (p ^ n.factorization p)`. -/
theorem logAbundancy_eq_sum_primeFactors (n : ℕ) :
    logAbundancy n = ∑ p ∈ n.primeFactors, logAbundancy (p ^ n.factorization p) := by
  rcases eq_or_ne n 0 with rfl | hn; · simp
  simpa using isAdditive_logAbundancyFn.sum_primeFactors hn

/-- Smooth/rough prime-cutoff decomposition of `logAbundancy`: for any `n ≠ 0` and real cutoff
`y`, `logAbundancy n` splits into its sum over primes `p ≤ y` (`Nat.primesLE ⌊y⌋₊`) and its tail sum
over prime factors `p > y` of `n`. -/
theorem logAbundancy_eq_sum_primesLE_add_sum_gt {n : ℕ} (hn : n ≠ 0) (y : ℝ) :
    logAbundancy n =
      (∑ p ∈ Nat.primesLE ⌊y⌋₊, logAbundancy (p ^ n.factorization p)) +
        ∑ p ∈ n.primeFactors.filter (fun p : ℕ ↦ y < (p : ℝ)),
          logAbundancy (p ^ n.factorization p) := by
  rw [logAbundancy_eq_sum_primeFactors n]
  have hsplit : n.primeFactors =
      (n.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) ≤ y)) ∪
        (n.primeFactors.filter (fun p : ℕ ↦ y < (p : ℝ))) := by
    ext p; simp only [mem_union, mem_filter]
    exact ⟨fun hp ↦ (le_or_gt (p : ℝ) y).imp (fun h ↦ ⟨hp, h⟩) (fun h ↦ ⟨hp, h⟩),
      fun h ↦ h.elim And.left And.left⟩
  have hdisj : Disjoint (n.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) ≤ y))
      (n.primeFactors.filter (fun p : ℕ ↦ y < (p : ℝ))) :=
    disjoint_filter.mpr fun _ _ h₁ h₂ ↦ not_lt_of_ge h₁ h₂
  nth_rw 1 [hsplit]; rw [sum_union hdisj]
  congr 1
  have hsub : n.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) ≤ y) ⊆ Nat.primesLE ⌊y⌋₊ := fun p hp ↦ by
    rw [mem_filter, Nat.mem_primeFactors] at hp
    exact Nat.mem_primesLE.mpr ⟨Nat.le_floor hp.2, hp.1.1⟩
  refine sum_subset hsub fun p hp hnot ↦ ?_
  rw [Nat.mem_primesLE] at hp; rw [mem_filter, Nat.mem_primeFactors] at hnot
  have hndvd : ¬ p ∣ n := fun hdvd ↦ hnot ⟨⟨hp.2, hdvd, hn⟩, by
    have hy0 : 0 ≤ y := by
      by_contra hneg; rw [Nat.floor_of_nonpos (le_of_not_ge hneg)] at hp; have := hp.2.two_le; omega
    exact (Nat.cast_le.mpr hp.1).trans (Nat.floor_le hy0)⟩
  rw [Nat.factorization_eq_zero_of_not_dvd hndvd, pow_zero, logAbundancy_one]

/-- Explicit prime-power evaluation
$\ell(p, a) := \log\bigl(\frac{1 - p^{-(a+1)}}{1 - p^{-1}}\bigr)$ for prime `p`, extended by `0` on
non-primes. -/
noncomputable def primePowLogAbundancy (p a : ℕ) : ℝ :=
  if p.Prime then Real.log ((1 - (p : ℝ) ^ (-(a + 1 : ℤ))) / (1 - (p : ℝ) ^ (-1 : ℤ))) else 0

/-- Defining equation for `primePowLogAbundancy`. -/
theorem primePowLogAbundancy_def (p a : ℕ) :
    primePowLogAbundancy p a =
      if p.Prime then Real.log ((1 - (p : ℝ) ^ (-(a + 1 : ℤ))) / (1 - (p : ℝ) ^ (-1 : ℤ)))
      else 0 := rfl

@[simp, grind =]
theorem primePowLogAbundancy_of_prime {p : ℕ} (hp : p.Prime) (a : ℕ) :
    primePowLogAbundancy p a =
      Real.log ((1 - (p : ℝ) ^ (-(a + 1 : ℤ))) / (1 - (p : ℝ) ^ (-1 : ℤ))) := ite_eq_left hp

@[simp, grind =]
theorem primePowLogAbundancy_of_not_prime {p : ℕ} (hp : ¬ p.Prime) (a : ℕ) :
    primePowLogAbundancy p a = 0 := ite_eq_right hp

/-- At exponent `a = 0`, `primePowLogAbundancy p 0 = 0` for all `p : ℕ` (matching $\ell(1) = 0$). -/
theorem primePowLogAbundancy_zero_right (p : ℕ) : primePowLogAbundancy p 0 = 0 := by
  by_cases hp : p.Prime
  · rw [primePowLogAbundancy_of_prime hp, Nat.cast_zero, zero_add]
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have hne : 1 - (p : ℝ) ^ (-1 : ℤ) ≠ 0 := by
      rw [zpow_neg_one]
      linarith [inv_lt_one_of_one_lt₀ (by linarith : (1 : ℝ) < p)]
    rw [div_self hne, Real.log_one]
  · exact primePowLogAbundancy_of_not_prime hp 0

/-- Closed-form geometric-series formula for `logAbundancy (p ^ a)` at a prime `p` and any exponent
`a : ℕ`: `logAbundancy (p ^ a) = log ((1 - (p⁻¹) ^ (a + 1)) / (1 - p⁻¹))`. -/
theorem logAbundancy_prime_pow {p : ℕ} (hp : p.Prime) (a : ℕ) :
    logAbundancy (p ^ a) = Real.log ((1 - ((p : ℝ)⁻¹) ^ (a + 1)) / (1 - (p : ℝ)⁻¹)) := by
  rw [logAbundancy_def, ArithmeticFunction.sigma_one_apply_prime_pow hp]
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp_pos : 0 < (p : ℝ) := by linarith
  have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
  have hp1_ne : (p : ℝ) - 1 ≠ 0 := by linarith
  have hinv1_ne : 1 - (p : ℝ)⁻¹ ≠ 0 := by
    linarith [inv_lt_one_of_one_lt₀ (by linarith : (1 : ℝ) < p)]
  have hgeom : ((∑ i ∈ range (a + 1), p ^ i : ℕ) : ℝ) =
      ((p : ℝ) ^ (a + 1) - 1) / ((p : ℝ) - 1) := by
    push_cast; exact geom_sum_eq (by linarith : (p : ℝ) ≠ 1) (a + 1)
  rw [hgeom, Nat.cast_pow]; congr 1; rw [inv_pow]
  field_simp [hp_ne, hp1_ne, hinv1_ne]; ring

/-- `zpow` form of `logAbundancy (p ^ a)` matching
$\ell(p^a) = \log\bigl(\frac{1 - p^{-(a+1)}}{1 - p^{-1}}\bigr)$ for prime `p` and all `a : ℕ`. -/
theorem logAbundancy_prime_pow_zpow {p : ℕ} (hp : p.Prime) (a : ℕ) :
    logAbundancy (p ^ a) =
      Real.log ((1 - (p : ℝ) ^ (-(a + 1 : ℤ))) / (1 - (p : ℝ) ^ (-1 : ℤ))) := by
  rw [logAbundancy_prime_pow hp a]; congr 2
  · rw [show (-(a + 1 : ℤ)) = -((a + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
      inv_pow]
  · rw [zpow_neg_one]

/-- For every prime `p` and exponent `a : ℕ`, `primePowLogAbundancy p a = logAbundancy (p ^ a)`. -/
theorem primePowLogAbundancy_eq_logAbundancy_pow {p : ℕ} (hp : p.Prime) (a : ℕ) :
    primePowLogAbundancy p a = logAbundancy (p ^ a) := by
  rw [primePowLogAbundancy_of_prime hp, logAbundancy_prime_pow_zpow hp]

/-- At a prime `p`, `logAbundancy p = Real.log (1 + (p : ℝ)⁻¹)`. -/
theorem logAbundancy_prime {p : ℕ} (hp : p.Prime) :
    logAbundancy p = Real.log (1 + (p : ℝ)⁻¹) := by
  rw [logAbundancy_def, ArithmeticFunction.sigma_one_apply, hp.divisors, sum_pair hp.ne_one.symm]
  have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  push_cast; congr 1; field_simp [hp_ne]; ring

/-- For a fixed prime `p`, `a ↦ logAbundancy (p ^ a)` is strictly increasing on `ℕ`. -/
theorem logAbundancy_prime_pow_strictMono {p : ℕ} (hp : p.Prime) :
    StrictMono (fun a : ℕ ↦ logAbundancy (p ^ a)) := by
  intro a b hab; dsimp only; rw [logAbundancy_prime_pow hp a, logAbundancy_prime_pow hp b]
  have hp1 : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hinv_pos : 0 < (p : ℝ)⁻¹ := inv_pos.mpr (zero_lt_one.trans hp1)
  have hinv_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  have hpow_lt : ((p : ℝ)⁻¹) ^ (b + 1) < ((p : ℝ)⁻¹) ^ (a + 1) :=
    pow_lt_pow_right_of_lt_one₀ hinv_pos hinv_lt (by omega)
  have ha_lt : ((p : ℝ)⁻¹) ^ (a + 1) < 1 := pow_lt_one₀ hinv_pos.le hinv_lt (by omega)
  have hden_pos : 0 < 1 - (p : ℝ)⁻¹ := by linarith
  exact Real.log_lt_log (_root_.div_pos (by linarith) hden_pos)
    ((div_lt_div_iff_of_pos_right hden_pos).mpr (by linarith))

/-- For a fixed prime `p`, `a ↦ logAbundancy (p ^ a)` is monotone on `ℕ`. -/
theorem logAbundancy_prime_pow_mono {p : ℕ} (hp : p.Prime) :
    Monotone (fun a : ℕ ↦ logAbundancy (p ^ a)) := (logAbundancy_prime_pow_strictMono hp).monotone

/-- For any prime `p` and positive exponent `1 ≤ a`, `logAbundancy p ≤ logAbundancy (p ^ a)`. -/
theorem logAbundancy_prime_le_prime_pow {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) :
    logAbundancy p ≤ logAbundancy (p ^ a) := by
  simpa only [pow_one] using logAbundancy_prime_pow_mono hp ha

/-- Uniform Euler-factor upper bound: `logAbundancy (p ^ a) ≤ Real.log (p / (p - 1))`. -/
theorem logAbundancy_prime_pow_le_log_div_sub_one {p : ℕ} (hp : p.Prime) (a : ℕ) :
    logAbundancy (p ^ a) ≤ Real.log ((p : ℝ) / ((p : ℝ) - 1)) := by
  rw [logAbundancy_prime_pow hp a]
  have hp1 : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hp_pos : 0 < (p : ℝ) := zero_lt_one.trans hp1
  have hinv_pos : 0 < (p : ℝ)⁻¹ := inv_pos.mpr hp_pos
  have hinv_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  have hpow_pos : 0 < ((p : ℝ)⁻¹) ^ (a + 1) := pow_pos hinv_pos (a + 1)
  have hpow_lt : ((p : ℝ)⁻¹) ^ (a + 1) < 1 := pow_lt_one₀ hinv_pos.le hinv_lt (by omega)
  have hden_pos : 0 < 1 - (p : ℝ)⁻¹ := by linarith
  have heq : 1 / (1 - (p : ℝ)⁻¹) = (p : ℝ) / ((p : ℝ) - 1) := by
    have hp1_ne : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp [hp_pos.ne', hp1_ne, hden_pos.ne']
  rw [← heq]
  exact Real.log_le_log (_root_.div_pos (by linarith) hden_pos)
    ((div_le_div_iff_of_pos_right hden_pos).mpr (by linarith))

/-- For every prime `p`, `Real.log ((p : ℝ) / ((p : ℝ) - 1)) ≤ 2 / (p : ℝ)`. -/
theorem log_div_sub_one_le_two_div_of_prime {p : ℕ} (hp : p.Prime) :
    Real.log ((p : ℝ) / ((p : ℝ) - 1)) ≤ 2 / (p : ℝ) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp1_pos : 0 < (p : ℝ) - 1 := by linarith
  have hp_pos : 0 < (p : ℝ) := by linarith
  have heq : (p : ℝ) / ((p : ℝ) - 1) = 1 + 1 / ((p : ℝ) - 1) := by field_simp [hp1_pos.ne']; ring
  rw [heq]
  calc Real.log (1 + 1 / ((p : ℝ) - 1))
      ≤ 1 / ((p : ℝ) - 1) := log_one_add_le (div_nonneg zero_le_one hp1_pos.le)
    _ ≤ 2 / (p : ℝ) := by rw [div_le_div_iff₀ hp1_pos hp_pos]; linarith

/-- Uniform prime-reciprocal upper bound: `logAbundancy (p ^ a) ≤ 2 / (p : ℝ)`. -/
theorem logAbundancy_prime_pow_le_two_div {p : ℕ} (hp : p.Prime) (a : ℕ) :
    logAbundancy (p ^ a) ≤ 2 / (p : ℝ) :=
  (logAbundancy_prime_pow_le_log_div_sub_one hp a).trans (log_div_sub_one_le_two_div_of_prime hp)

/-- Lower bound on prime log-abundancy: `1 / (2 * (p : ℝ)) ≤ logAbundancy p`. -/
theorem one_div_two_mul_le_logAbundancy_prime {p : ℕ} (hp : p.Prime) :
    1 / (2 * (p : ℝ)) ≤ logAbundancy p := by
  rw [logAbundancy_prime hp]
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  calc 1 / (2 * (p : ℝ)) = (p : ℝ)⁻¹ / 2 := by ring
    _ ≤ Real.log (1 + (p : ℝ)⁻¹) :=
        half_mul_le_log_one_add (by positivity) (inv_le_one_of_one_le₀ (by linarith))

/-- Upper bound on prime log-abundancy: `logAbundancy p ≤ 1 / (p : ℝ)`. -/
theorem logAbundancy_prime_le_one_div {p : ℕ} (hp : p.Prime) :
    logAbundancy p ≤ 1 / (p : ℝ) := by
  rw [logAbundancy_prime hp, one_div]; exact log_one_add_le (by positivity)

/-- Two-sided linear bounds on prime log-abundancy: `1 / (2 * p) ≤ logAbundancy p ≤ 1 / p`. -/
theorem logAbundancy_prime_bounds {p : ℕ} (hp : p.Prime) :
    1 / (2 * (p : ℝ)) ≤ logAbundancy p ∧ logAbundancy p ≤ 1 / (p : ℝ) :=
  ⟨one_div_two_mul_le_logAbundancy_prime hp, logAbundancy_prime_le_one_div hp⟩

/-- Quadratic error bound on prime log-abundancy: `|logAbundancy p - p⁻¹| ≤ (p⁻¹) ^ 2`. -/
theorem abs_logAbundancy_prime_sub_inv_le {p : ℕ} (hp : p.Prime) :
    |logAbundancy p - (p : ℝ)⁻¹| ≤ ((p : ℝ)⁻¹) ^ 2 := by
  rw [logAbundancy_prime hp]; exact abs_log_one_add_sub_self_le_sq (by positivity)

/-- Along the prime filter `atTop ⊓ 𝓟 {p : ℕ | p.Prime}`, `logAbundancy p - p⁻¹ = O(p⁻²)`. -/
theorem isBigO_logAbundancy_sub_inv_prime :
    (fun p : ℕ ↦ logAbundancy p - (p : ℝ)⁻¹) =O[atTop ⊓ 𝓟 {p : ℕ | p.Prime}]
      (fun p : ℕ ↦ ((p : ℝ)⁻¹) ^ 2) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [mem_inf_of_right (mem_principal_self {p : ℕ | p.Prime})] with p hp
  rw [one_mul, Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _)]
  exact abs_logAbundancy_prime_sub_inv_le hp

/-- Asymptotic equivalence $g(p) \sim p^{-1}$ along the primes (`atTop ⊓ 𝓟 {p : ℕ | p.Prime}`). -/
theorem isEquivalent_logAbundancy_inv_prime :
    (fun p : ℕ ↦ logAbundancy p) ~[atTop ⊓ 𝓟 {p : ℕ | p.Prime}] (fun p : ℕ ↦ (p : ℝ)⁻¹) := by
  rw [IsEquivalent, isLittleO_iff]; intro c hc
  obtain ⟨N, hN⟩ : ∃ N : ℕ, 1 ≤ N ∧ (N : ℝ)⁻¹ ≤ c := by
    refine ⟨⌈c⁻¹⌉₊ + 1, by omega, ?_⟩
    have hpos : 0 < (⌈c⁻¹⌉₊ + 1 : ℝ) := by positivity
    rw [inv_le_comm₀ (by exact_mod_cast hpos) hc]
    exact (Nat.le_ceil c⁻¹).trans (by exact_mod_cast Nat.le_succ _)
  filter_upwards [mem_inf_of_left (eventually_ge_atTop N),
    mem_inf_of_right (mem_principal_self {p : ℕ | p.Prime})] with p hpN hp
  have hp_pos : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hN_pos : 0 < (N : ℝ) := by exact_mod_cast hN.1
  have hinv_le : (p : ℝ)⁻¹ ≤ c := (inv_anti₀ hN_pos (by exact_mod_cast hpN)).trans hN.2
  rw [Pi.sub_apply, Real.norm_eq_abs, Real.norm_of_nonneg (inv_nonneg.mpr hp_pos.le)]
  calc |logAbundancy p - (p : ℝ)⁻¹|
      ≤ ((p : ℝ)⁻¹) ^ 2 := abs_logAbundancy_prime_sub_inv_le hp
    _ = (p : ℝ)⁻¹ * (p : ℝ)⁻¹ := sq _
    _ ≤ c * (p : ℝ)⁻¹ := mul_le_mul_of_nonneg_right hinv_le (inv_nonneg.mpr hp_pos.le)

/-- Logarithmic reformulation of $\sigma(n + 1) = k \sigma(n)$: for `1 ≤ k` and `1 ≤ n`,
`n ∈ erdosSierpinskiGenSet k ↔ logAbundancy (n + 1) - logAbundancy n = log k - log (1 + 1 / n)`. -/
theorem mem_erdosSierpinskiGenSet_iff_logAbundancy_sub {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    n ∈ erdosSierpinskiGenSet k ↔
      logAbundancy (n + 1) - logAbundancy n = Real.log (k : ℝ) - Real.log (1 + 1 / (n : ℝ)) := by
  rw [mem_erdosSierpinskiGenSet_iff_sigma_eq, logAbundancy_def, logAbundancy_def]
  have hk_pos : 0 < (k : ℝ) := by exact_mod_cast hk
  have hn_pos : 0 < (n : ℝ) := by exact_mod_cast hn
  have hn1_pos : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
  have hσn_pos : 0 < (σ 1 n : ℝ) := by exact_mod_cast sigma_one_pos (by omega)
  have hσn1_pos : 0 < (σ 1 (n + 1) : ℝ) := by exact_mod_cast sigma_one_pos (by omega)
  have h1n_eq : 1 + 1 / (n : ℝ) = ((n + 1 : ℕ) : ℝ) / (n : ℝ) := by
    push_cast; field_simp [hn_pos.ne']
  have h1n_pos : 0 < 1 + 1 / (n : ℝ) := by positivity
  rw [← Real.log_div (_root_.div_pos hσn1_pos hn1_pos).ne' (_root_.div_pos hσn_pos hn_pos).ne',
    ← Real.log_div hk_pos.ne' h1n_pos.ne', h1n_eq]
  have hlhs_pos : 0 < ((σ 1 (n + 1) : ℝ) / ((n + 1 : ℕ) : ℝ)) / ((σ 1 n : ℝ) / (n : ℝ)) :=
    _root_.div_pos (_root_.div_pos hσn1_pos hn1_pos) (_root_.div_pos hσn_pos hn_pos)
  have hrhs_pos : 0 < (k : ℝ) / (((n + 1 : ℕ) : ℝ) / (n : ℝ)) :=
    _root_.div_pos hk_pos (_root_.div_pos hn1_pos hn_pos)
  rw [Real.log_injOn_pos.eq_iff hlhs_pos hrhs_pos]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hcast : (σ 1 (n + 1) : ℝ) = (k : ℝ) * (σ 1 n : ℝ) := by exact_mod_cast h
    rw [hcast]; field_simp [hn_pos.ne', hn1_pos.ne', hσn_pos.ne']
  · have hcast : (σ 1 (n + 1) : ℝ) = (k : ℝ) * (σ 1 n : ℝ) := by
      field_simp [hn_pos.ne', hn1_pos.ne', hσn_pos.ne'] at h; linarith
    exact_mod_cast hcast

/-- Forward implication of `mem_erdosSierpinskiGenSet_iff_logAbundancy_sub`. -/
theorem logAbundancy_sub_of_mem_erdosSierpinskiGenSet {k n : ℕ} (hk : 1 ≤ k)
    (h : n ∈ erdosSierpinskiGenSet k) :
    logAbundancy (n + 1) - logAbundancy n = Real.log (k : ℝ) - Real.log (1 + 1 / (n : ℝ)) :=
  (mem_erdosSierpinskiGenSet_iff_logAbundancy_sub hk
    (mem_erdosSierpinskiGenSet_iff.mp h).1).mp h

end PrimePowerLogAbundancy

/-! ### 4. Chebyshev Upper Bound $\vartheta(x) < 1.02 x$ and Period-Modulus Identity -/

/-- Quantitative Prime Number Theorem upper bound: there exists `X₀ ≥ 2` such that
`Chebyshev.theta x < (102 / 100) * x` for all `x ≥ X₀`. -/
theorem exists_theta_lt_102 :
    ∃ X₀ : ℝ, 2 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x → Chebyshev.theta x < (102 / 100 : ℝ) * x := by
  obtain ⟨c, C, hc, hC, htheta⟩ := Chebyshev.exists_abs_theta_sub_self_le_exp_sqrt_log
  set s₀ : ℝ := max 0 (Real.log (100 * C) / c)
  refine ⟨max 2 (Real.exp (s₀ ^ 2)), le_max_left _ _, fun x hx ↦ ?_⟩
  have hx2 : 2 ≤ x := (le_max_left _ _).trans hx
  have hx_pos : 0 < x := by linarith
  have hlog : s₀ ^ 2 ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos (s₀ ^ 2)) ((le_max_right _ _).trans hx)
    rwa [Real.log_exp] at h
  have hs : Real.log (100 * C) / c ≤ Real.sqrt (Real.log x) :=
    (le_max_right _ _).trans ((Real.sqrt_sq (le_max_left _ _)).symm.trans_le
      (Real.sqrt_le_sqrt hlog))
  have hmul : Real.log (100 * C) ≤ c * Real.sqrt (Real.log x) := by
    rw [mul_comm c]; exact (div_le_iff₀ hc).mp hs
  have hexp : Real.exp (-c * Real.sqrt (Real.log x)) ≤ (1 / 100 : ℝ) / C := by
    calc Real.exp (-c * Real.sqrt (Real.log x))
        ≤ Real.exp (-Real.log (100 * C)) := Real.exp_le_exp.mpr (by linarith)
      _ = (100 * C)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
      _ = (1 / 100 : ℝ) / C := by field_simp [hC.ne']
  have herr : |Chebyshev.theta x - x| ≤ (1 / 100 : ℝ) * x := by
    calc |Chebyshev.theta x - x|
        ≤ C * x * Real.exp (-c * Real.sqrt (Real.log x)) := htheta x hx2
      _ ≤ C * x * ((1 / 100 : ℝ) / C) := mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = (1 / 100 : ℝ) * x := by field_simp [hC.ne']
  linarith [(abs_le.mp herr).2]

/-- Eventual Chebyshev upper bound: `Chebyshev.theta x < 1.02 * x` eventually along `atTop`. -/
theorem eventually_theta_lt_102 :
    ∀ᶠ x : ℝ in atTop, Chebyshev.theta x < (102 / 100 : ℝ) * x :=
  let ⟨X₀, _, hX₀⟩ := exists_theta_lt_102; (eventually_ge_atTop X₀).mono hX₀

/-- Logarithm of the prime-power period modulus $M_{y,r} = \prod_{p \le y} p^r$. -/
theorem log_prod_primesLE_pow_eq_mul_theta (y : ℝ) (r : ℕ) :
    Real.log ((∏ p ∈ Nat.primesLE ⌊y⌋₊, p ^ r : ℕ) : ℝ) = (r : ℝ) * Chebyshev.theta y := by
  push_cast
  rw [Real.log_prod (fun p hp ↦ pow_ne_zero r
    (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primesLE hp).ne_zero))]
  simp_rw [Real.log_pow, ← Finset.mul_sum]
  rw [Chebyshev.theta_eq_sum_Icc, Nat.primesLE_eq_filter_Icc_zero]

/-- Exponential identity for the prime-power period modulus $M_{y,r} = \prod_{p \le y} p^r$. -/
theorem prod_primesLE_pow_eq_exp_mul_theta (y : ℝ) (r : ℕ) :
    ((∏ p ∈ Nat.primesLE ⌊y⌋₊, p ^ r : ℕ) : ℝ) = Real.exp ((r : ℝ) * Chebyshev.theta y) := by
  have hpos : 0 < ((∏ p ∈ Nat.primesLE ⌊y⌋₊, p ^ r : ℕ) : ℝ) := by
    exact_mod_cast Finset.prod_pos fun p hp ↦ pow_pos (Nat.prime_of_mem_primesLE hp).pos r
  rw [← log_prod_primesLE_pow_eq_mul_theta y r, Real.exp_log hpos]

/-! ### 5. Mertens Prime-Reciprocal Tail and Effective-Prime Lower Bounds -/

/-- Geometric-series evaluation `∑' k : ℕ, 1 / p ^ (k + 2) = 1 / (p * (p - 1))` for prime `p`. -/
theorem tsum_one_div_prime_pow_succ_succ {p : ℕ} (hp : p.Prime) :
    (∑' k : ℕ, 1 / (p : ℝ) ^ (k + 2)) = 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp_pos : 0 < (p : ℝ) := by linarith
  have hp1_pos : 0 < (p : ℝ) - 1 := by linarith
  have hcongr : (fun k : ℕ ↦ 1 / (p : ℝ) ^ (k + 2)) =
      fun k : ℕ ↦ (1 / (p : ℝ) ^ 2) * ((p : ℝ)⁻¹) ^ k := by
    ext k; rw [pow_add, ← one_div_mul_one_div, inv_pow, one_div, mul_comm]
  rw [hcongr, tsum_mul_left,
    tsum_geometric_of_lt_one (inv_nonneg.mpr hp_pos.le) (inv_lt_one_of_one_lt₀ (by linarith))]
  field_simp [hp_pos.ne', hp1_pos.ne']

private lemma one_div_prime_mul_sub_one_le_two_div_sq {p : ℕ} (hp : p.Prime) :
    1 / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 2 * (1 / (p : ℝ) ^ 2) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp_pos : 0 < (p : ℝ) := by linarith
  have hp1_pos : 0 < (p : ℝ) - 1 := by linarith
  rw [mul_one_div, div_le_div_iff₀ (mul_pos hp_pos hp1_pos) (sq_pos_of_pos hp_pos)]; nlinarith

/-- Summability of `1 / (p * (p - 1))` over all prime numbers `p`. -/
theorem summable_prime_one_div_mul_sub_one :
    Summable (fun p : ℕ ↦ if p.Prime then 1 / ((p : ℝ) * ((p : ℝ) - 1)) else 0) := by
  refine (EulerProduct.summable_prime_one_div_sq.mul_left 2).of_nonneg_of_le
    (fun p ↦ ?_) (fun p ↦ ?_)
  · split_ifs with hp
    · have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
      exact div_nonneg zero_le_one (mul_nonneg (by linarith) (by linarith))
    · exact le_rfl
  · split_ifs with hp
    · exact one_div_prime_mul_sub_one_le_two_div_sq hp
    · simp

/-- For every real cutoff `y`, `∑_{p > y} 1 / (p * (p - 1))` over primes is summable. -/
theorem summable_prime_gt_one_div_mul_sub_one (y : ℝ) :
    Summable
      (fun p : ℕ ↦ if p.Prime ∧ y < (p : ℝ) then 1 / ((p : ℝ) * ((p : ℝ) - 1)) else 0) := by
  refine summable_prime_one_div_mul_sub_one.of_nonneg_of_le (fun p ↦ ?_) (fun p ↦ ?_)
  · by_cases hp : p.Prime ∧ y < (p : ℝ)
    · rw [ite_eq_left hp]; have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.1.two_le
      exact div_nonneg zero_le_one (mul_nonneg (by linarith) (by linarith))
    · rw [ite_eq_right hp]
  · by_cases hp : p.Prime
    · by_cases hy_lt : y < (p : ℝ)
      · rw [ite_eq_left ⟨hp, hy_lt⟩, ite_eq_left hp]
      · rw [ite_eq_right (fun h ↦ hy_lt h.2), ite_eq_left hp]
        have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
        exact div_nonneg zero_le_one (mul_nonneg (by linarith) (by linarith))
    · rw [ite_eq_right (fun h ↦ hp h.1), ite_eq_right hp]

/-- Explicit prime-tail bound: for every real number `y > exp 1`,
`∑_{p > y} 1 / (p * (p - 1)) ≤ (8 * log 4) / (y * log y)`. -/
theorem tsum_prime_gt_one_div_mul_sub_one_le {y : ℝ} (hy : Real.exp 1 < y) :
    (∑' p : ℕ, if p.Prime ∧ y < (p : ℝ) then 1 / ((p : ℝ) * ((p : ℝ) - 1)) else 0) ≤
      (8 * Real.log 4) / (y * Real.log y) := by
  calc (∑' p : ℕ, if p.Prime ∧ y < (p : ℝ) then 1 / ((p : ℝ) * ((p : ℝ) - 1)) else 0)
      ≤ ∑' p : ℕ, 2 * (if p.Prime ∧ y < (p : ℝ) then 1 / (p : ℝ) ^ 2 else 0) := by
          refine (summable_prime_gt_one_div_mul_sub_one y).tsum_le_tsum (fun p ↦ ?_)
            ((EulerProduct.summable_prime_gt_one_div_sq y).mul_left 2)
          split_ifs with hp
          · exact one_div_prime_mul_sub_one_le_two_div_sq hp.1
          · simp
    _ = 2 * ∑' p : ℕ, (if p.Prime ∧ y < (p : ℝ) then 1 / (p : ℝ) ^ 2 else 0) := tsum_mul_left
    _ ≤ 2 * (4 * Real.log 4 / (y * Real.log y)) :=
        mul_le_mul_of_nonneg_left (EulerProduct.tsum_prime_gt_one_div_sq_le hy) zero_le_two
    _ = (8 * Real.log 4) / (y * Real.log y) := by ring

/-- Mertens' asymptotic equivalence `EulerProduct.mertensSecondSum x ~ log (log x)` as `x → ∞`. -/
theorem isEquivalent_mertensSecondSum_log_log :
    EulerProduct.mertensSecondSum ~[atTop] (fun x : ℝ ↦ Real.log (Real.log x)) := by
  rw [IsEquivalent]
  have hloglog : Tendsto (fun x : ℝ ↦ Real.log (Real.log x)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hdiv : Tendsto
      (fun x : ℝ ↦
        (EulerProduct.mertensSecondSum x - Real.log (Real.log x)) / Real.log (Real.log x))
      atTop (𝓝 0) :=
    EulerProduct.tendsto_mertensSecondSum_sub_log_log.div_atTop hloglog
  refine (isLittleO_iff_tendsto' ?_).mpr hdiv
  filter_upwards [hloglog.eventually_gt_atTop 0] with x hx hzero
  exact absurd hzero hx.ne'

/-- Asymptotic equivalence `∑_{p ≤ x} 2 / p ~ 2 * log (log x)` as `x → ∞`. -/
theorem isEquivalent_sum_primesLE_two_div :
    (fun x : ℝ ↦ ∑ p ∈ Nat.primesLE ⌊x⌋₊, (2 / (p : ℝ))) ~[atTop]
      (fun x : ℝ ↦ 2 * Real.log (Real.log x)) := by
  have heq : (fun x : ℝ ↦ ∑ p ∈ Nat.primesLE ⌊x⌋₊, (2 / (p : ℝ))) =
      fun x : ℝ ↦ 2 * EulerProduct.mertensSecondSum x := by
    ext x; rw [EulerProduct.mertensSecondSum_eq, Finset.mul_sum]
    exact sum_congr rfl fun p _ ↦ by ring
  rw [heq]
  exact (IsEquivalent.refl (u := fun _ : ℝ ↦ (2 : ℝ))).mul isEquivalent_mertensSecondSum_log_log

/-- For `y ≥ 5`, removing the primes `2` and `3` from `2 * EulerProduct.mertensSecondSum y` yields
the exact
identity `∑_{5 ≤ p ≤ ⌊y⌋₊} 2 / p = 2 * EulerProduct.mertensSecondSum y - 5 / 3`. -/
theorem sum_prime_Icc_five_two_div_eq {y : ℝ} (hy : 5 ≤ y) :
    (∑ p ∈ (Icc 5 ⌊y⌋₊).filter Nat.Prime, (2 / (p : ℝ))) =
      2 * EulerProduct.mertensSecondSum y - 5 / 3 := by
  have hfl : 5 ≤ ⌊y⌋₊ := Nat.le_floor (by exact_mod_cast hy)
  have hsplit : Nat.primesLE ⌊y⌋₊ = ({2, 3} : Finset ℕ) ∪ (Icc 5 ⌊y⌋₊).filter Nat.Prime := by
    ext p
    simp only [Nat.mem_primesLE, mem_union, mem_insert, mem_singleton, mem_filter, mem_Icc]
    refine ⟨fun ⟨hple, hp⟩ ↦ ?_, fun h ↦ ?_⟩
    · by_cases hp5 : 5 ≤ p
      · exact Or.inr ⟨⟨hp5, hple⟩, hp⟩
      · have hp2 : 2 ≤ p := hp.two_le
        interval_cases p
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr rfl)
        · exact absurd hp (by decide : ¬ Nat.Prime 4)
    · rcases h with (rfl | rfl) | ⟨⟨_, hple⟩, hp⟩
      · exact ⟨by omega, Nat.prime_two⟩
      · exact ⟨by omega, Nat.prime_three⟩
      · exact ⟨hple, hp⟩
  have hdisj : Disjoint ({2, 3} : Finset ℕ) ((Icc 5 ⌊y⌋₊).filter Nat.Prime) := by
    rw [disjoint_left]
    intro p hp₁ hp₂
    simp only [mem_insert, mem_singleton] at hp₁
    rw [mem_filter, mem_Icc] at hp₂
    rcases hp₁ with rfl | rfl <;> omega
  have hmert : 2 * EulerProduct.mertensSecondSum y = ∑ p ∈ Nat.primesLE ⌊y⌋₊, (2 / (p : ℝ)) := by
    rw [EulerProduct.mertensSecondSum_eq, Finset.mul_sum]
    exact sum_congr rfl fun p _ ↦ by ring
  rw [hmert, hsplit, sum_union hdisj, sum_pair (by decide : (2 : ℕ) ≠ 3)]
  norm_num

/-- Asymptotic equivalence `∑_{5 ≤ p ≤ y} 2 / p ~ 2 * log (log y)` for the effective-prime
reciprocal sum as `y → ∞`. -/
theorem isEquivalent_sum_prime_Icc_five_two_div :
    (fun y : ℝ ↦ ∑ p ∈ (Icc 5 ⌊y⌋₊).filter Nat.Prime, (2 / (p : ℝ))) ~[atTop]
      (fun y : ℝ ↦ 2 * Real.log (Real.log y)) := by
  rw [IsEquivalent]
  have hloglog : Tendsto (fun y : ℝ ↦ 2 * Real.log (Real.log y)) atTop atTop :=
    Tendsto.const_mul_atTop zero_lt_two (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)
  have hlim : Tendsto
      (fun y : ℝ ↦ 2 * (EulerProduct.mertensSecondSum y - Real.log (Real.log y)) - 5 / 3)
      atTop (𝓝 (2 * EulerProduct.meisselMertensConstant - 5 / 3)) :=
    (EulerProduct.tendsto_mertensSecondSum_sub_log_log.const_mul 2).sub tendsto_const_nhds
  have hdiv : Tendsto
      (fun y : ℝ ↦ (2 * (EulerProduct.mertensSecondSum y - Real.log (Real.log y)) - 5 / 3) /
        (2 * Real.log (Real.log y)))
      atTop (𝓝 0) :=
    hlim.div_atTop hloglog
  refine (isLittleO_iff_tendsto' ?_).mpr (hdiv.congr' ?_)
  · filter_upwards [hloglog.eventually_gt_atTop 0] with y hy hzero
    exact absurd hzero hy.ne'
  · filter_upwards [eventually_ge_atTop (5 : ℝ)] with y hy
    rw [Pi.sub_apply, sum_prime_Icc_five_two_div_eq hy]; ring

/-- Quantitative effective-prime Mertens lower bound: there exists `Y₀ ≥ 5` such that for all
`y ≥ Y₀`, `Real.log (Real.log y) ≤ ∑_{5 ≤ p ≤ ⌊y⌋₊} 2 / p`. -/
theorem exists_log_log_le_sum_prime_Icc_five_two_div :
    ∃ Y₀ : ℝ, 5 ≤ Y₀ ∧ ∀ y : ℝ, Y₀ ≤ y →
      Real.log (Real.log y) ≤ ∑ p ∈ (Icc 5 ⌊y⌋₊).filter Nat.Prime, (2 / (p : ℝ)) := by
  set C₀ : ℝ := max 1 (11 / 3 - 2 * EulerProduct.meisselMertensConstant)
  set Y₀ : ℝ := max 5 (Real.exp (max 30 (Real.exp C₀)))
  refine ⟨Y₀, le_max_left _ _, fun y hy ↦ ?_⟩
  have hy5 : 5 ≤ y := (le_max_left _ _).trans hy
  have hy_exp : Real.exp (max 30 (Real.exp C₀)) ≤ y := (le_max_right _ _).trans hy
  have hlog_ge : max 30 (Real.exp C₀) ≤ Real.log y := by
    have h := Real.log_le_log (Real.exp_pos _) hy_exp
    rwa [Real.log_exp] at h
  have hlog30 : 30 ≤ Real.log y := (le_max_left _ _).trans hlog_ge
  have hlog_pos : 0 < Real.log y := by linarith
  have hdiv_le : 30 / Real.log y ≤ 1 := (div_le_one hlog_pos).mpr hlog30
  have hloglog_ge : C₀ ≤ Real.log (Real.log y) := by
    have h := Real.log_le_log (Real.exp_pos C₀) ((le_max_right _ _).trans hlog_ge)
    rwa [Real.log_exp] at h
  have hC₀_ge : 11 / 3 - 2 * EulerProduct.meisselMertensConstant ≤ Real.log (Real.log y) :=
    (le_max_right _ _).trans hloglog_ge
  have hmert := EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le
    (by linarith : 2 ≤ y)
  have hmert_low : Real.log (Real.log y) + EulerProduct.meisselMertensConstant - 15 / Real.log y ≤
      EulerProduct.mertensSecondSum y := by linarith [(abs_le.mp hmert).1]
  rw [sum_prime_Icc_five_two_div_eq hy5]
  have h30 : 2 * (15 / Real.log y) = 30 / Real.log y := by ring
  linarith

/-- Eventual effective-prime Mertens lower bound:
`Real.log (Real.log y) ≤ ∑_{5 ≤ p ≤ ⌊y⌋₊} 2 / p` eventually along `atTop`. -/
theorem eventually_log_log_le_sum_prime_Icc_five_two_div :
    ∀ᶠ y : ℝ in atTop,
      Real.log (Real.log y) ≤ ∑ p ∈ (Icc 5 ⌊y⌋₊).filter Nat.Prime, (2 / (p : ℝ)) := by
  obtain ⟨Y₀, _, hY₀⟩ := exists_log_log_le_sum_prime_Icc_five_two_div
  exact (eventually_ge_atTop Y₀).mono hY₀

end Papers.arxiv_2605_21524
