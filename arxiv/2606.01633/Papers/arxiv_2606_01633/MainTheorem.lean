module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell, "On a problem on a
   generalization of Euler's totient function", arXiv:2606.01633,
   https://arxiv.org/abs/2606.01633. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.GaussSum.WeightedGaussSum.PowerTotient
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2606_01633.TriangularBernoulli

import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Papers.arxiv_2606_01633.FermatElimination

/-!
# Dirichlet Reduction and Full Resolution of the Totient Power-Divisibility Conjecture

This module formalizes the power-weighted totient evaluations, Dirichlet primes-in-arithmetic-
progressions reduction, and the complete determination $\mathcal{D}_1 = \{1, 3, 15\}$ from
John M. Campbell, *On a problem on a generalization of Euler's totient function*
(`arXiv:2606.01633`), proved unconditionally under standard Lean axioms.

For $s \ge 0$, let $\varphi_s(n) = \sum_{\substack{1 \le a \le n \\ \gcd(a, n) = 1}} a^s$
(`ArithmeticFunction.coprimePowSum`) and
$$\mathcal{D}_s = \{k \ge s : \forall n \ge 1,\ \varphi_s(n) \mid \varphi_k(n)\}.$$
Combining Singh's Möbius–Bernoulli expansion of $\varphi_k(n)$ for odd $k > 1$ with Euler's
totient product on squarefree integers $n \equiv 1 \pmod L$ constructed from primes $p \equiv 1
\pmod L$ via Dirichlet's theorem shows that every $k \in \mathcal{D}_1$ with $k > 1$ is odd and
forces integrality of the Bernoulli odd-power sums $C_k(v)$ for all $v \ge 1$. Together with the
Stirling–Bernoulli triangular reduction (`TriangularBernoulli`) and the von Staudt–Clausen Fermat
tower elimination (`FermatElimination`), this proves $\mathcal{D}_1 \subseteq \{1, 3, 15\}$. We
also establish the reverse inclusion $\{1, 3, 15\} \subseteq \mathcal{D}_1$ unconditionally for all
$n \ge 1$, yielding $\mathcal{D}_1 = \{1, 3, 15\}$.

## Main declarations

* `Papers.arxiv_2606_01633.two_mul_coprimePowSum_one_eq`,
  `Papers.arxiv_2606_01633.coprimePowSum_one_eq_rat`,
  `Papers.arxiv_2606_01633.not_coprimePowSum_one_eq_rat_at_one`,
  `Papers.arxiv_2606_01633.coprimePowSum_two_eq_rat`: Apostol's closed-form evaluations of
  $\varphi_1(n)$ and $\varphi_2(n)$ for $n > 1$, plus sharpness at $n = 1$.
* `Papers.arxiv_2606_01633.totientDivisibilitySet`,
  `Papers.arxiv_2606_01633.totientDivisibilitySet_zero_eq`,
  `Papers.arxiv_2606_01633.odd_of_mem_totientDivisibilitySet_one`: the totient power-divisibility
  set $\mathcal{D}_s$, the benchmark evaluation $\mathcal{D}_0 = \{0\}$, and oddness of all
  elements of $\mathcal{D}_1$.
* `Papers.arxiv_2606_01633.sum_Icc_pow_eq_bernoulli`,
  `Papers.arxiv_2606_01633.coprimePowSum_eq_sum_divisors_moebius`,
  `Papers.arxiv_2606_01633.moebiusPrimeFactorSum`,
  `Papers.arxiv_2606_01633.coprimePowSum_eq_sum_bernoulli_moebiusPrimeFactorSum`,
  `Papers.arxiv_2606_01633.coprimePowSum_odd_eq_sum_even_bernoulli`: Faulhaber's formula and
  Singh's Möbius–Bernoulli identities for $\varphi_k(n)$.
* `Papers.arxiv_2606_01633.prod_primeFactors_one_sub_pow_of_squarefree`,
  `Papers.arxiv_2606_01633.coprimePowSum_div_coprimePowSum_one_of_squarefree`,
  `Papers.arxiv_2606_01633.exists_squarefree_card_primeFactors_eq_and_mod_eq_one`,
  `Papers.arxiv_2606_01633.bernoulliOddSum_mem_int_range_of_mem_totientDivisibilitySet_one`:
  squarefree Euler-product quotient formula and Dirichlet primes-in-AP integrality of $C_k(v)$.
* `Papers.arxiv_2606_01633.totientDivisibilitySet_one_subset`,
  `Papers.arxiv_2606_01633.three_mem_totientDivisibilitySet_one`,
  `Papers.arxiv_2606_01633.fifteen_mem_totientDivisibilitySet_one`,
  `Papers.arxiv_2606_01633.subset_totientDivisibilitySet_one`,
  `Papers.arxiv_2606_01633.totientDivisibilitySet_one_eq`: complete proof of
  $\mathcal{D}_1 \subseteq \{1, 3, 15\}$, $\{1, 3, 15\} \subseteq \mathcal{D}_1$, and
  $\mathcal{D}_1 = \{1, 3, 15\}$.

## Source correspondence

* Section 1, Equation `(2)` (`\label{phi1eval}`, lines 84–85):
  `two_mul_coprimePowSum_one_eq`, `coprimePowSum_one_eq_rat`,
  `not_coprimePowSum_one_eq_rat_at_one`, `coprimePowSum_two_eq_rat`.
* Section 1 & Section 2 definition of $\mathcal{D}_s$ and $n = 3$ parity (lines 57–58, 90–91,
  241–244): `totientDivisibilitySet`, `totientDivisibilitySet_def`,
  `mem_totientDivisibilitySet_iff`, `self_mem_totientDivisibilitySet`,
  `totientDivisibilitySet_zero_eq`, `coprimePowSum_three_right`, `coprimePowSum_one_three`,
  `odd_of_mem_totientDivisibilitySet_one`.
* Section 2, Faulhaber's formula and Equations `(19)`–`(21)` (`\label{inclusionex}`, lines 250–271):
  `sum_Icc_pow_eq_bernoulli`, `coprimePowSum_eq_sum_divisors_moebius`, `moebiusPrimeFactorSum`,
  `moebiusPrimeFactorSum_def`, `moebiusPrimeFactorSum_eq_prod_primeFactors`,
  `moebiusPrimeFactorSum_zero`, `moebiusPrimeFactorSum_one_of_one_lt`,
  `coprimePowSum_eq_sum_bernoulli_moebiusPrimeFactorSum`,
  `coprimePowSum_odd_eq_sum_even_bernoulli`.
* Section 2, Equations `(22)`–`(26)` (`\label{prodgeom}`, `\label{n1modL}`–`\label{intBernoulli}`,
  lines 276–342): `prod_primeFactors_one_sub_pow_of_squarefree`,
  `coprimePowSum_div_coprimePowSum_one_of_squarefree`,
  `exists_squarefree_card_primeFactors_eq_and_mod_eq_one`,
  `bernoulliOddSum_mem_int_range_of_mem_totientDivisibilitySet_one`.
* Theorem 1 (`\label{maintheorem}`, lines 234–236) and full conjecture resolution (lines 488–491):
  `totientDivisibilitySet_one_subset`, `three_mem_totientDivisibilitySet_one`,
  `fifteen_mem_totientDivisibilitySet_one`, `subset_totientDivisibilitySet_one`,
  `totientDivisibilitySet_one_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_01633

open PaperLib

/-! ### Apostol's closed forms for $\varphi_1(n)$ and $\varphi_2(n)$ -/

/-- For every integer $n > 1$, twice the coprime residue sum $\varphi_1(n)$ equals
$n \varphi(n)$. -/
theorem two_mul_coprimePowSum_one_eq {n : ℕ} (hn : 1 < n) :
    2 * ArithmeticFunction.coprimePowSum 1 n = n * n.totient := by
  let S : Finset ℕ := (Finset.Icc 1 n).filter (Nat.Coprime · n)
  have h1 : ArithmeticFunction.coprimePowSum 1 n = ∑ m ∈ S, m := by
    rw [ArithmeticFunction.coprimePowSum_apply_of_ne_zero 1 (by omega)]
    simp [S]
  have hcard : S.card = n.totient := by
    have h0 := ArithmeticFunction.coprimePowSum_apply_of_ne_zero 0 (by omega : n ≠ 0)
    have htot := congrArg (fun f : ArithmeticFunction ℕ ↦ f n)
      ArithmeticFunction.coprimePowSum_zero_left
    rw [ArithmeticFunction.totient_apply] at htot
    simpa [S] using h0.symm.trans htot
  have hmem_sub : ∀ m ∈ S, n - m ∈ S := by
    intro m hm
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at hm ⊢
    rcases hm with ⟨⟨hm1, hmn⟩, hcop⟩
    have hne : m ≠ n := by
      intro hmn_eq
      have hn1 : n = 1 := by simpa [hmn_eq] using hcop
      omega
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [Nat.Coprime] at hcop ⊢
    apply Nat.eq_one_of_dvd_one
    rw [← hcop]
    refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
    have hm_eq : m = n - (n - m) := by omega
    conv_rhs => rw [hm_eq]
    exact Nat.dvd_sub (Nat.gcd_dvd_right (n - m) n) (Nat.gcd_dvd_left (n - m) n)
  have hrefl : ∑ m ∈ S, (n - m) = ∑ m ∈ S, m := by
    refine Finset.sum_nbij' (fun m ↦ n - m) (fun m ↦ n - m) hmem_sub hmem_sub ?_ ?_ fun _ _ ↦ rfl
    · intro m hm
      have hmn : m ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
      omega
    · intro m hm
      have hmn : m ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
      omega
  have hpair : ∑ m ∈ S, m + ∑ m ∈ S, (n - m) = n * S.card := by
    rw [← Finset.sum_add_distrib]
    have hconst : ∑ m ∈ S, (m + (n - m)) = ∑ _m ∈ S, n := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmn : m ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
      omega
    rw [hconst, Finset.sum_const, smul_eq_mul, mul_comm]
  calc
    2 * ArithmeticFunction.coprimePowSum 1 n = ∑ m ∈ S, m + ∑ m ∈ S, m := by rw [h1, two_mul]
    _ = ∑ m ∈ S, m + ∑ m ∈ S, (n - m) := by rw [hrefl]
    _ = n * S.card := hpair
    _ = n * n.totient := by rw [hcard]

/-- Rational form of Apostol's identity $\varphi_1(n) = \frac{1}{2} n \varphi(n)$ for $n > 1$. -/
theorem coprimePowSum_one_eq_rat {n : ℕ} (hn : 1 < n) :
    (ArithmeticFunction.coprimePowSum 1 n : ℚ) = (1 / 2 : ℚ) * (n : ℚ) * (n.totient : ℚ) := by
  have h := congrArg (Nat.cast (R := ℚ)) (two_mul_coprimePowSum_one_eq hn)
  push_cast at h
  linarith

/-- Sharpness of the hypothesis $1 < n$ in `coprimePowSum_one_eq_rat`: at $n = 1$,
$\varphi_1(1) = 1 \neq \frac{1}{2} \cdot 1 \cdot \varphi(1)$. -/
theorem not_coprimePowSum_one_eq_rat_at_one :
    ¬ ((ArithmeticFunction.coprimePowSum 1 1 : ℚ) =
      (1 / 2 : ℚ) * ((1 : ℕ) : ℚ) * ((1 : ℕ).totient : ℚ)) := by
  rw [ArithmeticFunction.coprimePowSum_one, Nat.totient_one]
  norm_num

private theorem sum_Icc_sq_rat (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n, (j : ℚ) ^ 2 =
      (n : ℚ) ^ 3 / 3 + (n : ℚ) ^ 2 / 2 + (n : ℚ) / 6 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    push_cast
    ring

private theorem sum_divisorsAntidiagonal_moebius_mul_rat (n : ℕ) :
    ∑ x ∈ n.divisorsAntidiagonal, (ArithmeticFunction.moebius x.1 : ℚ) * (x.2 : ℚ) =
      (n.totient : ℚ) := by
  have hJ := congrArg (fun f : ArithmeticFunction ℚ ↦ f n)
    (ArithmeticFunction.coe_jordanTotient_eq_pow_mul_moebius (R := ℚ) 1)
  rw [ArithmeticFunction.jordanTotient_one_left, ArithmeticFunction.natCoe_apply,
    ArithmeticFunction.totient_apply, ArithmeticFunction.mul_apply] at hJ
  simp_rw [ArithmeticFunction.intCoe_apply] at hJ
  rw [Nat.sum_divisorsAntidiagonal
    (f := fun x y ↦ (ArithmeticFunction.pow 1 : ArithmeticFunction ℚ) x *
      (ArithmeticFunction.moebius y : ℚ))] at hJ
  rw [Nat.sum_divisorsAntidiagonal'
    (f := fun x y ↦ (ArithmeticFunction.moebius x : ℚ) * (y : ℚ))]
  refine Eq.trans ?_ hJ.symm
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
  simp [ArithmeticFunction.pow_apply, hd0, mul_comm]

private theorem sum_divisorsAntidiagonal_moebius_eq_zero_of_one_lt {n : ℕ} (hn : 1 < n) :
    ∑ x ∈ n.divisorsAntidiagonal, (ArithmeticFunction.moebius x.1 : ℚ) = 0 := by
  have hJ := congrArg (fun f : ArithmeticFunction ℚ ↦ f n)
    (ArithmeticFunction.coe_jordanTotient_eq_pow_mul_moebius (R := ℚ) 0)
  rw [ArithmeticFunction.jordanTotient_zero_left, ArithmeticFunction.natCoe_apply,
    ArithmeticFunction.one_apply_ne (by omega), Nat.cast_zero,
    ArithmeticFunction.mul_apply] at hJ
  simp_rw [ArithmeticFunction.intCoe_apply] at hJ
  rw [Nat.sum_divisorsAntidiagonal
    (f := fun x y ↦ (ArithmeticFunction.pow 0 : ArithmeticFunction ℚ) x *
      (ArithmeticFunction.moebius y : ℚ))] at hJ
  rw [Nat.sum_divisorsAntidiagonal' (f := fun x _ ↦ (ArithmeticFunction.moebius x : ℚ))]
  refine Eq.trans ?_ hJ.symm
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
  simp [ArithmeticFunction.pow_apply, hd0]

private theorem sum_divisorsAntidiagonal_moebius_div_rat {n : ℕ} (hn : 1 ≤ n) :
    ∑ x ∈ n.divisorsAntidiagonal, (ArithmeticFunction.moebius x.1 : ℚ) / (x.2 : ℚ) =
      (∏ p ∈ n.primeFactors, (1 - (p : ℚ))) / (n : ℚ) := by
  have hterm :
      ∑ x ∈ n.divisorsAntidiagonal, (ArithmeticFunction.moebius x.1 : ℚ) / (x.2 : ℚ) =
        ∑ x ∈ n.divisorsAntidiagonal,
          ((x.1 : ℚ) * (ArithmeticFunction.moebius x.1 : ℚ)) / (n : ℚ) := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    obtain ⟨hprod, hn0⟩ := Nat.mem_divisorsAntidiagonal.mp hx
    have hx1 : (x.1 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (left_ne_zero_of_mul (hprod ▸ hn0))
    have hx2 : (x.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (right_ne_zero_of_mul (hprod ▸ hn0))
    have hn_eq : (x.1 : ℚ) * (x.2 : ℚ) = (n : ℚ) := by exact_mod_cast hprod
    rw [← hn_eq]
    field_simp [hx1, hx2]
  have hmoeb := ArithmeticFunction.sum_divisors_pow_mul_moebius_rat 1 hn
  simp only [pow_one] at hmoeb
  rw [hterm, ← Finset.sum_div,
    Nat.sum_divisorsAntidiagonal (f := fun x _ ↦ (x : ℚ) * (ArithmeticFunction.moebius x : ℚ)),
    hmoeb]

/-- Apostol's closed-form formula for the quadratic coprime residue sum when $n > 1$:
$\varphi_2(n) = \frac{1}{3} n^2 \varphi(n) + \frac{n}{6} \prod_{p \mid n} (1 - p)$. -/
theorem coprimePowSum_two_eq_rat {n : ℕ} (hn : 1 < n) :
    (ArithmeticFunction.coprimePowSum 2 n : ℚ) =
      (1 / 3 : ℚ) * (n : ℚ) ^ 2 * (n.totient : ℚ) +
        ((n : ℚ) / 6) * ∏ p ∈ n.primeFactors, (1 - (p : ℚ)) := by
  let f : ℕ → ℚ := fun d ↦ (ArithmeticFunction.coprimePowSum 2 d : ℚ) / (d : ℚ) ^ 2
  let g : ℕ → ℚ := fun m ↦ (m : ℚ) / 3 + 1 / 2 + 1 / (6 * (m : ℚ))
  have hfg : ∀ m > 0, ∑ d ∈ m.divisors, f d = g m := fun m hm ↦ by
    have hm_ne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    dsimp only [f, g]
    rw [ArithmeticFunction.sum_divisors_coprimePowSum_div_pow 2 hm, sum_Icc_sq_rat]
    field_simp [hm_ne]
  have hinv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mp hfg) n (by omega)
  have hf_eq :
      f n =
        (∑ x ∈ n.divisorsAntidiagonal, (ArithmeticFunction.moebius x.1 : ℚ) * (x.2 : ℚ)) / 3 +
          (∑ x ∈ n.divisorsAntidiagonal, (ArithmeticFunction.moebius x.1 : ℚ)) / 2 +
          (∑ x ∈ n.divisorsAntidiagonal,
            (ArithmeticFunction.moebius x.1 : ℚ) / (x.2 : ℚ)) / 6 := by
    rw [← hinv]
    simp only [g, mul_add, Finset.sum_add_distrib, Finset.sum_div]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
    · refine Finset.sum_congr rfl fun _ _ ↦ by ring
    · refine Finset.sum_congr rfl fun _ _ ↦ by ring
    · refine Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [sum_divisorsAntidiagonal_moebius_mul_rat n,
    sum_divisorsAntidiagonal_moebius_eq_zero_of_one_lt hn,
    sum_divisorsAntidiagonal_moebius_div_rat (by omega)] at hf_eq
  dsimp only [f] at hf_eq
  have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow2 : (n : ℚ) ^ 2 ≠ 0 := pow_ne_zero 2 hn_ne
  rw [div_eq_iff hpow2] at hf_eq
  rw [hf_eq]
  field_simp [hn_ne]
  ring

/-! ### Totient power-divisibility set $\mathcal{D}_s$ -/

/-- The Büyükaşık–Göral–Sertbaş totient power-divisibility set
$\mathcal{D}_s = \{k \ge s : \forall n \ge 1,\ \varphi_s(n) \mid \varphi_k(n)\}$. -/
def totientDivisibilitySet (s : ℕ) : Set ℕ :=
  {k : ℕ | s ≤ k ∧ ∀ n : ℕ, 1 ≤ n →
    ArithmeticFunction.coprimePowSum s n ∣ ArithmeticFunction.coprimePowSum k n}

/-- Definitional unfolding of `totientDivisibilitySet`. -/
theorem totientDivisibilitySet_def (s : ℕ) :
    totientDivisibilitySet s =
      {k : ℕ | s ≤ k ∧ ∀ n : ℕ, 1 ≤ n →
        ArithmeticFunction.coprimePowSum s n ∣ ArithmeticFunction.coprimePowSum k n} := by
  rfl

/-- Membership characterization for `totientDivisibilitySet`. -/
@[simp, grind =]
theorem mem_totientDivisibilitySet_iff {s k : ℕ} :
    k ∈ totientDivisibilitySet s ↔
      s ≤ k ∧ ∀ n : ℕ, 1 ≤ n →
        ArithmeticFunction.coprimePowSum s n ∣ ArithmeticFunction.coprimePowSum k n := by
  rfl

/-- Every nonnegative integer $s$ belongs to $\mathcal{D}_s$. -/
theorem self_mem_totientDivisibilitySet (s : ℕ) : s ∈ totientDivisibilitySet s :=
  ⟨le_rfl, fun _ _ ↦ dvd_rfl⟩

/-- At $n = 3$, the coprime $k$-th power sum evaluates to $\varphi_k(3) = 1 + 2^k$. -/
theorem coprimePowSum_three_right (k : ℕ) :
    ArithmeticFunction.coprimePowSum k 3 = 1 + 2 ^ k := by
  rw [ArithmeticFunction.coprimePowSum_apply_of_ne_zero k (by decide : 3 ≠ 0)]
  have hfilt : (Finset.Icc 1 3).filter (Nat.Coprime · 3) = ({1, 2} : Finset ℕ) := by decide
  rw [hfilt]
  simp

/-- At $k = 1$ and $n = 3$, $\varphi_1(3) = 3$. -/
theorem coprimePowSum_one_three : ArithmeticFunction.coprimePowSum 1 3 = 3 := by
  rw [coprimePowSum_three_right]
  rfl

/-- Benchmark evaluation $\mathcal{D}_0 = \{0\}$: for every $k \ge 1$, $\varphi_0(3) = 2$ does not
divide $\varphi_k(3) = 1 + 2^k$. -/
theorem totientDivisibilitySet_zero_eq : totientDivisibilitySet 0 = {0} := by
  ext k
  simp only [mem_totientDivisibilitySet_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, hk⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · rfl
    · exfalso
      have hdvd := hk 3 (by decide)
      rw [coprimePowSum_three_right, coprimePowSum_three_right, pow_zero] at hdvd
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk_pos
      rw [pow_succ'] at hdvd
      omega
  · rintro rfl
    exact self_mem_totientDivisibilitySet 0

/-- Every exponent $k \in \mathcal{D}_1$ is odd, witnessed by $\varphi_1(3) \mid \varphi_k(3)$. -/
theorem odd_of_mem_totientDivisibilitySet_one {k : ℕ} (hk : k ∈ totientDivisibilitySet 1) :
    Odd k := by
  have hpow_mod : ∀ m : ℕ, 2 ^ (m + m) % 3 = 1 := by
    intro m
    induction m with
    | zero => rfl
    | succ d ih =>
      have hexp : d + 1 + (d + 1) = (d + d) + 2 := by omega
      rw [hexp, pow_add, Nat.mul_mod, ih]
      decide
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | hodd
  · exfalso
    have hdvd : 3 ∣ 1 + 2 ^ (m + m) := by
      have h3 := hk.2 3 (by decide)
      rwa [coprimePowSum_one_three, coprimePowSum_three_right] at h3
    have hm3 := hpow_mod m
    omega
  · exact hodd

/-! ### Faulhaber's formula and Singh's Möbius–Bernoulli identities -/

/-- Faulhaber's power-sum formula in terms of the Bernoulli numbers $B_r = \mathrm{bernoulli}\ r$:
$\sum_{a = 1}^N a^k = \frac{1}{k + 1} \sum_{r = 0}^k (-1)^r \binom{k + 1}{r} B_r N^{k + 1 - r}$. -/
theorem sum_Icc_pow_eq_bernoulli (N k : ℕ) :
    (∑ a ∈ Finset.Icc 1 N, (a : ℚ) ^ k) =
      (1 / ((k : ℚ) + 1)) *
        ∑ r ∈ Finset.Icc 0 k,
          (-1 : ℚ) ^ r * ((k + 1).choose r : ℚ) * bernoulli r * (N : ℚ) ^ (k + 1 - r) := by
  have hIco : Finset.Icc 1 N = Finset.Ico 1 (N + 1) := by
    ext a
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [hIco, sum_Ico_pow, ← Nat.range_succ_eq_Icc_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [bernoulli'_eq_bernoulli]
  ring

/-- Singh's Möbius inclusion-exclusion formula for the coprime $k$-th power sum when $1 \le n$:
$\varphi_k(n) = \sum_{d \mid n} \mu(d) d^k \sum_{b = 1}^{n / d} b^k$. -/
theorem coprimePowSum_eq_sum_divisors_moebius {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (ArithmeticFunction.coprimePowSum k n : ℤ) =
      ∑ d ∈ n.divisors,
        ArithmeticFunction.moebius d * (d : ℤ) ^ k * ∑ b ∈ Finset.Icc 1 (n / d), (b : ℤ) ^ k := by
  let f : ℕ → ℚ := fun d ↦ (ArithmeticFunction.coprimePowSum k d : ℚ) / (d : ℚ) ^ k
  let g : ℕ → ℚ := fun m ↦ (∑ b ∈ Finset.Icc 1 m, (b : ℚ) ^ k) / (m : ℚ) ^ k
  have hfg : ∀ m > 0, ∑ d ∈ m.divisors, f d = g m := fun m hm ↦
    ArithmeticFunction.sum_divisors_coprimePowSum_div_pow k hm
  have hinv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mp hfg) n hn
  have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow_ne : (n : ℚ) ^ k ≠ 0 := pow_ne_zero k hn_ne
  have hrat :
      (ArithmeticFunction.coprimePowSum k n : ℚ) =
        ∑ d ∈ n.divisors,
          (ArithmeticFunction.moebius d : ℚ) * (d : ℚ) ^ k *
            ∑ b ∈ Finset.Icc 1 (n / d), (b : ℚ) ^ k := by
    have hmul : f n * (n : ℚ) ^ k = (ArithmeticFunction.coprimePowSum k n : ℚ) :=
      div_mul_cancel₀ _ hpow_ne
    rw [← hmul, ← hinv, Finset.sum_mul]
    have hanti :
        ∑ x ∈ n.divisorsAntidiagonal,
            (ArithmeticFunction.moebius x.1 : ℚ) * g x.2 * (n : ℚ) ^ k =
          ∑ x ∈ n.divisorsAntidiagonal,
            (ArithmeticFunction.moebius x.1 : ℚ) * (x.1 : ℚ) ^ k *
              ∑ b ∈ Finset.Icc 1 x.2, (b : ℚ) ^ k := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      obtain ⟨hprod, hn0⟩ := Nat.mem_divisorsAntidiagonal.mp hx
      have hx2 : (x.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (right_ne_zero_of_mul (hprod ▸ hn0))
      have hx2_pow : (x.2 : ℚ) ^ k ≠ 0 := pow_ne_zero k hx2
      have hn_eq : (n : ℚ) = (x.1 : ℚ) * (x.2 : ℚ) := by exact_mod_cast hprod.symm
      dsimp only [g]
      rw [hn_eq, mul_pow]
      field_simp [hx2_pow]
    rw [hanti, Nat.sum_divisorsAntidiagonal
      (f := fun d c ↦ (ArithmeticFunction.moebius d : ℚ) * (d : ℚ) ^ k *
        ∑ b ∈ Finset.Icc 1 c, (b : ℚ) ^ k)]
  exact_mod_cast hrat

/-- Singh's auxiliary Möbius divisor sum $\alpha_j(n) = \sum_{d \mid n} \mu(d) d^{j - 1}$ over
$\mathbb{Q}$. -/
def moebiusPrimeFactorSum (j n : ℕ) : ℚ :=
  ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℚ) * (d : ℚ) ^ ((j : ℤ) - 1)

/-- Definitional unfolding of `moebiusPrimeFactorSum`. -/
theorem moebiusPrimeFactorSum_def (j n : ℕ) :
    moebiusPrimeFactorSum j n =
      ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℚ) * (d : ℚ) ^ ((j : ℤ) - 1) := by
  rfl

/-- Euler prime-factor product representation $\alpha_j(n) = \prod_{p \mid n} (1 - p^{j - 1})$ for
every $1 \le n$ and $j \ge 0$. -/
theorem moebiusPrimeFactorSum_eq_prod_primeFactors {n : ℕ} (hn : 1 ≤ n) (j : ℕ) :
    moebiusPrimeFactorSum j n = ∏ p ∈ n.primeFactors, (1 - (p : ℚ) ^ ((j : ℤ) - 1)) := by
  let e : ℤ := (j : ℤ) - 1
  let f : ArithmeticFunction ℚ :=
    ⟨fun d ↦ if d = 0 then 0 else (d : ℚ) ^ e, ite_eq_left rfl⟩
  have hf : f.IsMultiplicative := by
    refine ⟨by simp [f], ?_⟩
    intro m k _
    rcases eq_or_ne m 0 with rfl | hm0
    · simp [f]
    rcases eq_or_ne k 0 with rfl | hk0
    · simp [f]
    have hmk : m * k ≠ 0 := mul_ne_zero hm0 hk0
    simp only [f, ArithmeticFunction.coe_mk, ite_eq_right hm0, ite_eq_right hk0,
      ite_eq_right hmk, Nat.cast_mul, mul_zpow]
  have hprod := ArithmeticFunction.IsMultiplicative.prodPrimeFactors_one_sub f hf (by omega : n ≠ 0)
  have hleft :
      ∏ p ∈ n.primeFactors, (1 - f p) = ∏ p ∈ n.primeFactors, (1 - (p : ℚ) ^ e) := by
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp0 : p ≠ 0 := (Nat.prime_of_mem_primeFactors hp).ne_zero
    simp [f, hp0]
  have hright :
      ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d) • f d = moebiusPrimeFactorSum j n := by
    rw [moebiusPrimeFactorSum_def]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
    simp [f, hd0, zsmul_eq_mul, e]
  exact hright.symm.trans (hprod.symm.trans hleft)

/-- At $j = 0$ and $1 \le n$, $\alpha_0(n) = \varphi(n) / n$. -/
theorem moebiusPrimeFactorSum_zero {n : ℕ} (hn : 1 ≤ n) :
    moebiusPrimeFactorSum 0 n = (n.totient : ℚ) / (n : ℚ) := by
  have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [moebiusPrimeFactorSum_eq_prod_primeFactors hn 0, Nat.totient_eq_mul_prod_factors n,
    mul_div_cancel_left₀ _ hn_ne]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  simp

/-- At $j = 1$ and $1 < n$, $\alpha_1(n) = 0$. -/
theorem moebiusPrimeFactorSum_one_of_one_lt {n : ℕ} (hn : 1 < n) :
    moebiusPrimeFactorSum 1 n = 0 := by
  rw [moebiusPrimeFactorSum_eq_prod_primeFactors (by omega) 1]
  have hmem : n.minFac ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd n, by omega⟩
  exact Finset.prod_eq_zero hmem (by simp)

/-- Singh's Bernoulli–Möbius expansion of $\varphi_k(n)$ for $1 \le n$:
$\varphi_k(n) = \frac{1}{k + 1} \sum_{j = 0}^k (-1)^j \binom{k + 1}{j} B_j \alpha_j(n)
n^{k + 1 - j}$. -/
theorem coprimePowSum_eq_sum_bernoulli_moebiusPrimeFactorSum {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (ArithmeticFunction.coprimePowSum k n : ℚ) =
      (1 / ((k : ℚ) + 1)) *
        ∑ j ∈ Finset.Icc 0 k,
          (-1 : ℚ) ^ j * ((k + 1).choose j : ℚ) * bernoulli j *
            moebiusPrimeFactorSum j n * (n : ℚ) ^ (k + 1 - j) := by
  have hcast := congrArg (Int.cast (R := ℚ)) (coprimePowSum_eq_sum_divisors_moebius hn k)
  push_cast at hcast
  rw [hcast]
  have hstep :
      ∑ d ∈ n.divisors,
          (ArithmeticFunction.moebius d : ℚ) * (d : ℚ) ^ k *
            (∑ b ∈ Finset.Icc 1 (n / d), (b : ℚ) ^ k) =
        ∑ d ∈ n.divisors,
          (1 / ((k : ℚ) + 1)) *
            ∑ j ∈ Finset.Icc 0 k,
              (-1 : ℚ) ^ j * ((k + 1).choose j : ℚ) * bernoulli j *
                ((ArithmeticFunction.moebius d : ℚ) * (d : ℚ) ^ ((j : ℤ) - 1)) *
                (n : ℚ) ^ (k + 1 - j) := by
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd_dvd : d ∣ n := Nat.dvd_of_mem_divisors hd
    have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors hd).ne'
    rw [sum_Icc_pow_eq_bernoulli (n / d) k, ← mul_assoc,
      mul_comm ((ArithmeticFunction.moebius d : ℚ) * (d : ℚ) ^ k) (1 / ((k : ℚ) + 1)), mul_assoc,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ k := (Finset.mem_Icc.mp hj).2
    rw [Nat.cast_div hd_dvd hd_ne, div_pow]
    have hexp : (d : ℚ) ^ k / (d : ℚ) ^ (k + 1 - j) = (d : ℚ) ^ ((j : ℤ) - 1) := by
      rw [← zpow_natCast (d : ℚ) k, ← zpow_natCast (d : ℚ) (k + 1 - j), ← zpow_sub₀ hd_ne]
      congr 1
      omega
    calc
      (ArithmeticFunction.moebius d : ℚ) * (d : ℚ) ^ k *
          ((-1 : ℚ) ^ j * ((k + 1).choose j : ℚ) * bernoulli j *
            ((n : ℚ) ^ (k + 1 - j) / (d : ℚ) ^ (k + 1 - j)))
        = (-1 : ℚ) ^ j * ((k + 1).choose j : ℚ) * bernoulli j *
            ((ArithmeticFunction.moebius d : ℚ) * ((d : ℚ) ^ k / (d : ℚ) ^ (k + 1 - j))) *
            (n : ℚ) ^ (k + 1 - j) := by ring
      _ = (-1 : ℚ) ^ j * ((k + 1).choose j : ℚ) * bernoulli j *
            ((ArithmeticFunction.moebius d : ℚ) * (d : ℚ) ^ ((j : ℤ) - 1)) *
            (n : ℚ) ^ (k + 1 - j) := by rw [hexp]
  rw [hstep, ← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [moebiusPrimeFactorSum_def, Finset.mul_sum, Finset.sum_mul]

/-- Even-index Bernoulli expansion of $\varphi_k(n)$ for odd $k > 1$ and $n > 1$:
$\varphi_k(n) = \frac{n^k \varphi(n)}{k + 1} + \frac{1}{k + 1} \sum_{j = 1}^{(k - 1)/2}
\binom{k + 1}{2j} B_{2j} n^{k + 1 - 2j} \prod_{p \mid n} (1 - p^{2j - 1})$. -/
theorem coprimePowSum_odd_eq_sum_even_bernoulli {k n : ℕ} (hk : 1 < k) (hk_odd : Odd k)
    (hn : 1 < n) :
    (ArithmeticFunction.coprimePowSum k n : ℚ) =
      (n : ℚ) ^ k * (n.totient : ℚ) / ((k : ℚ) + 1) +
        (1 / ((k : ℚ) + 1)) *
          ∑ j ∈ Finset.Icc 1 ((k - 1) / 2),
            ((k + 1).choose (2 * j) : ℚ) * bernoulli (2 * j) *
              (n : ℚ) ^ (k + 1 - 2 * j) * ∏ p ∈ n.primeFactors, (1 - (p : ℚ) ^ (2 * j - 1)) := by
  let term : ℕ → ℚ := fun m ↦
    (-1 : ℚ) ^ m * ((k + 1).choose m : ℚ) * bernoulli m *
      moebiusPrimeFactorSum m n * (n : ℚ) ^ (k + 1 - m)
  rw [coprimePowSum_eq_sum_bernoulli_moebiusPrimeFactorSum (by omega) k]
  change (1 / ((k : ℚ) + 1)) * ∑ m ∈ Finset.Icc 0 k, term m = _
  have hsplit0 : Finset.Icc 0 k = insert 0 (Finset.Icc 1 k) := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hsplit0, Finset.sum_insert (by simp), mul_add]
  have h0 :
      (1 / ((k : ℚ) + 1)) * term 0 = (n : ℚ) ^ k * (n.totient : ℚ) / ((k : ℚ) + 1) := by
    have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [term]
    rw [moebiusPrimeFactorSum_zero (by omega)]
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, bernoulli_zero,
      Nat.sub_zero, pow_succ]
    field_simp [hn_ne]
  rw [h0]
  congr 1
  congr 1
  have hfilter :
      ∑ m ∈ Finset.Icc 1 k, term m = ∑ m ∈ (Finset.Icc 1 k).filter Even, term m := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 k) Even]
    suffices hodd_zero : ∑ m ∈ (Finset.Icc 1 k).filter (fun m ↦ ¬ Even m), term m = 0 by
      rw [hodd_zero, add_zero]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.not_even_iff_odd] at hm
    rcases eq_or_lt_of_le hm.1.1 with rfl | hm_gt1
    · dsimp only [term]
      rw [moebiusPrimeFactorSum_one_of_one_lt hn]
      ring
    · dsimp only [term]
      rw [bernoulli_eq_zero_of_odd hm.2 hm_gt1]
      ring
  rw [hfilter]
  refine (Finset.sum_nbij' (fun j ↦ 2 * j) (fun m ↦ m / 2) ?_ ?_ ?_ ?_ ?_).symm
  · intro j hj
    simp only [Finset.mem_Icc, Finset.mem_filter] at hj ⊢
    obtain ⟨u, rfl⟩ := hk_odd
    exact ⟨⟨by omega, by omega⟩, ⟨j, by ring⟩⟩
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm
    obtain ⟨⟨hm1, hmk⟩, ⟨j, rfl⟩⟩ := hm
    obtain ⟨u, rfl⟩ := hk_odd
    simp only [Finset.mem_Icc]
    omega
  · intro j _
    omega
  · intro m hm
    obtain ⟨_, ⟨j, rfl⟩⟩ := Finset.mem_filter.mp hm
    omega
  · intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    dsimp only [term]
    rw [(even_two_mul j).neg_one_pow, one_mul,
      moebiusPrimeFactorSum_eq_prod_primeFactors (by omega) (2 * j)]
    have hexp : ((2 * j : ℕ) : ℤ) - 1 = ((2 * j - 1 : ℕ) : ℤ) := by omega
    have hprod :
        ∏ p ∈ n.primeFactors, (1 - (p : ℚ) ^ (((2 * j : ℕ) : ℤ) - 1)) =
          ∏ p ∈ n.primeFactors, (1 - (p : ℚ) ^ (2 * j - 1)) := by
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      rw [hexp, zpow_natCast]
    rw [hprod]
    ring

/-! ### Squarefree Euler-product quotient and Dirichlet primes-in-AP integrality -/

private theorem one_sub_pow_eq_neg_mul_geom_sum (x : ℤ) {m : ℕ} (hm : 1 ≤ m) :
    1 - x ^ m = (-1 : ℤ) * (x - 1) * ∑ i ∈ Finset.range m, x ^ i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  induction k with
  | zero => simp
  | succ d ih =>
    have hd1 : 1 ≤ d + 1 := by omega
    rw [Finset.sum_range_succ, mul_add, ← ih hd1, pow_succ]
    ring

private theorem mul_prod_primeFactors_one_sub_pow {n m : ℕ} (hm : 1 ≤ m) :
    (n : ℤ) * ∏ p ∈ n.primeFactors, (1 - (p : ℤ) ^ m) =
      (-1 : ℤ) ^ n.primeFactors.card * (n.totient : ℤ) *
        ∏ p ∈ n.primeFactors, ((p : ℤ) * ∑ i ∈ Finset.range m, (p : ℤ) ^ i) := by
  have hfac :
      ∏ p ∈ n.primeFactors, (1 - (p : ℤ) ^ m) =
        ((-1 : ℤ) ^ n.primeFactors.card * ∏ p ∈ n.primeFactors, ((p : ℤ) - 1)) *
          ∏ p ∈ n.primeFactors, ∑ i ∈ Finset.range m, (p : ℤ) ^ i := by
    have hcongr :
        ∏ p ∈ n.primeFactors, (1 - (p : ℤ) ^ m) =
          ∏ p ∈ n.primeFactors, ((-1 : ℤ) * ((p : ℤ) - 1) * ∑ i ∈ Finset.range m, (p : ℤ) ^ i) :=
      Finset.prod_congr rfl fun p _ ↦ one_sub_pow_eq_neg_mul_geom_sum (p : ℤ) hm
    rw [hcongr, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const]
  have hpred_cast :
      ∏ p ∈ n.primeFactors, ((p : ℤ) - 1) = ((∏ p ∈ n.primeFactors, (p - 1) : ℕ) : ℤ) := by
    rw [Nat.cast_prod]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).one_lt.le
    rw [Nat.cast_sub hp1, Nat.cast_one]
  have heuler :
      (n : ℤ) * ∏ p ∈ n.primeFactors, ((p : ℤ) - 1) =
        (n.totient : ℤ) * ∏ p ∈ n.primeFactors, (p : ℤ) := by
    rw [hpred_cast, ← Nat.cast_mul, ← Nat.totient_mul_prod_primeFactors n, Nat.cast_mul,
      Nat.cast_prod]
  rw [hfac, Finset.prod_mul_distrib]
  calc
    (n : ℤ) * (((-1 : ℤ) ^ n.primeFactors.card * ∏ p ∈ n.primeFactors, ((p : ℤ) - 1)) *
        ∏ p ∈ n.primeFactors, ∑ i ∈ Finset.range m, (p : ℤ) ^ i)
      = (-1 : ℤ) ^ n.primeFactors.card * ((n : ℤ) * ∏ p ∈ n.primeFactors, ((p : ℤ) - 1)) *
          ∏ p ∈ n.primeFactors, ∑ i ∈ Finset.range m, (p : ℤ) ^ i := by ring
    _ = (-1 : ℤ) ^ n.primeFactors.card * (n.totient : ℤ) *
          ((∏ p ∈ n.primeFactors, (p : ℤ)) *
            ∏ p ∈ n.primeFactors, ∑ i ∈ Finset.range m, (p : ℤ) ^ i) := by
        rw [heuler]
        ring

/-- For every squarefree integer $n$ and every $m \ge 1$, Euler's totient product yields
$\prod_{p \mid n} (1 - p^m) = (-1)^{\omega(n)} \varphi(n)
\prod_{p \mid n} (1 + p + \cdots + p^{m - 1})$. -/
theorem prod_primeFactors_one_sub_pow_of_squarefree {n m : ℕ} (hn : Squarefree n) (hm : 1 ≤ m) :
    ∏ p ∈ n.primeFactors, (1 - (p : ℤ) ^ m) =
      (-1 : ℤ) ^ n.primeFactors.card * (n.totient : ℤ) *
        ∏ p ∈ n.primeFactors, ∑ i ∈ Finset.range m, (p : ℤ) ^ i := by
  have hn_ne : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hn.ne_zero
  apply mul_left_cancel₀ hn_ne
  rw [mul_prod_primeFactors_one_sub_pow hm, Finset.prod_mul_distrib]
  have hprod_p : ∏ p ∈ n.primeFactors, (p : ℤ) = (n : ℤ) := by
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hn]
  rw [hprod_p]
  ring

/-- Quotient formula for $\varphi_k(n) / \varphi_1(n)$ when $k > 1$ is odd and $n > 1$ is
squarefree. -/
theorem coprimePowSum_div_coprimePowSum_one_of_squarefree {k n : ℕ} (hk : 1 < k) (hk_odd : Odd k)
    (hn : 1 < n) (hsq : Squarefree n) :
    (ArithmeticFunction.coprimePowSum k n : ℚ) / (ArithmeticFunction.coprimePowSum 1 n : ℚ) =
      (2 * (n : ℚ) ^ (k - 1)) / ((k : ℚ) + 1) +
        (2 * (-1 : ℚ) ^ n.primeFactors.card / ((k : ℚ) + 1)) *
          ∑ j ∈ Finset.Icc 1 ((k - 1) / 2),
            ((k + 1).choose (2 * j) : ℚ) * bernoulli (2 * j) * (n : ℚ) ^ (k - 2 * j) *
              ∏ p ∈ n.primeFactors, ∑ i ∈ Finset.range (2 * j - 1), (p : ℚ) ^ i := by
  have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have htot_ne : (n.totient : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (by omega)).ne'
  have hphi1 : (ArithmeticFunction.coprimePowSum 1 n : ℚ) ≠ 0 := by
    rw [coprimePowSum_one_eq_rat hn]
    positivity
  rw [div_eq_iff hphi1, coprimePowSum_odd_eq_sum_even_bernoulli hk hk_odd hn,
    coprimePowSum_one_eq_rat hn]
  have hk_sub : (n : ℚ) ^ k = (n : ℚ) ^ (k - 1) * (n : ℚ) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega]
    rw [pow_succ]
  have hsum_eq :
      ∑ j ∈ Finset.Icc 1 ((k - 1) / 2),
          ((k + 1).choose (2 * j) : ℚ) * bernoulli (2 * j) *
            (n : ℚ) ^ (k + 1 - 2 * j) * ∏ p ∈ n.primeFactors, (1 - (p : ℚ) ^ (2 * j - 1)) =
        ((n : ℚ) * (n.totient : ℚ)) * ((-1 : ℚ) ^ n.primeFactors.card *
          ∑ j ∈ Finset.Icc 1 ((k - 1) / 2),
            ((k + 1).choose (2 * j) : ℚ) * bernoulli (2 * j) * (n : ℚ) ^ (k - 2 * j) *
              ∏ p ∈ n.primeFactors, ∑ i ∈ Finset.range (2 * j - 1), (p : ℚ) ^ i) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    obtain ⟨hj1, hj_hi⟩ := Finset.mem_Icc.mp hj
    have hj_prod := congrArg (Int.cast (R := ℚ))
      (prod_primeFactors_one_sub_pow_of_squarefree hsq (by omega : 1 ≤ 2 * j - 1))
    push_cast at hj_prod
    have hpow_j : (n : ℚ) ^ (k + 1 - 2 * j) = (n : ℚ) ^ (k - 2 * j) * (n : ℚ) := by
      obtain ⟨u, rfl⟩ := hk_odd
      have hexp : 2 * u + 1 + 1 - 2 * j = (2 * u + 1 - 2 * j) + 1 := by omega
      rw [hexp, pow_succ]
    rw [hj_prod, hpow_j]
    ring
  rw [hk_sub, hsum_eq]
  ring

private theorem exists_squarefree_primeFactors_mod_eq_one {L u : ℕ} (hL : 2 ≤ L) (hu : 1 ≤ u) :
    ∃ n : ℕ, 1 < n ∧ Squarefree n ∧ n.primeFactors.card = u ∧ n % L = 1 ∧
      ∀ p ∈ n.primeFactors, p % L = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hu
  induction m with
  | zero =>
    obtain ⟨p, _, hp, hp_mod⟩ :=
      Nat.forall_exists_prime_gt_and_modEq 1 (q := L) (a := 1) (by omega) (Nat.coprime_one_left L)
    have hpL : p % L = 1 := by
      change p % L = 1 % L at hp_mod
      rwa [Nat.mod_eq_of_lt hL] at hp_mod
    refine ⟨p, hp.one_lt, hp.squarefree, ?_, hpL, ?_⟩
    · simp [hp.primeFactors]
    · intro q hq
      rw [hp.primeFactors, Finset.mem_singleton] at hq
      rwa [hq]
  | succ d ih =>
    obtain ⟨n, hn1, hsq, hcard, hnL, hpL_all⟩ := ih (by omega)
    obtain ⟨p, hpn, hp, hp_mod⟩ :=
      Nat.forall_exists_prime_gt_and_modEq n (q := L) (a := 1) (by omega) (Nat.coprime_one_left L)
    have hpL : p % L = 1 := by
      change p % L = 1 % L at hp_mod
      rwa [Nat.mod_eq_of_lt hL] at hp_mod
    have hnot_dvd : ¬ p ∣ n := fun hpn_dvd ↦ by
      have hle : p ≤ n := Nat.le_of_dvd (by omega) hpn_dvd
      omega
    have hcop : n.Coprime p := (hp.coprime_iff_not_dvd.mpr hnot_dvd).symm
    have hpf_eq : (n * p).primeFactors = insert p n.primeFactors := by
      rw [hcop.primeFactors_mul, hp.primeFactors, Finset.union_comm, Finset.singleton_union]
    have hp_notMem : p ∉ n.primeFactors := fun hp_mem ↦
      hnot_dvd (Nat.dvd_of_mem_primeFactors hp_mem)
    refine ⟨n * p, ?_, (Nat.squarefree_mul hcop).mpr ⟨hsq, hp.squarefree⟩, ?_, ?_, ?_⟩
    · nlinarith [hp.one_lt]
    · rw [hpf_eq, Finset.card_insert_of_notMem hp_notMem, hcard]
    · rw [Nat.mul_mod, hnL, hpL, one_mul, Nat.mod_eq_of_lt hL]
    · intro q hq
      rw [hpf_eq, Finset.mem_insert] at hq
      rcases hq with rfl | hq_n
      · exact hpL
      · exact hpL_all q hq_n

/-- By Dirichlet's theorem on primes in arithmetic progressions, for every modulus $L \ge 2$ and
every $u \ge 1$ there exists a squarefree integer $n > 1$ with $\omega(n) = u$ and
$n \equiv 1 \pmod L$. -/
theorem exists_squarefree_card_primeFactors_eq_and_mod_eq_one {L u : ℕ} (hL : 2 ≤ L)
    (hu : 1 ≤ u) :
    ∃ n : ℕ, 1 < n ∧ Squarefree n ∧ n.primeFactors.card = u ∧ n % L = 1 := by
  obtain ⟨n, hn1, hsq, hcard, hnL, _⟩ := exists_squarefree_primeFactors_mod_eq_one hL hu
  exact ⟨n, hn1, hsq, hcard, hnL⟩

private theorem rat_mul_int_mem_int_range_of_den_dvd (q : ℚ) {M : ℤ} (hdvd : (q.den : ℤ) ∣ M) :
    q * (M : ℚ) ∈ Set.range (Int.cast : ℤ → ℚ) := by
  obtain ⟨z, rfl⟩ := hdvd
  refine ⟨q.num * z, ?_⟩
  have hnum := q.mul_den_eq_num
  push_cast
  calc
    (q.num : ℚ) * (z : ℚ) = (q * (q.den : ℚ)) * (z : ℚ) := by rw [hnum]
    _ = q * ((q.den : ℚ) * (z : ℚ)) := by ring

private theorem int_range_add_mem {q₁ q₂ : ℚ} (hq₁ : q₁ ∈ Set.range (Int.cast : ℤ → ℚ))
    (hq₂ : q₂ ∈ Set.range (Int.cast : ℤ → ℚ)) :
    q₁ + q₂ ∈ Set.range (Int.cast : ℤ → ℚ) := by
  rcases hq₁ with ⟨z₁, rfl⟩
  rcases hq₂ with ⟨z₂, rfl⟩
  exact ⟨z₁ + z₂, by push_cast; rfl⟩

private theorem int_range_sub_mem {q₁ q₂ : ℚ} (hq₁ : q₁ ∈ Set.range (Int.cast : ℤ → ℚ))
    (hq₂ : q₂ ∈ Set.range (Int.cast : ℤ → ℚ)) :
    q₁ - q₂ ∈ Set.range (Int.cast : ℤ → ℚ) := by
  rcases hq₁ with ⟨z₁, rfl⟩
  rcases hq₂ with ⟨z₂, rfl⟩
  exact ⟨z₁ - z₂, by push_cast; rfl⟩

private theorem int_range_sum_mem {ι : Type*} (I : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ I, f i ∈ Set.range (Int.cast : ℤ → ℚ)) :
    (∑ i ∈ I, f i) ∈ Set.range (Int.cast : ℤ → ℚ) := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert i J hi ih =>
    rw [Finset.sum_insert hi]
    exact int_range_add_mem (hf i (Finset.mem_insert_self i J))
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private theorem two_le_den_two_div_add_one {k : ℕ} (hk : 1 < k) :
    2 ≤ (2 / ((k : ℚ) + 1)).den := by
  let q : ℚ := 2 / ((k : ℚ) + 1)
  change 2 ≤ q.den
  by_contra hlt
  have hden1 : q.den = 1 := by
    have hpos := q.pos
    omega
  have hnum : (q.num : ℚ) = 2 / ((k : ℚ) + 1) := by
    have h := q.mul_den_eq_num
    rwa [hden1, Nat.cast_one, mul_one, eq_comm] at h
  have hmul : (q.num : ℚ) * ((k : ℚ) + 1) = 2 :=
    (eq_div_iff (by positivity : ((k : ℚ) + 1) ≠ 0)).mp hnum
  have hint : q.num * ((k : ℤ) + 1) = 2 := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    exact hmul
  have hk2 : 2 ≤ k := by omega
  rcases le_or_gt q.num 0 with hle | hgt
  · nlinarith
  · nlinarith

/-- If $k \in \mathcal{D}_1$ with $k > 1$, then for every integer $v \ge 1$ the weighted Bernoulli
odd-power sum $C_k(v)$ is an integer. -/
theorem bernoulliOddSum_mem_int_range_of_mem_totientDivisibilitySet_one {k : ℕ}
    (hk_mem : k ∈ totientDivisibilitySet 1) (hk : 1 < k) {v : ℕ} (hv : 1 ≤ v) :
    bernoulliOddSum k v ∈ Set.range (Int.cast : ℤ → ℚ) := by
  have hk_odd : Odd k := odd_of_mem_totientDivisibilitySet_one hk_mem
  let c : ℕ → ℚ := fun j ↦
    (2 / ((k : ℚ) + 1)) * ((k + 1).choose (2 * j) : ℚ) * bernoulli (2 * j)
  let J : Finset ℕ := Finset.Icc 0 ((k - 1) / 2)
  let L : ℕ := J.lcm fun j ↦ (c j).den
  have hL_ne : L ≠ 0 := by
    intro h0
    rw [Finset.lcm_eq_zero_iff] at h0
    obtain ⟨j, _, hj0⟩ := h0
    exact (c j).pos.ne' hj0
  have hc0 : c 0 = 2 / ((k : ℚ) + 1) := by
    simp [c]
  have hc0_den : 2 ≤ (c 0).den := hc0 ▸ two_le_den_two_div_add_one hk
  have hL2 : 2 ≤ L :=
    le_trans hc0_den (Nat.le_of_dvd (Nat.pos_of_ne_zero hL_ne)
      (Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩)))
  obtain ⟨n, hn1, hsq, hcard, hnL, hpL⟩ := exists_squarefree_primeFactors_mod_eq_one hL2 hv
  have hn_zmod : (n : ZMod L) = 1 := by
    have hdiv := Nat.div_add_mod n L
    conv_lhs => rw [← hdiv, hnL]
    push_cast
    simp
  have hquot_int :
      (ArithmeticFunction.coprimePowSum k n : ℚ) / (ArithmeticFunction.coprimePowSum 1 n : ℚ) ∈
        Set.range (Int.cast : ℤ → ℚ) := by
    obtain ⟨q, hq⟩ := hk_mem.2 n (by omega)
    have hphi1_pos : 0 < ArithmeticFunction.coprimePowSum 1 n := by
      have h2 := two_mul_coprimePowSum_one_eq hn1
      have htot := Nat.totient_pos.mpr (by omega : 0 < n)
      nlinarith
    have hphi1_ne : (ArithmeticFunction.coprimePowSum 1 n : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr hphi1_pos.ne'
    refine ⟨(q : ℤ), ?_⟩
    rw [hq, Nat.cast_mul, mul_div_cancel_left₀ _ hphi1_ne, Int.cast_natCast]
  let A : ℕ → ℤ := fun j ↦
    (-1 : ℤ) ^ v * (n : ℤ) ^ (k - 2 * j) *
      ∏ p ∈ n.primeFactors, ∑ i ∈ Finset.range (2 * j - 1), (p : ℤ) ^ i
  have hdiff_eq :
      (ArithmeticFunction.coprimePowSum k n : ℚ) / (ArithmeticFunction.coprimePowSum 1 n : ℚ) -
          bernoulliOddSum k v =
        c 0 * (((n : ℤ) ^ (k - 1) - 1 : ℤ) : ℚ) +
          ∑ j ∈ Finset.Icc 1 ((k - 1) / 2),
            c j * ((A j - (1 - 2 * (j : ℤ)) ^ v : ℤ) : ℚ) := by
    rw [coprimePowSum_div_coprimePowSum_one_of_squarefree hk hk_odd hn1 hsq, hcard,
      bernoulliOddSum_def]
    have hJ_split :
        Finset.Icc 0 ((k - 1) / 2) = insert 0 (Finset.Icc 1 ((k - 1) / 2)) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hJ_split, Finset.sum_insert (by simp), mul_add]
    have h0_term :
        (2 / ((k : ℚ) + 1)) *
            (((k + 1).choose (2 * 0) : ℚ) * bernoulli (2 * 0) *
              (1 - 2 * ((0 : ℕ) : ℚ)) ^ v) =
          c 0 := by
      simp [c]
    rw [h0_term, hc0]
    have h0_diff :
        (2 * (n : ℚ) ^ (k - 1)) / ((k : ℚ) + 1) - 2 / ((k : ℚ) + 1) =
          2 / ((k : ℚ) + 1) * (((n : ℤ) ^ (k - 1) - 1 : ℤ) : ℚ) := by
      push_cast
      ring
    have h1_sum :
        (2 * (-1 : ℚ) ^ v / ((k : ℚ) + 1)) *
            ∑ j ∈ Finset.Icc 1 ((k - 1) / 2),
              ((k + 1).choose (2 * j) : ℚ) * bernoulli (2 * j) * (n : ℚ) ^ (k - 2 * j) *
                (∏ p ∈ n.primeFactors, ∑ i ∈ Finset.range (2 * j - 1), (p : ℚ) ^ i) -
          (2 / ((k : ℚ) + 1)) *
            ∑ j ∈ Finset.Icc 1 ((k - 1) / 2),
              ((k + 1).choose (2 * j) : ℚ) * bernoulli (2 * j) *
                (1 - 2 * (j : ℚ)) ^ v =
          ∑ j ∈ Finset.Icc 1 ((k - 1) / 2),
            c j * ((A j - (1 - 2 * (j : ℤ)) ^ v : ℤ) : ℚ) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [c, A]
      push_cast
      ring
    linarith [h0_diff, h1_sum]
  have h0_dvd : ((c 0).den : ℤ) ∣ (n : ℤ) ^ (k - 1) - 1 := by
    have hdenL : ((c 0).den : ℤ) ∣ (L : ℤ) :=
      Int.natCast_dvd_natCast.mpr
        (Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩))
    refine dvd_trans hdenL ?_
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hn_zmod, one_pow, sub_self]
  have hj_dvd : ∀ j ∈ Finset.Icc 1 ((k - 1) / 2),
      ((c j).den : ℤ) ∣ A j - (1 - 2 * (j : ℤ)) ^ v := by
    intro j hj
    obtain ⟨hj1, hj_hi⟩ := Finset.mem_Icc.mp hj
    have hdenL : ((c j).den : ℤ) ∣ (L : ℤ) :=
      Int.natCast_dvd_natCast.mpr (Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨by omega, hj_hi⟩))
    refine dvd_trans hdenL ?_
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    dsimp only [A]
    rw [← hcard]
    push_cast
    have hprod_zmod :
        ∏ p ∈ n.primeFactors, (∑ i ∈ Finset.range (2 * j - 1), (p : ZMod L) ^ i) =
          ((2 * j - 1 : ℕ) : ZMod L) ^ n.primeFactors.card := by
      have hcongr :
          ∏ p ∈ n.primeFactors, (∑ i ∈ Finset.range (2 * j - 1), (p : ZMod L) ^ i) =
            ∏ _p ∈ n.primeFactors, ((2 * j - 1 : ℕ) : ZMod L) := by
        refine Finset.prod_congr rfl fun p hp ↦ ?_
        have hp_zmod : (p : ZMod L) = 1 := by
          have hdiv := Nat.div_add_mod p L
          conv_lhs => rw [← hdiv, hpL p hp]
          push_cast
          simp
        simp [hp_zmod]
      rw [hcongr, Finset.prod_const]
    rw [hn_zmod, one_pow, mul_one, hprod_zmod, ← mul_pow]
    have hbase : (-1 : ZMod L) * ((2 * j - 1 : ℕ) : ZMod L) = 1 - 2 * (j : ZMod L) := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * j)]
      push_cast
      ring
    rw [hbase, sub_self]
  have hdiff_int :
      (ArithmeticFunction.coprimePowSum k n : ℚ) / (ArithmeticFunction.coprimePowSum 1 n : ℚ) -
        bernoulliOddSum k v ∈ Set.range (Int.cast : ℤ → ℚ) := by
    rw [hdiff_eq]
    refine int_range_add_mem (rat_mul_int_mem_int_range_of_den_dvd (c 0) h0_dvd)
      (int_range_sum_mem (Finset.Icc 1 ((k - 1) / 2)) _ fun j hj ↦
        rat_mul_int_mem_int_range_of_den_dvd (c j) (hj_dvd j hj))
  have heq :
      bernoulliOddSum k v =
        (ArithmeticFunction.coprimePowSum k n : ℚ) / (ArithmeticFunction.coprimePowSum 1 n : ℚ) -
          ((ArithmeticFunction.coprimePowSum k n : ℚ) /
            (ArithmeticFunction.coprimePowSum 1 n : ℚ) - bernoulliOddSum k v) := by
    ring
  rw [heq]
  exact int_range_sub_mem hquot_int hdiff_int

/-! ### Complete determination $\mathcal{D}_1 = \{1, 3, 15\}$ -/

/-- Every integer in the totient power-divisibility set $\mathcal{D}_1$ belongs to
$\{1, 3, 15\}$. -/
theorem totientDivisibilitySet_one_subset :
    totientDivisibilitySet 1 ⊆ ({1, 3, 15} : Set ℕ) := by
  intro k hk_mem
  rcases eq_or_lt_of_le hk_mem.1 with rfl | hk_gt
  · simp
  · have hk_odd : Odd k := odd_of_mem_totientDivisibilitySet_one hk_mem
    have hC : ∀ v : ℕ, 1 ≤ v → bernoulliOddSum k v ∈ Set.range (Int.cast : ℤ → ℚ) :=
      fun v hv ↦ bernoulliOddSum_mem_int_range_of_mem_totientDivisibilitySet_one hk_mem hk_gt hv
    have hB : ∀ h : ℕ, Even h → 2 ≤ h → h ≤ k - 1 →
        2 * ((k.factorial : ℚ) / (h.factorial : ℚ)) * bernoulli h ∈
          Set.range (Int.cast : ℤ → ℚ) :=
      fun _ hh_even hh_lo hh_hi ↦
        two_mul_factorial_div_bernoulli_mem_int_range hk_gt hk_odd hC hh_even hh_lo hh_hi
    rcases eq_three_or_eq_fifteen_of_factorial_bernoulli_int hk_gt hk_odd hB with rfl | rfl <;>
      simp

private def primeFactorGeomProd (n m : ℕ) : ℤ :=
  ∏ p ∈ n.primeFactors, ((p : ℤ) * ∑ i ∈ Finset.range m, (p : ℤ) ^ i)

private theorem coprimePowSum_eq_mul_coprimePowSum_one {k n : ℕ} (hk : 1 < k) (hk_odd : Odd k)
    (hn : 1 < n) :
    (ArithmeticFunction.coprimePowSum k n : ℚ) =
      (ArithmeticFunction.coprimePowSum 1 n : ℚ) *
        ((2 * (n : ℚ) ^ (k - 1)) / ((k : ℚ) + 1) +
          (2 * (-1 : ℚ) ^ n.primeFactors.card / ((k : ℚ) + 1)) *
            ∑ j ∈ Finset.Icc 1 ((k - 1) / 2),
              ((k + 1).choose (2 * j) : ℚ) * bernoulli (2 * j) *
                (n : ℚ) ^ (k - 1 - 2 * j) * (primeFactorGeomProd n (2 * j - 1) : ℚ)) := by
  rw [coprimePowSum_odd_eq_sum_even_bernoulli hk hk_odd hn, coprimePowSum_one_eq_rat hn]
  have hk_pow : (n : ℚ) ^ k = (n : ℚ) * (n : ℚ) ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega]
    rw [pow_succ']
  have hsum_eq :
      ∑ j ∈ Finset.Icc 1 ((k - 1) / 2),
          ((k + 1).choose (2 * j) : ℚ) * bernoulli (2 * j) *
            (n : ℚ) ^ (k + 1 - 2 * j) * ∏ p ∈ n.primeFactors, (1 - (p : ℚ) ^ (2 * j - 1)) =
        ((n : ℚ) * (n.totient : ℚ)) * ((-1 : ℚ) ^ n.primeFactors.card *
          ∑ j ∈ Finset.Icc 1 ((k - 1) / 2),
            ((k + 1).choose (2 * j) : ℚ) * bernoulli (2 * j) *
              (n : ℚ) ^ (k - 1 - 2 * j) * (primeFactorGeomProd n (2 * j - 1) : ℚ)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    obtain ⟨hj1, hj_hi⟩ := Finset.mem_Icc.mp hj
    have hj_prod := congrArg (Int.cast (R := ℚ))
      (mul_prod_primeFactors_one_sub_pow (n := n) (by omega : 1 ≤ 2 * j - 1))
    push_cast at hj_prod
    have hpow_j : (n : ℚ) ^ (k + 1 - 2 * j) = (n : ℚ) ^ (k - 1 - 2 * j) * (n : ℚ) * (n : ℚ) := by
      obtain ⟨u, rfl⟩ := hk_odd
      have hexp : 2 * u + 1 + 1 - 2 * j = (2 * u + 1 - 1 - 2 * j) + 2 := by omega
      rw [hexp, pow_add, sq]
      ring
    dsimp only [primeFactorGeomProd]
    push_cast
    calc
      ((k + 1).choose (2 * j) : ℚ) * bernoulli (2 * j) *
          (n : ℚ) ^ (k + 1 - 2 * j) * ∏ p ∈ n.primeFactors, (1 - (p : ℚ) ^ (2 * j - 1))
        = ((k + 1).choose (2 * j) : ℚ) * bernoulli (2 * j) * (n : ℚ) ^ (k - 1 - 2 * j) *
            (n : ℚ) * ((n : ℚ) * ∏ p ∈ n.primeFactors, (1 - (p : ℚ) ^ (2 * j - 1))) := by
          rw [hpow_j]
          ring
      _ = (n : ℚ) * (n.totient : ℚ) * ((-1 : ℚ) ^ n.primeFactors.card *
            (((k + 1).choose (2 * j) : ℚ) * bernoulli (2 * j) * (n : ℚ) ^ (k - 1 - 2 * j) *
              ∏ x ∈ n.primeFactors,
                ((x : ℚ) * ∑ i ∈ Finset.range (2 * j - 1), (x : ℚ) ^ i))) := by
          rw [hj_prod]
          ring
  rw [hk_pow, hsum_eq]
  ring

private theorem dvd_coprimePowSum_of_rat_quotient_int {k n : ℕ} (q : ℚ)
    (heq : (ArithmeticFunction.coprimePowSum k n : ℚ) =
      (ArithmeticFunction.coprimePowSum 1 n : ℚ) * q)
    (hq : q ∈ Set.range (Int.cast : ℤ → ℚ)) :
    ArithmeticFunction.coprimePowSum 1 n ∣ ArithmeticFunction.coprimePowSum k n := by
  obtain ⟨z, rfl⟩ := hq
  have hz_eq : ((ArithmeticFunction.coprimePowSum k n : ℤ) : ℚ) =
      (((ArithmeticFunction.coprimePowSum 1 n : ℤ) * z : ℤ) : ℚ) := by
    push_cast
    exact heq
  have hdvd_int :
      (ArithmeticFunction.coprimePowSum 1 n : ℤ) ∣ (ArithmeticFunction.coprimePowSum k n : ℤ) :=
    ⟨z, Int.cast_injective hz_eq⟩
  exact Int.ofNat_dvd.mp hdvd_int

/-- The exponent $k = 3$ belongs to $\mathcal{D}_1$: $\varphi_1(n) \mid \varphi_3(n)$ for every
$n \ge 1$. -/
theorem three_mem_totientDivisibilitySet_one : 3 ∈ totientDivisibilitySet 1 := by
  refine ⟨by decide, fun n hn ↦ ?_⟩
  rcases eq_or_lt_of_le hn with rfl | hn_gt
  · rw [ArithmeticFunction.coprimePowSum_one, ArithmeticFunction.coprimePowSum_one]
  · have hquot := coprimePowSum_eq_mul_coprimePowSum_one (k := 3) (by decide) (by decide) hn_gt
    refine dvd_coprimePowSum_of_rat_quotient_int _ hquot ?_
    let W : ℤ := (n : ℤ) ^ 2 + (-1 : ℤ) ^ n.primeFactors.card * primeFactorGeomProd n 1
    have hval :
        (2 * (n : ℚ) ^ (3 - 1)) / (((3 : ℕ) : ℚ) + 1) +
            (2 * (-1 : ℚ) ^ n.primeFactors.card / (((3 : ℕ) : ℚ) + 1)) *
              ∑ j ∈ Finset.Icc 1 ((3 - 1) / 2),
                ((3 + 1).choose (2 * j) : ℚ) * bernoulli (2 * j) *
                  (n : ℚ) ^ (3 - 1 - 2 * j) * (primeFactorGeomProd n (2 * j - 1) : ℚ) =
          (W : ℚ) / 2 := by
      have hIcc : Finset.Icc 1 ((3 - 1) / 2) = ({1} : Finset ℕ) := by decide
      rw [hIcc, Finset.sum_singleton]
      dsimp only [W]
      push_cast
      norm_num [bernoulli_two, Nat.choose]
      ring
    rw [hval]
    have hdvd2 : (2 : ℤ) ∣ W := by
      rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      dsimp only [W, primeFactorGeomProd]
      push_cast
      by_cases h2 : 2 ∣ n
      · have hn0 : (n : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff n 2).mpr h2
        have hmem2 : 2 ∈ n.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, by omega⟩
        have hprod0 :
            ∏ x ∈ n.primeFactors, ((x : ZMod 2) * ∑ i ∈ Finset.range 1, (x : ZMod 2) ^ i) = 0 :=
          Finset.prod_eq_zero hmem2 (by decide)
        rw [hn0, hprod0]
        ring
      · have hne0_eq1 : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
        have hn1 : (n : ZMod 2) = 1 :=
          hne0_eq1 (n : ZMod 2) fun h0 ↦ h2 ((ZMod.natCast_eq_zero_iff n 2).mp h0)
        have hprod1 :
            ∏ x ∈ n.primeFactors, ((x : ZMod 2) * ∑ i ∈ Finset.range 1, (x : ZMod 2) ^ i) = 1 := by
          refine Finset.prod_eq_one fun p hp ↦ ?_
          have hp_not2 : ¬ 2 ∣ p := fun hp2 ↦
            h2 (dvd_trans hp2 (Nat.dvd_of_mem_primeFactors hp))
          have hp1 : (p : ZMod 2) = 1 :=
            hne0_eq1 (p : ZMod 2) fun h0 ↦ hp_not2 ((ZMod.natCast_eq_zero_iff p 2).mp h0)
          rw [hp1]
          decide
        have hneg1 : (-1 : ZMod 2) = 1 := by decide
        rw [hn1, hprod1, hneg1]
        simp only [one_pow, mul_one]
        decide
    obtain ⟨z, hz⟩ := hdvd2
    exact ⟨z, by rw [hz]; push_cast; ring⟩

private theorem bernoulli_even_values_up_to_fourteen :
    bernoulli 4 = -1 / 30 ∧ bernoulli 6 = 1 / 42 ∧ bernoulli 8 = -1 / 30 ∧
      bernoulli 10 = 5 / 66 ∧ bernoulli 12 = -691 / 2730 ∧ bernoulli 14 = 7 / 6 := by
  have hb3 : bernoulli 3 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)
  have hb4 : bernoulli 4 = -1 / 30 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by decide : 4 ≠ 1), bernoulli'_four]
  have hb5 : bernoulli 5 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)
  have hb7 : bernoulli 7 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)
  have hb9 : bernoulli 9 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)
  have hb11 : bernoulli 11 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)
  have hb13 : bernoulli 13 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)
  have hb6 : bernoulli 6 = 1 / 42 := by
    have h := sum_bernoulli 7
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
    norm_num [Nat.choose, bernoulli_zero, bernoulli_one, bernoulli_two, hb3, hb4, hb5] at h
    linarith
  have hb8 : bernoulli 8 = -1 / 30 := by
    have h := sum_bernoulli 9
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
    norm_num [Nat.choose, bernoulli_zero, bernoulli_one, bernoulli_two, hb3, hb4, hb5, hb6,
      hb7] at h
    linarith
  have hb10 : bernoulli 10 = 5 / 66 := by
    have h := sum_bernoulli 11
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
    norm_num [Nat.choose, bernoulli_zero, bernoulli_one, bernoulli_two, hb3, hb4, hb5, hb6,
      hb7, hb8, hb9] at h
    linarith
  have hb12 : bernoulli 12 = -691 / 2730 := by
    have h := sum_bernoulli 13
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
    norm_num [Nat.choose, bernoulli_zero, bernoulli_one, bernoulli_two, hb3, hb4, hb5, hb6,
      hb7, hb8, hb9, hb10, hb11] at h
    linarith
  have hb14 : bernoulli 14 = 7 / 6 := by
    have h := sum_bernoulli 15
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
    norm_num [Nat.choose, bernoulli_zero, bernoulli_one, bernoulli_two, hb3, hb4, hb5, hb6,
      hb7, hb8, hb9, hb10, hb11, hb12, hb13] at h
    linarith
  exact ⟨hb4, hb6, hb8, hb10, hb12, hb14⟩

private def fifteenNumerator (n : ℕ) : ℤ :=
  3 * (n : ℤ) ^ 14 +
    (-1 : ℤ) ^ n.primeFactors.card *
      (60 * (n : ℤ) ^ 12 * primeFactorGeomProd n 1 -
        182 * (n : ℤ) ^ 10 * primeFactorGeomProd n 3 +
        572 * (n : ℤ) ^ 8 * primeFactorGeomProd n 5 -
        1287 * (n : ℤ) ^ 6 * primeFactorGeomProd n 7 +
        1820 * (n : ℤ) ^ 4 * primeFactorGeomProd n 9 -
        1382 * (n : ℤ) ^ 2 * primeFactorGeomProd n 11 +
        420 * primeFactorGeomProd n 13)

private theorem three_dvd_fifteenNumerator (n : ℕ) :
    (3 : ℤ) ∣ fifteenNumerator n := by
  rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  dsimp only [fifteenNumerator]
  push_cast
  have hc0 : (3 : ZMod 3) = 0 ∧ (60 : ZMod 3) = 0 ∧ (1287 : ZMod 3) = 0 ∧ (420 : ZMod 3) = 0 := by
    decide
  rcases hc0 with ⟨h3, h60, h1287, h420⟩
  rw [h3, h60, h1287, h420]
  by_cases h3n : 3 ∣ n
  · have hn0 : (n : ZMod 3) = 0 := (ZMod.natCast_eq_zero_iff n 3).mpr h3n
    rw [hn0]
    ring
  · have hn_ne : (n : ZMod 3) ≠ 0 := fun h0 ↦ h3n ((ZMod.natCast_eq_zero_iff n 3).mp h0)
    have hsq_one : ∀ x : ZMod 3, x ≠ 0 → x ^ 2 = 1 := by decide
    have hn2 : (n : ZMod 3) ^ 2 = 1 := hsq_one (n : ZMod 3) hn_ne
    have hn4 : (n : ZMod 3) ^ 4 = 1 := by rw [show 4 = 2 * 2 from rfl, pow_mul, hn2, one_pow]
    have hn6 : (n : ZMod 3) ^ 6 = 1 := by rw [show 6 = 2 * 3 from rfl, pow_mul, hn2, one_pow]
    have hn8 : (n : ZMod 3) ^ 8 = 1 := by rw [show 8 = 2 * 4 from rfl, pow_mul, hn2, one_pow]
    have hn10 : (n : ZMod 3) ^ 10 = 1 := by rw [show 10 = 2 * 5 from rfl, pow_mul, hn2, one_pow]
    have hn12 : (n : ZMod 3) ^ 12 = 1 := by rw [show 12 = 2 * 6 from rfl, pow_mul, hn2, one_pow]
    have hgeom9 : ∀ x : ZMod 3, x ≠ 0 →
        x * (∑ i ∈ Finset.range 9, x ^ i) = x * (∑ i ∈ Finset.range 3, x ^ i) := by decide
    have hgeom11 : ∀ x : ZMod 3, x ≠ 0 →
        x * (∑ i ∈ Finset.range 11, x ^ i) = x * (∑ i ∈ Finset.range 5, x ^ i) := by decide
    have hP9 : (primeFactorGeomProd n 9 : ZMod 3) = (primeFactorGeomProd n 3 : ZMod 3) := by
      dsimp only [primeFactorGeomProd]
      push_cast
      refine Finset.prod_congr rfl fun p hp ↦ hgeom9 (p : ZMod 3) fun hp0 ↦
        h3n (dvd_trans ((ZMod.natCast_eq_zero_iff p 3).mp hp0) (Nat.dvd_of_mem_primeFactors hp))
    have hP11 : (primeFactorGeomProd n 11 : ZMod 3) = (primeFactorGeomProd n 5 : ZMod 3) := by
      dsimp only [primeFactorGeomProd]
      push_cast
      refine Finset.prod_congr rfl fun p hp ↦ hgeom11 (p : ZMod 3) fun hp0 ↦
        h3n (dvd_trans ((ZMod.natCast_eq_zero_iff p 3).mp hp0) (Nat.dvd_of_mem_primeFactors hp))
    have hc_rem : (182 : ZMod 3) = 2 ∧ (572 : ZMod 3) = 2 ∧ (1820 : ZMod 3) = 2 ∧
        (1382 : ZMod 3) = 2 := by decide
    rcases hc_rem with ⟨h182, h572, h1820, h1382⟩
    rw [hn2, hn4, hn6, hn8, hn10, hn12, hP9, hP11, h182, h572, h1820, h1382]
    ring

private theorem eight_dvd_fifteenNumerator {n : ℕ} (hn : 1 < n) :
    (8 : ℤ) ∣ fifteenNumerator n := by
  rw [show (8 : ℤ) = ((8 : ℕ) : ℤ) from rfl, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  dsimp only [fifteenNumerator]
  push_cast
  by_cases h2n : 2 ∣ n
  · obtain ⟨q, hnq⟩ := h2n
    have hn_even : (n : ZMod 8) = 2 * (q : ZMod 8) := by
      conv_lhs => rw [hnq]
      push_cast
      rfl
    have heven_vanish : ∀ y : ZMod 8,
        (2 * y) ^ 14 = 0 ∧ (2 * y) ^ 12 = 0 ∧ (2 * y) ^ 10 = 0 ∧ (2 * y) ^ 8 = 0 ∧
          (2 * y) ^ 6 = 0 ∧ (2 * y) ^ 4 = 0 ∧ (1382 : ZMod 8) * (2 * y) ^ 2 = 0 := by decide
    obtain ⟨hp14, hp12, hp10, hp8, hp6, hp4, hp2⟩ := heven_vanish (q : ZMod 8)
    have hmem2 : 2 ∈ n.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.prime_two, ⟨q, hnq⟩, by omega⟩
    have h420_P13 : (420 : ZMod 8) * (primeFactorGeomProd n 13 : ZMod 8) = 0 := by
      dsimp only [primeFactorGeomProd]
      push_cast
      rw [← Finset.mul_prod_erase n.primeFactors _ hmem2]
      have hfac2 : (420 : ZMod 8) * ((2 : ZMod 8) * ∑ i ∈ Finset.range 13, (2 : ZMod 8) ^ i) =
          0 := by decide
      calc
        (420 : ZMod 8) *
            (((2 : ZMod 8) * ∑ i ∈ Finset.range 13, (2 : ZMod 8) ^ i) *
              ∏ x ∈ n.primeFactors.erase 2,
                ((x : ZMod 8) * ∑ i ∈ Finset.range 13, (x : ZMod 8) ^ i))
          = ((420 : ZMod 8) * ((2 : ZMod 8) * ∑ i ∈ Finset.range 13, (2 : ZMod 8) ^ i)) *
              ∏ x ∈ n.primeFactors.erase 2,
                ((x : ZMod 8) * ∑ i ∈ Finset.range 13, (x : ZMod 8) ^ i) := by ring
        _ = 0 := by rw [hfac2, zero_mul]
    rw [hn_even, hp14, hp12, hp10, hp8, hp6, hp4, hp2, h420_P13]
    ring
  · have hsq_odd : ∀ x : ZMod 8, x * 4 ≠ 0 →
        x ^ 2 = 1 ∧
          x * (∑ i ∈ Finset.range 9, x ^ i) = x * (∑ i ∈ Finset.range 1, x ^ i) ∧
          x * (∑ i ∈ Finset.range 11, x ^ i) = x * (∑ i ∈ Finset.range 3, x ^ i) ∧
          x * (∑ i ∈ Finset.range 13, x ^ i) = x * (∑ i ∈ Finset.range 5, x ^ i) ∧
          x * (∑ i ∈ Finset.range 7, x ^ i) = -1 ∧
          (x * ∑ i ∈ Finset.range 3, x ^ i) ^ 2 = 1 := by decide
    have hx_odd_of_not_dvd : ∀ m : ℕ, ¬ 2 ∣ m → (m : ZMod 8) * 4 ≠ 0 := by
      intro m hm h0
      have hdvd8 : 8 ∣ m * 4 := by
        apply (ZMod.natCast_eq_zero_iff (m * 4) 8).mp
        push_cast
        exact h0
      omega
    have hn2 : (n : ZMod 8) ^ 2 = 1 := (hsq_odd (n : ZMod 8) (hx_odd_of_not_dvd n h2n)).1
    have hn_pows :
        (n : ZMod 8) ^ 14 = 1 ∧ (n : ZMod 8) ^ 12 = 1 ∧ (n : ZMod 8) ^ 10 = 1 ∧
          (n : ZMod 8) ^ 8 = 1 ∧ (n : ZMod 8) ^ 6 = 1 ∧ (n : ZMod 8) ^ 4 = 1 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [show 14 = 2 * 7 from rfl, pow_mul, hn2, one_pow]
      · rw [show 12 = 2 * 6 from rfl, pow_mul, hn2, one_pow]
      · rw [show 10 = 2 * 5 from rfl, pow_mul, hn2, one_pow]
      · rw [show 8 = 2 * 4 from rfl, pow_mul, hn2, one_pow]
      · rw [show 6 = 2 * 3 from rfl, pow_mul, hn2, one_pow]
      · rw [show 4 = 2 * 2 from rfl, pow_mul, hn2, one_pow]
    obtain ⟨hp14, hp12, hp10, hp8, hp6, hp4⟩ := hn_pows
    have hp_odd : ∀ p ∈ n.primeFactors, (p : ZMod 8) * 4 ≠ 0 := fun p hp ↦
      hx_odd_of_not_dvd p fun hp2 ↦ h2n (dvd_trans hp2 (Nat.dvd_of_mem_primeFactors hp))
    have hP9 : (primeFactorGeomProd n 9 : ZMod 8) = (primeFactorGeomProd n 1 : ZMod 8) := by
      dsimp only [primeFactorGeomProd]
      push_cast
      exact Finset.prod_congr rfl fun p hp ↦ (hsq_odd (p : ZMod 8) (hp_odd p hp)).2.1
    have hP11 : (primeFactorGeomProd n 11 : ZMod 8) = (primeFactorGeomProd n 3 : ZMod 8) := by
      dsimp only [primeFactorGeomProd]
      push_cast
      exact Finset.prod_congr rfl fun p hp ↦ (hsq_odd (p : ZMod 8) (hp_odd p hp)).2.2.1
    have hP13 : (primeFactorGeomProd n 13 : ZMod 8) = (primeFactorGeomProd n 5 : ZMod 8) := by
      dsimp only [primeFactorGeomProd]
      push_cast
      exact Finset.prod_congr rfl fun p hp ↦ (hsq_odd (p : ZMod 8) (hp_odd p hp)).2.2.2.1
    have hP7 : (primeFactorGeomProd n 7 : ZMod 8) = (-1 : ZMod 8) ^ n.primeFactors.card := by
      dsimp only [primeFactorGeomProd]
      push_cast
      have hcongr :
          ∏ p ∈ n.primeFactors, ((p : ZMod 8) * ∑ i ∈ Finset.range 7, (p : ZMod 8) ^ i) =
            ∏ _p ∈ n.primeFactors, (-1 : ZMod 8) :=
        Finset.prod_congr rfl fun p hp ↦ (hsq_odd (p : ZMod 8) (hp_odd p hp)).2.2.2.2.1
      rw [hcongr, Finset.prod_const]
    have hP3_sq : (primeFactorGeomProd n 3 : ZMod 8) ^ 2 = 1 := by
      dsimp only [primeFactorGeomProd]
      push_cast
      rw [← Finset.prod_pow]
      exact Finset.prod_eq_one fun p hp ↦ (hsq_odd (p : ZMod 8) (hp_odd p hp)).2.2.2.2.2
    have hsign_sq : ((-1 : ZMod 8) ^ n.primeFactors.card) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]
      simp
    rw [hp14, hp12, hp10, hp8, hp6, hp4, hn2, hP9, hP11, hP13, hP7]
    have hfinal : ∀ s p1 p3 p5 : ZMod 8, s ^ 2 = 1 → p3 ^ 2 = 1 →
        (3 : ZMod 8) * 1 + s * ((60 : ZMod 8) * 1 * p1 - (182 : ZMod 8) * 1 * p3 +
          (572 : ZMod 8) * 1 * p5 - (1287 : ZMod 8) * 1 * s + (1820 : ZMod 8) * 1 * p1 -
          (1382 : ZMod 8) * 1 * p3 + (420 : ZMod 8) * p5) = 0 := by decide
    exact hfinal ((-1 : ZMod 8) ^ n.primeFactors.card) (primeFactorGeomProd n 1 : ZMod 8)
      (primeFactorGeomProd n 3 : ZMod 8) (primeFactorGeomProd n 5 : ZMod 8) hsign_sq hP3_sq

/-- The exponent $k = 15$ belongs to $\mathcal{D}_1$: $\varphi_1(n) \mid \varphi_{15}(n)$ for every
$n \ge 1$. -/
theorem fifteen_mem_totientDivisibilitySet_one : 15 ∈ totientDivisibilitySet 1 := by
  refine ⟨by decide, fun n hn ↦ ?_⟩
  rcases eq_or_lt_of_le hn with rfl | hn_gt
  · rw [ArithmeticFunction.coprimePowSum_one, ArithmeticFunction.coprimePowSum_one]
  · have hquot := coprimePowSum_eq_mul_coprimePowSum_one (k := 15) (by decide) (by decide) hn_gt
    refine dvd_coprimePowSum_of_rat_quotient_int _ hquot ?_
    have hval :
        (2 * (n : ℚ) ^ (15 - 1)) / (((15 : ℕ) : ℚ) + 1) +
            (2 * (-1 : ℚ) ^ n.primeFactors.card / (((15 : ℕ) : ℚ) + 1)) *
              ∑ j ∈ Finset.Icc 1 ((15 - 1) / 2),
                ((15 + 1).choose (2 * j) : ℚ) * bernoulli (2 * j) *
                  (n : ℚ) ^ (15 - 1 - 2 * j) * (primeFactorGeomProd n (2 * j - 1) : ℚ) =
          (fifteenNumerator n : ℚ) / 24 := by
      obtain ⟨hb4, hb6, hb8, hb10, hb12, hb14⟩ := bernoulli_even_values_up_to_fourteen
      rw [show (15 - 1) / 2 = 7 from rfl,
        Finset.sum_Icc_succ_top (by decide : 1 ≤ 7),
        Finset.sum_Icc_succ_top (by decide : 1 ≤ 6),
        Finset.sum_Icc_succ_top (by decide : 1 ≤ 5),
        Finset.sum_Icc_succ_top (by decide : 1 ≤ 4),
        Finset.sum_Icc_succ_top (by decide : 1 ≤ 3),
        Finset.sum_Icc_succ_top (by decide : 1 ≤ 2),
        Finset.Icc_self, Finset.sum_singleton]
      dsimp only [fifteenNumerator]
      push_cast
      rw [bernoulli_two, hb4, hb6, hb8, hb10, hb12, hb14]
      norm_num [Nat.choose]
      ring
    rw [hval]
    have hcop : IsCoprime (3 : ℤ) 8 := by decide
    have hdvd24 : (24 : ℤ) ∣ fifteenNumerator n := by
      have hmul := hcop.mul_dvd (three_dvd_fifteenNumerator n)
        (eight_dvd_fifteenNumerator hn_gt)
      simpa using hmul
    obtain ⟨z, hz⟩ := hdvd24
    exact ⟨z, by rw [hz]; push_cast; ring⟩

/-- Büyükaşık–Göral–Sertbaş inclusion $\{1, 3, 15\} \subseteq \mathcal{D}_1$. -/
theorem subset_totientDivisibilitySet_one :
    ({1, 3, 15} : Set ℕ) ⊆ totientDivisibilitySet 1 := by
  intro k hk
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hk
  rcases hk with rfl | rfl | rfl
  · exact self_mem_totientDivisibilitySet 1
  · exact three_mem_totientDivisibilitySet_one
  · exact fifteen_mem_totientDivisibilitySet_one

/-- Complete resolution of the Büyükaşık–Göral–Sertbaş conjecture:
$\mathcal{D}_1 = \{1, 3, 15\}$. -/
theorem totientDivisibilitySet_one_eq :
    totientDivisibilitySet 1 = ({1, 3, 15} : Set ℕ) :=
  Set.Subset.antisymm totientDivisibilitySet_one_subset subset_totientDivisibilitySet_one

end Papers.arxiv_2606_01633
