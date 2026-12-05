module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Fairfax-Ball, "Restricted Binomial
   GCDs at Primes Congruent to -1", arXiv:2609.37754, https://arxiv.org/abs/2609.37754. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.PadicValNat
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Preliminaries on Restricted Binomial GCDs, Parity Digit Sums, and Signed Zero-Sums

This module establishes the foundational definitions and preliminary results for the $p$-adic
valuation of restricted binomial greatest common divisors
$$G(N; m) = \gcd\left\{\binom{N}{k} : 0 < k < N,\ m \mid k\right\}$$
at primes $p \equiv -1 \pmod m$, formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_37754.restrictedBinomGcd`: the greatest common divisor $G(N; m)$ of the
  interior binomial coefficients $\binom{N}{k}$ with $0 < k < N$ and $m \mid k$.
* `Papers.arxiv_2609_37754.evenDigitSum`, `Papers.arxiv_2609_37754.oddDigitSum`: the
  parity-separated base-$p$ digit sums $E_p(N) = \sum_{i\text{ even}} d_i$ and
  $O_p(N) = \sum_{i\text{ odd}} d_i$.
* `Papers.arxiv_2609_37754.borrowCount`, `Papers.arxiv_2609_37754.carryCount`: the base-$p$
  subtraction borrow count and addition carry count appearing in Kummer's theorem.
* `Papers.arxiv_2609_37754.kummer_valuation`, `Papers.arxiv_2609_37754.kummer_valuation_carry`:
  Kummer's theorem expressing $v_p\binom{N}{k}$ in terms of base-$p$ borrows and carries.
* `Papers.arxiv_2609_37754.padicValNat_choose_eq_zero_iff_digits_le`: the digitwise no-borrow
  characterization $v_p\binom{N}{k} = 0 \iff \forall i,\ d_i(k) \le d_i(N)$.
* `Papers.arxiv_2609_37754.IsSignedZeroSum`,
  `Papers.arxiv_2609_37754.IsProperSignedZeroSumBelow`: signed zero-sum pairs modulo $m$ and
  proper nonzero subpairs below $(A, B)$.
* `Papers.arxiv_2609_37754.dvd_iff_dvd_evenDigitSum_sub_oddDigitSum`: signed divisibility
  criterion $m \mid k \iff m \mid E_p(k) - O_p(k)$ when $p \equiv -1 \pmod m$.
* `Papers.arxiv_2609_37754.minimal_isSignedZeroSum_iff`: classification of minimal nonzero
  signed zero-sums modulo $m \ge 3$ as $(1, 1)$, $(m, 0)$, and $(0, m)$.
* `Papers.arxiv_2609_37754.padicValNat_restrictedBinomGcd_eq_zero_iff`: the no-borrow criterion
  characterizing $v_p(G(N; m)) = 0$ via existence of a proper nonzero signed zero-sum below
  $(E_p(N), O_p(N))$.

## Source correspondence

* : definition of $G(N; m)$, parity digit sums $E_p(N)$ and $O_p(N)$,
  Kummer's theorem, signed zero-sums, and signed divisibility.
* : minimal signed zero-sum classification.
* : no-borrow criterion (, generalized without the
  redundant $m \mid N$ hypothesis) and uniform lower-bound corollary.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_37754

/-! ### 1. Restricted Binomial GCD $G(N; m)$ -/

/-- The restricted binomial greatest common divisor
$G(N; m) = \gcd\{\binom{N}{k} : 0 < k < N,\ m \mid k\}$. -/
def restrictedBinomGcd (N m : ℕ) : ℕ := ((Finset.Ioo 0 N).filter (m ∣ ·)).gcd N.choose

lemma restrictedBinomGcd_def (N m : ℕ) :
    restrictedBinomGcd N m = ((Finset.Ioo 0 N).filter (m ∣ ·)).gcd N.choose := rfl

@[simp]
lemma restrictedBinomGcd_zero_right (N : ℕ) : restrictedBinomGcd N 0 = 0 := by
  rw [restrictedBinomGcd_def]
  have hemp : (Finset.Ioo 0 N).filter (0 ∣ ·) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro k hk h0
    rw [zero_dvd_iff] at h0
    exact (Finset.mem_Ioo.mp hk).1.ne' h0
  rw [hemp, Finset.gcd_empty]

/-- Every admissible interior binomial coefficient $\binom{N}{k}$ with $0 < k < N$ and $m \mid k$
is divisible by $G(N; m)$. -/
lemma restrictedBinomGcd_dvd_choose {N m k : ℕ} (hk0 : 0 < k) (hkN : k < N) (hmk : m ∣ k) :
    restrictedBinomGcd N m ∣ N.choose k := by
  apply Finset.gcd_dvd
  simp [hk0, hkN, hmk]

/-- An integer $d \in \mathbb{N}$ divides $G(N; m)$ if and only if $d$ divides $\binom{N}{k}$ for
every $k$ with $0 < k < N$ and $m \mid k$. -/
lemma dvd_restrictedBinomGcd_iff {N m d : ℕ} :
    d ∣ restrictedBinomGcd N m ↔ ∀ k, 0 < k → k < N → m ∣ k → d ∣ N.choose k := by
  rw [restrictedBinomGcd_def, Finset.dvd_gcd_iff]
  simp only [Finset.mem_filter, Finset.mem_Ioo, and_imp]

/-- For $0 < m < N$, the restricted binomial greatest common divisor $G(N; m)$ is nonzero. -/
lemma restrictedBinomGcd_ne_zero {N m : ℕ} (hm0 : 0 < m) (hmN : m < N) :
    restrictedBinomGcd N m ≠ 0 := by
  rw [restrictedBinomGcd_def, Finset.gcd_ne_zero_iff]
  exact ⟨m, by simp [hm0, hmN], (Nat.choose_pos hmN.le).ne'⟩

/-- For a prime $p$ and $0 < m < N$, the $p$-adic valuation of $G(N; m)$ is at least $v$ if and
only if every admissible binomial coefficient $\binom{N}{k}$ has $p$-adic valuation at least $v$. -/
lemma le_padicValNat_restrictedBinomGcd_iff {p N m v : ℕ} (hp : p.Prime) (hm0 : 0 < m)
    (hmN : m < N) :
    v ≤ padicValNat p (restrictedBinomGcd N m) ↔
      ∀ k, 0 < k → k < N → m ∣ k → v ≤ padicValNat p (N.choose k) := by
  rw [Nat.padicValNat_def,
    ← Nat.pow_dvd_iff_le_multiplicity hp.ne_one (restrictedBinomGcd_ne_zero hm0 hmN),
    dvd_restrictedBinomGcd_iff]
  refine forall_congr' fun k ↦ imp_congr_right fun _ ↦ imp_congr_right fun hkN ↦
    imp_congr_right fun _ ↦ ?_
  rw [Nat.padicValNat_def, Nat.pow_dvd_iff_le_multiplicity hp.ne_one (Nat.choose_pos hkN.le).ne']

/-- If every admissible binomial coefficient $\binom{N}{k}$ has $p$-adic valuation at least $v$ and
some admissible witness $k$ has $p$-adic valuation at most $v$, then $v_p(G(N; m)) = v$. -/
lemma padicValNat_restrictedBinomGcd_eq_of_le_of_exists {p N m v : ℕ} (hp : p.Prime) (hm0 : 0 < m)
    (hmN : m < N)
    (hlow : ∀ k, 0 < k → k < N → m ∣ k → v ≤ padicValNat p (N.choose k))
    (hwit : ∃ k, 0 < k ∧ k < N ∧ m ∣ k ∧ padicValNat p (N.choose k) ≤ v) :
    padicValNat p (restrictedBinomGcd N m) = v := by
  apply le_antisymm
  · rcases hwit with ⟨k, hk0, hkN, hmk, hkv⟩
    have hle : padicValNat p (restrictedBinomGcd N m) ≤ padicValNat p (N.choose k) := by
      exact (le_padicValNat_restrictedBinomGcd_iff hp hm0 hmN).mp le_rfl k hk0 hkN hmk
    exact hle.trans hkv
  · exact (le_padicValNat_restrictedBinomGcd_iff hp hm0 hmN).mpr hlow

/-! ### 2. Parity-Separated Base-$p$ Digit Sums $E_p(N)$ and $O_p(N)$ -/

/-- Sum $E_p(N) = \sum_{i\text{ even}} d_i$ of the even-indexed base-$p$ digits of $N$. -/
def evenDigitSum (p N : ℕ) : ℕ :=
  ∑ i ∈ (Finset.range (Nat.digits p N).length).filter Even, (Nat.digits p N).getD i 0

/-- Sum $O_p(N) = \sum_{i\text{ odd}} d_i$ of the odd-indexed base-$p$ digits of $N$. -/
def oddDigitSum (p N : ℕ) : ℕ :=
  ∑ i ∈ (Finset.range (Nat.digits p N).length).filter Odd, (Nat.digits p N).getD i 0

lemma evenDigitSum_def (p N : ℕ) :
    evenDigitSum p N =
      ∑ i ∈ (Finset.range (Nat.digits p N).length).filter Even, (Nat.digits p N).getD i 0 := rfl

lemma oddDigitSum_def (p N : ℕ) :
    oddDigitSum p N =
      ∑ i ∈ (Finset.range (Nat.digits p N).length).filter Odd, (Nat.digits p N).getD i 0 := rfl

@[simp]
lemma evenDigitSum_zero (p : ℕ) : evenDigitSum p 0 = 0 := by
  simp [evenDigitSum]

@[simp]
lemma oddDigitSum_zero (p : ℕ) : oddDigitSum p 0 = 0 := by
  simp [oddDigitSum]

/-- Extending the summation range past the length of the base-$p$ digit list does not change
$E_p(N)$. -/
lemma evenDigitSum_eq_sum_range {p N B : ℕ} (hB : (Nat.digits p N).length ≤ B) :
    evenDigitSum p N = ∑ i ∈ (Finset.range B).filter Even, (Nat.digits p N).getD i 0 := by
  rw [evenDigitSum_def]
  apply Finset.sum_subset (Finset.filter_subset_filter _ (Finset.range_mono hB))
  intro i _ hinot
  simp only [Finset.mem_filter, Finset.mem_range] at hinot ⊢
  have hge : (Nat.digits p N).length ≤ i := by
    by_contra hlt
    exact hinot ⟨Nat.lt_of_not_ge hlt, by grind⟩
  exact List.getD_eq_default _ _ hge

/-- Extending the summation range past the length of the base-$p$ digit list does not change
$O_p(N)$. -/
lemma oddDigitSum_eq_sum_range {p N B : ℕ} (hB : (Nat.digits p N).length ≤ B) :
    oddDigitSum p N = ∑ i ∈ (Finset.range B).filter Odd, (Nat.digits p N).getD i 0 := by
  rw [oddDigitSum_def]
  apply Finset.sum_subset (Finset.filter_subset_filter _ (Finset.range_mono hB))
  intro i _ hinot
  simp only [Finset.mem_filter, Finset.mem_range] at hinot ⊢
  have hge : (Nat.digits p N).length ≤ i := by
    by_contra hlt
    exact hinot ⟨Nat.lt_of_not_ge hlt, by grind⟩
  exact List.getD_eq_default _ _ hge

private lemma list_evenSum_cons (d : ℕ) (L : List ℕ) :
    ∑ i ∈ (Finset.range (d :: L).length).filter Even, (d :: L).getD i 0 =
      d + ∑ j ∈ (Finset.range L.length).filter Odd, L.getD j 0 := by
  rw [List.length_cons, Finset.range_add_one', Finset.filter_insert]
  have hev0 : Even (0 : ℕ) := Even.zero
  rw [ite_eq_left hev0]
  have hnotmem : 0 ∉ ((Finset.range L.length).map ⟨(· + 1), add_left_injective 1⟩).filter Even := by
    simp
  rw [Finset.sum_insert hnotmem]
  congr 1
  have hfilt :
      ((Finset.range L.length).map ⟨(· + 1), add_left_injective 1⟩).filter Even =
        ((Finset.range L.length).filter Odd).map ⟨(· + 1), add_left_injective 1⟩ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨⟨j, hj, rfl⟩, hev⟩
      exact ⟨j, ⟨hj, by grind⟩, rfl⟩
    · rintro ⟨j, ⟨hj, hodd⟩, rfl⟩
      exact ⟨⟨j, hj, rfl⟩, by grind⟩
  rw [hfilt, Finset.sum_map]
  rfl

private lemma list_oddSum_cons (d : ℕ) (L : List ℕ) :
    ∑ i ∈ (Finset.range (d :: L).length).filter Odd, (d :: L).getD i 0 =
      ∑ j ∈ (Finset.range L.length).filter Even, L.getD j 0 := by
  rw [List.length_cons, Finset.range_add_one', Finset.filter_insert]
  rw [ite_eq_right Nat.not_odd_zero]
  have hfilt :
      ((Finset.range L.length).map ⟨(· + 1), add_left_injective 1⟩).filter Odd =
        ((Finset.range L.length).filter Even).map ⟨(· + 1), add_left_injective 1⟩ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨⟨j, hj, rfl⟩, hodd⟩
      exact ⟨j, ⟨hj, by grind⟩, rfl⟩
    · rintro ⟨j, ⟨hj, hev⟩, rfl⟩
      exact ⟨⟨j, hj, rfl⟩, by grind⟩
  rw [hfilt, Finset.sum_map]
  rfl

private lemma list_evenSum_add_oddSum (L : List ℕ) :
    (∑ i ∈ (Finset.range L.length).filter Even, L.getD i 0) +
      (∑ i ∈ (Finset.range L.length).filter Odd, L.getD i 0) = L.sum := by
  induction L with
  | nil => simp
  | cons d tl ih =>
    rw [list_evenSum_cons, list_oddSum_cons, List.sum_cons, add_assoc]
    congr 1
    rw [add_comm, ih]

/-- The sum of the even-indexed and odd-indexed base-$p$ digit sums equals the full base-$p$ digit
sum. -/
lemma evenDigitSum_add_oddDigitSum (p N : ℕ) :
    evenDigitSum p N + oddDigitSum p N = (Nat.digits p N).sum :=
  list_evenSum_add_oddSum (Nat.digits p N)

/-- Division recurrence for the even-indexed base-$p$ digit sum of a positive integer $N$ in base
$p \ge 2$. -/
lemma evenDigitSum_div_rec {p N : ℕ} (hp : 2 ≤ p) (hN : 0 < N) :
    evenDigitSum p N = N % p + oddDigitSum p (N / p) := by
  rw [evenDigitSum_def, oddDigitSum_def, Nat.digits_eq_cons_digits_div hp hN.ne',
    list_evenSum_cons]

/-- Division recurrence for the odd-indexed base-$p$ digit sum of a positive integer $N$ in base
$p \ge 2$. -/
lemma oddDigitSum_div_rec {p N : ℕ} (hp : 2 ≤ p) (hN : 0 < N) :
    oddDigitSum p N = evenDigitSum p (N / p) := by
  rw [oddDigitSum_def, evenDigitSum_def, Nat.digits_eq_cons_digits_div hp hN.ne',
    list_oddSum_cons]

/-- For $p \ge 2$, the even-indexed base-$p$ digit sum of $p^s$ is $1$ when $s$ is even and $0$
when $s$ is odd. -/
lemma evenDigitSum_pow {p s : ℕ} (hp : 2 ≤ p) :
    evenDigitSum p (p ^ s) = if Even s then 1 else 0 := by
  have hp0 : 0 < p := by lia
  match s with
  | 0 =>
    rw [pow_zero, evenDigitSum_div_rec hp zero_lt_one, Nat.mod_eq_of_lt hp, Nat.div_eq_of_lt hp,
      oddDigitSum_zero]
    simp
  | 1 =>
    rw [pow_one, evenDigitSum_div_rec hp hp0, Nat.mod_self, zero_add, Nat.div_self hp0,
      oddDigitSum_div_rec hp zero_lt_one, Nat.div_eq_of_lt hp, evenDigitSum_zero]
    simp
  | t + 2 =>
    have h1 : p ^ (t + 2) = p * (p * p ^ t) := by ring
    rw [h1, evenDigitSum_div_rec hp (by positivity), Nat.mul_mod_right, zero_add,
      Nat.mul_div_right _ hp0, oddDigitSum_div_rec hp (by positivity),
      Nat.mul_div_right _ hp0, evenDigitSum_pow hp]
    split_ifs <;> grind

/-- For $p \ge 2$, the odd-indexed base-$p$ digit sum of $p^s$ is $1$ when $s$ is odd and $0$ when
$s$ is even. -/
lemma oddDigitSum_pow {p s : ℕ} (hp : 2 ≤ p) :
    oddDigitSum p (p ^ s) = if Odd s then 1 else 0 := by
  have hp0 : 0 < p := by lia
  cases s with
  | zero =>
    rw [pow_zero, oddDigitSum_div_rec hp zero_lt_one, Nat.div_eq_of_lt hp, evenDigitSum_zero]
    simp
  | succ s =>
    rw [pow_succ', oddDigitSum_div_rec hp (by positivity), Nat.mul_div_right _ hp0,
      evenDigitSum_pow hp]
    split_ifs <;> grind

private lemma list_evenSum_sub_oddSum_eq_ofDigits :
    ∀ L : List ℕ,
      ((∑ i ∈ (Finset.range L.length).filter Even, L.getD i 0 : ℕ) : ℤ) -
        ((∑ i ∈ (Finset.range L.length).filter Odd, L.getD i 0 : ℕ) : ℤ) =
          Nat.ofDigits (-1 : ℤ) L
  | [] => by simp [Nat.ofDigits]
  | [a] => by
    rw [list_evenSum_cons, list_oddSum_cons]
    simp [Nat.ofDigits]
  | a :: b :: t => by
    rw [list_evenSum_cons, list_oddSum_cons, list_oddSum_cons, list_evenSum_cons]
    have ih := list_evenSum_sub_oddSum_eq_ofDigits t
    simp only [Nat.ofDigits]
    push_cast at ih ⊢
    linarith [ih]

/-- The alternating difference $E_p(N) - O_p(N)$ equals the evaluation at $-1 \in \mathbb{Z}$ of
the base-$p$ digit polynomial of $N$. -/
lemma evenDigitSum_sub_oddDigitSum_eq_ofDigits (p N : ℕ) :
    (evenDigitSum p N : ℤ) - (oddDigitSum p N : ℤ) = Nat.ofDigits (-1 : ℤ) (Nat.digits p N) :=
  list_evenSum_sub_oddSum_eq_ofDigits (Nat.digits p N)

/-! ### 3. Kummer's Theorem in Borrow & Carry Forms and Digitwise No-Borrow Criterion -/

/-- Number of base-$p$ borrows when subtracting $k$ from $N$. -/
def borrowCount (p N k : ℕ) : ℕ :=
  ((Finset.Ico 1 (Nat.log p N + 1)).filter (fun i ↦ N % p ^ i < k % p ^ i)).card

/-- Number of base-$p$ carries when adding $k$ and $N - k$. -/
def carryCount (p N k : ℕ) : ℕ :=
  ((Finset.Ico 1 (Nat.log p N + 1)).filter (fun i ↦ p ^ i ≤ k % p ^ i + (N - k) % p ^ i)).card

lemma borrowCount_def (p N k : ℕ) :
    borrowCount p N k =
      ((Finset.Ico 1 (Nat.log p N + 1)).filter (fun i ↦ N % p ^ i < k % p ^ i)).card := rfl

lemma carryCount_def (p N k : ℕ) :
    carryCount p N k =
      ((Finset.Ico 1 (Nat.log p N + 1)).filter
        (fun i ↦ p ^ i ≤ k % p ^ i + (N - k) % p ^ i)).card := rfl

private lemma mod_lt_mod_iff_le_mod_add_sub_mod {m N k : ℕ} (hm : 0 < m) (hkn : k ≤ N) :
    N % m < k % m ↔ m ≤ k % m + (N - k) % m := by
  have hk_lt : k % m < m := Nat.mod_lt k hm
  have hnk_lt : (N - k) % m < m := Nat.mod_lt (N - k) hm
  have hN_eq : N % m = (k % m + (N - k) % m) % m := by
    conv_lhs => rw [← Nat.add_sub_cancel' hkn, Nat.add_mod]
  constructor
  · intro hlt
    by_contra hge
    push Not at hge
    rw [hN_eq, Nat.mod_eq_of_lt hge] at hlt
    lia
  · intro hle
    have hlt2 : k % m + (N - k) % m < m + k % m := by lia
    have hsub : (k % m + (N - k) % m) % m = k % m + (N - k) % m - m := by
      have h2m : k % m + (N - k) % m < 2 * m := by lia
      have hdiv : (k % m + (N - k) % m) / m = 1 := by
        apply le_antisymm
        · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hm).mpr (by lia))
        · exact (Nat.le_div_iff_mul_le hm).mpr (by lia)
      have := Nat.div_add_mod (k % m + (N - k) % m) m
      lia
    rw [hN_eq, hsub]
    lia

/-- For $k \le N$, the base-$p$ subtraction borrow count equals the base-$p$ addition carry count
for $k$ and $N - k$. -/
theorem borrowCount_eq_carryCount {p N k : ℕ} (hkn : k ≤ N) :
    borrowCount p N k = carryCount p N k := by
  rcases eq_or_ne p 0 with rfl | hp0
  · simp [borrowCount, carryCount]
  · rw [borrowCount_def, carryCount_def]
    congr 1
    ext i
    simp only [Finset.mem_filter, and_congr_right_iff]
    intro _
    exact mod_lt_mod_iff_le_mod_add_sub_mod (Nat.pow_pos (Nat.pos_of_ne_zero hp0)) hkn

/-- Kummer's theorem (carry form): for prime $p$ and $k \le N$, the $p$-adic valuation of
$\binom{N}{k}$ equals the number of base-$p$ carries when adding $k$ and $N - k$. -/
theorem kummer_valuation_carry {p N k : ℕ} (hp : p.Prime) (hkn : k ≤ N) :
    padicValNat p (N.choose k) = carryCount p N k := by
  rw [Nat.padicValNat_def, ← Nat.factorization_def _ hp,
    Nat.factorization_choose hp hkn (Nat.lt_add_one _), carryCount_def]

/-- Kummer's theorem (borrow form): for prime $p$ and $k \le N$, the $p$-adic valuation of
$\binom{N}{k}$ equals the number of base-$p$ borrows when subtracting $k$ from $N$. -/
theorem kummer_valuation {p N k : ℕ} (hp : p.Prime) (hkn : k ≤ N) :
    padicValNat p (N.choose k) = borrowCount p N k := by
  rw [borrowCount_eq_carryCount hkn, kummer_valuation_carry hp hkn]

/-- Extending the borrow-check range above $\lfloor \log_p N \rfloor + 1$ does not change
`borrowCount` when $p > 1$ and $k \le N$. -/
lemma borrowCount_eq_card_Ico {p N k b : ℕ} (hp : 1 < p) (hkn : k ≤ N) (hb : Nat.log p N < b) :
    borrowCount p N k = ((Finset.Ico 1 b).filter (fun i ↦ N % p ^ i < k % p ^ i)).card := by
  rw [borrowCount_def]
  congr 1
  apply Finset.Subset.antisymm
  · exact Finset.filter_subset_filter _ (Finset.Ico_subset_Ico_right hb)
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_Ico] at hi ⊢
    refine ⟨⟨hi.1.1, ?_⟩, hi.2⟩
    by_contra hge
    have hle : Nat.log p N + 1 ≤ i := Nat.not_lt.mp hge
    have hpow : N < p ^ i :=
      (Nat.lt_pow_succ_log_self hp N).trans_le (Nat.pow_le_pow_right hp.pos hle)
    have hkpow : k < p ^ i := hkn.trans_lt hpow
    rw [Nat.mod_eq_of_lt hpow, Nat.mod_eq_of_lt hkpow] at hi
    exact Nat.not_lt.mpr hkn hi.2

private lemma mod_pow_succ_div_pow {p : ℕ} (hp : 0 < p) (x j : ℕ) :
    (x % p ^ (j + 1)) / p ^ j = x / p ^ j % p := by
  have hpow_pos : 0 < p ^ j := Nat.pow_pos hp
  have hdecomp : x = p ^ j * (p * (x / p ^ (j + 1))) + x % p ^ (j + 1) := by
    have h0 := (Nat.div_add_mod x (p ^ (j + 1))).symm
    rwa [pow_succ, mul_assoc] at h0
  have hdiv : x / p ^ j = p * (x / p ^ (j + 1)) + (x % p ^ (j + 1)) / p ^ j := by
    conv_lhs => rw [hdecomp, Nat.mul_add_div hpow_pos]
  have hlt : (x % p ^ (j + 1)) / p ^ j < p := by
    rw [Nat.div_lt_iff_lt_mul hpow_pos, mul_comm, ← pow_succ]
    exact Nat.mod_lt x (Nat.pow_pos hp)
  rw [hdiv, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

private lemma digit_le_of_mod_pow_le {p N k j : ℕ} (hp : 2 ≤ p)
    (h : k % p ^ (j + 1) ≤ N % p ^ (j + 1)) :
    (Nat.digits p k).getD j 0 ≤ (Nat.digits p N).getD j 0 := by
  have hp0 : 0 < p := by lia
  rw [Nat.getD_digits k j hp, Nat.getD_digits N j hp,
    ← mod_pow_succ_div_pow hp0 k j, ← mod_pow_succ_div_pow hp0 N j]
  exact Nat.div_le_div_right h

private lemma mod_pow_le_of_digits_le {p N k : ℕ} (hp : 2 ≤ p)
    (h : ∀ j, (Nat.digits p k).getD j 0 ≤ (Nat.digits p N).getD j 0) (i : ℕ) :
    k % p ^ i ≤ N % p ^ i := by
  have hp0 : 0 < p := by lia
  induction i with
  | zero => simp [Nat.mod_one]
  | succ i ih =>
    have hsplit : ∀ x : ℕ, x % p ^ (i + 1) = p ^ i * ((Nat.digits p x).getD i 0) + x % p ^ i := by
      intro x
      rw [Nat.getD_digits x i hp, ← mod_pow_succ_div_pow hp0 x i]
      have h1 := Nat.div_add_mod (x % p ^ (i + 1)) (p ^ i)
      have hmod : (x % p ^ (i + 1)) % p ^ i = x % p ^ i :=
        Nat.mod_mod_of_dvd x (Nat.pow_dvd_pow p (Nat.le_succ i))
      rw [hmod] at h1
      exact h1.symm
    rw [hsplit k, hsplit N]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (h i)) ih

/-- If every base-$p$ digit of $k$ is at most the corresponding base-$p$ digit of $N$ (with
$p \ge 2$), then $k \le N$ and subtracting $k$ from $N$ in base $p$ incurs zero borrows. -/
lemma le_and_borrowCount_eq_zero_of_digits_le {p N k : ℕ} (hp : 2 ≤ p)
    (h : ∀ i, (Nat.digits p k).getD i 0 ≤ (Nat.digits p N).getD i 0) :
    k ≤ N ∧ borrowCount p N k = 0 := by
  have hmod : ∀ i, k % p ^ i ≤ N % p ^ i := mod_pow_le_of_digits_le hp h
  have hkn : k ≤ N := by
    let B := max (Nat.digits p k).length (Nat.digits p N).length
    have hklt : k < p ^ B :=
      (Nat.lt_base_pow_length_digits hp).trans_le
        (Nat.pow_le_pow_right (by lia) (le_max_left _ _))
    have hNlt : N < p ^ B :=
      (Nat.lt_base_pow_length_digits hp).trans_le
        (Nat.pow_le_pow_right (by lia) (le_max_right _ _))
    have hB := hmod B
    rwa [Nat.mod_eq_of_lt hklt, Nat.mod_eq_of_lt hNlt] at hB
  refine ⟨hkn, ?_⟩
  rw [borrowCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _
  exact Nat.not_lt.mpr (hmod i)

/-- Digitwise no-borrow characterization: for prime $p$ and $k \le N$, the binomial coefficient
$\binom{N}{k}$ has $p$-adic valuation $0$ if and only if every base-$p$ digit of $k$ is at most the
corresponding base-$p$ digit of $N$. -/
theorem padicValNat_choose_eq_zero_iff_digits_le {p N k : ℕ} (hp : p.Prime) (hkn : k ≤ N) :
    padicValNat p (N.choose k) = 0 ↔
      ∀ i, (Nat.digits p k).getD i 0 ≤ (Nat.digits p N).getD i 0 := by
  rw [kummer_valuation hp hkn]
  constructor
  · intro h0 i
    rw [borrowCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
    apply digit_le_of_mod_pow_le hp.two_le
    by_cases hi : i + 1 < Nat.log p N + 1
    · have hmem : i + 1 ∈ Finset.Ico 1 (Nat.log p N + 1) :=
        Finset.mem_Ico.mpr ⟨by lia, hi⟩
      exact Nat.not_lt.mp (h0 hmem)
    · have hge : Nat.log p N + 1 ≤ i + 1 := Nat.not_lt.mp hi
      have hNlt : N < p ^ (i + 1) :=
        (Nat.lt_pow_succ_log_self hp.one_lt N).trans_le (Nat.pow_le_pow_right hp.pos hge)
      have hklt : k < p ^ (i + 1) := hkn.trans_lt hNlt
      rw [Nat.mod_eq_of_lt hklt, Nat.mod_eq_of_lt hNlt]
      exact hkn
  · intro h
    exact (le_and_borrowCount_eq_zero_of_digits_le hp.two_le h).2

/-! ### 4. Signed Zero-Sums, Signed Divisibility, and Minimal Signed Zero-Sums -/

/-- A pair $(a, b) \in \mathbb{N}^2$ is a signed zero-sum modulo $m$ if $m \mid a - b$ in
$\mathbb{Z}$. -/
def IsSignedZeroSum (m : ℕ) (ab : ℕ × ℕ) : Prop := (m : ℤ) ∣ (ab.1 : ℤ) - (ab.2 : ℤ)

/-- A pair $(a, b) \in \mathbb{N}^2$ is a proper signed zero-sum modulo $m$ below $(A, B)$ if it is
a signed zero-sum modulo $m$ satisfying $a \le A$, $b \le B$, $(a, b) \ne (0, 0)$, and
$(a, b) \ne (A, B)$. -/
def IsProperSignedZeroSumBelow (m : ℕ) (AB ab : ℕ × ℕ) : Prop :=
  IsSignedZeroSum m ab ∧ ab.1 ≤ AB.1 ∧ ab.2 ≤ AB.2 ∧ ab ≠ (0, 0) ∧ ab ≠ AB

lemma isSignedZeroSum_def (m : ℕ) (ab : ℕ × ℕ) :
    IsSignedZeroSum m ab = ((m : ℤ) ∣ (ab.1 : ℤ) - (ab.2 : ℤ)) := rfl

lemma isProperSignedZeroSumBelow_def (m : ℕ) (AB ab : ℕ × ℕ) :
    IsProperSignedZeroSumBelow m AB ab =
      (IsSignedZeroSum m ab ∧ ab.1 ≤ AB.1 ∧ ab.2 ≤ AB.2 ∧ ab ≠ (0, 0) ∧ ab ≠ AB) := rfl

@[simp, grind =]
lemma isSignedZeroSum_iff {m : ℕ} {ab : ℕ × ℕ} :
    IsSignedZeroSum m ab ↔ (m : ℤ) ∣ (ab.1 : ℤ) - (ab.2 : ℤ) := Iff.rfl

@[simp, grind =]
lemma isProperSignedZeroSumBelow_iff {m : ℕ} {AB ab : ℕ × ℕ} :
    IsProperSignedZeroSumBelow m AB ab ↔
      IsSignedZeroSum m ab ∧ ab.1 ≤ AB.1 ∧ ab.2 ≤ AB.2 ∧ ab ≠ (0, 0) ∧ ab ≠ AB := Iff.rfl

/-- Signed divisibility criterion: when $p \equiv -1 \pmod m$, a natural number $k$ is divisible by
$m$ if and only if $m \mid E_p(k) - O_p(k)$ in $\mathbb{Z}$. -/
theorem dvd_iff_dvd_evenDigitSum_sub_oddDigitSum {m p k : ℕ} (hp : (p : ℤ) ≡ -1 [ZMOD m]) :
    m ∣ k ↔ (m : ℤ) ∣ (evenDigitSum p k : ℤ) - (oddDigitSum p k : ℤ) := by
  rw [← Int.ofNat_dvd, evenDigitSum_sub_oddDigitSum_eq_ofDigits]
  have hmod : (k : ℤ) ≡ Nat.ofDigits (-1 : ℤ) (Nat.digits p k) [ZMOD m] :=
    Nat.zmodeq_ofDigits_digits m p (-1 : ℤ) hp k
  rw [Int.dvd_iff_emod_eq_zero, Int.dvd_iff_emod_eq_zero, hmod]

/-- Reformulation of signed divisibility using `IsSignedZeroSum`: when $p \equiv -1 \pmod m$,
$m \mid k$ if and only if $(E_p(k), O_p(k))$ is a signed zero-sum modulo $m$. -/
theorem dvd_iff_isSignedZeroSum_digitSums {m p k : ℕ} (hp : (p : ℤ) ≡ -1 [ZMOD m]) :
    m ∣ k ↔ IsSignedZeroSum m (evenDigitSum p k, oddDigitSum p k) :=
  dvd_iff_dvd_evenDigitSum_sub_oddDigitSum hp

/-- Every minimal nonzero signed zero-sum modulo $m \ge 3$ is $(1, 1)$, $(m, 0)$, or $(0, m)$. -/
theorem eq_of_minimal_isSignedZeroSum {m : ℕ} (hm : 3 ≤ m) {AB : ℕ × ℕ}
    (hAB : IsSignedZeroSum m AB) (hne : AB ≠ (0, 0))
    (hmin : ¬∃ ab, IsProperSignedZeroSumBelow m AB ab) :
    AB = (1, 1) ∨ AB = (m, 0) ∨ AB = (0, m) := by
  rcases AB with ⟨A, B⟩
  rcases Nat.eq_zero_or_pos A with rfl | hA
  · have hB0 : 0 < B := by
      rcases Nat.eq_zero_or_pos B with rfl | hB
      · exact False.elim (hne rfl)
      · exact hB
    have hmB : m ∣ B := by
      rw [isSignedZeroSum_iff] at hAB
      exact Int.ofNat_dvd.mp (by simpa using hAB.neg_right)
    have hle : m ≤ B := Nat.le_of_dvd hB0 hmB
    rcases hle.eq_or_lt with rfl | hlt
    · exact Or.inr (Or.inr rfl)
    · exfalso
      apply hmin
      refine ⟨(0, m), ?_⟩
      rw [isProperSignedZeroSumBelow_iff, isSignedZeroSum_iff]
      refine ⟨by simp, le_rfl, hlt.le, ?_, ?_⟩
      · intro h0
        have : m = 0 := congrArg Prod.snd h0
        lia
      · intro heq
        have : m = B := congrArg Prod.snd heq
        lia
  · rcases Nat.eq_zero_or_pos B with rfl | hB
    · have hmA : m ∣ A := by
        rw [isSignedZeroSum_iff] at hAB
        exact Int.ofNat_dvd.mp (by simpa using hAB)
      have hle : m ≤ A := Nat.le_of_dvd hA hmA
      rcases hle.eq_or_lt with rfl | hlt
      · exact Or.inr (Or.inl rfl)
      · exfalso
        apply hmin
        refine ⟨(m, 0), ?_⟩
        rw [isProperSignedZeroSumBelow_iff, isSignedZeroSum_iff]
        refine ⟨by simp, hlt.le, le_rfl, ?_, ?_⟩
        · intro h0
          have : m = 0 := congrArg Prod.fst h0
          lia
        · intro heq
          have : m = A := congrArg Prod.fst heq
          lia
    · by_cases h11 : (A, B) = (1, 1)
      · exact Or.inl h11
      · exfalso
        apply hmin
        refine ⟨(1, 1), ?_⟩
        rw [isProperSignedZeroSumBelow_iff, isSignedZeroSum_iff]
        exact ⟨by simp, hA, hB, by simp, Ne.symm h11⟩

/-- Complete characterization of minimal nonzero signed zero-sums modulo $m \ge 3$: a pair $(A, B)$
is a nonzero signed zero-sum modulo $m$ with no proper signed zero-sum below it if and only if
$(A, B) \in \{(1, 1), (m, 0), (0, m)\}$. -/
theorem minimal_isSignedZeroSum_iff {m : ℕ} (hm : 3 ≤ m) (AB : ℕ × ℕ) :
    (IsSignedZeroSum m AB ∧ AB ≠ (0, 0) ∧ ¬∃ ab, IsProperSignedZeroSumBelow m AB ab) ↔
      AB = (1, 1) ∨ AB = (m, 0) ∨ AB = (0, m) := by
  constructor
  · rintro ⟨hAB, hne, hmin⟩
    exact eq_of_minimal_isSignedZeroSum hm hAB hne hmin
  · rintro (rfl | rfl | rfl)
    · refine ⟨by simp, by simp, ?_⟩
      rintro ⟨⟨a, b⟩, hsz, ha, hb, hne0, hne1⟩
      rw [isSignedZeroSum_iff] at hsz
      have hab : a = 1 ∧ b = 0 ∨ a = 0 ∧ b = 1 := by
        have : a ≤ 1 := ha
        have : b ≤ 1 := hb
        rcases le_iff_eq_or_lt.mp ha with rfl | ha0
        · rcases le_iff_eq_or_lt.mp hb with rfl | hb0
          · exact False.elim (hne1 rfl)
          · exact Or.inl ⟨rfl, by lia⟩
        · rcases le_iff_eq_or_lt.mp hb with rfl | hb0
          · exact Or.inr ⟨by lia, rfl⟩
          · exact False.elim (hne0 (Prod.ext (by lia) (by lia)))
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hm1 : m ∣ 1 := Int.ofNat_dvd.mp (by simpa using hsz)
        have := Nat.le_of_dvd zero_lt_one hm1
        lia
      · have hm1 : m ∣ 1 := Int.ofNat_dvd.mp (by simpa using hsz.neg_right)
        have := Nat.le_of_dvd zero_lt_one hm1
        lia
    · refine ⟨by simp, ?_, ?_⟩
      · intro h0
        have : m = 0 := congrArg Prod.fst h0
        lia
      · rintro ⟨⟨a, b⟩, hsz, ha, hb, hne0, hne1⟩
        have hb0 : b = 0 := Nat.eq_zero_of_le_zero hb
        subst hb0
        have ha0 : 0 < a := by
          rcases Nat.eq_zero_or_pos a with rfl | ha'
          · exact False.elim (hne0 rfl)
          · exact ha'
        have hma : m ∣ a := Int.ofNat_dvd.mp (by simpa using hsz)
        have hle : m ≤ a := Nat.le_of_dvd ha0 hma
        have heq : a = m := le_antisymm ha hle
        exact hne1 (Prod.ext heq rfl)
    · refine ⟨by simp, ?_, ?_⟩
      · intro h0
        have : m = 0 := congrArg Prod.snd h0
        lia
      · rintro ⟨⟨a, b⟩, hsz, ha, hb, hne0, hne1⟩
        have ha0 : a = 0 := Nat.eq_zero_of_le_zero ha
        subst ha0
        have hb0 : 0 < b := by
          rcases Nat.eq_zero_or_pos b with rfl | hb'
          · exact False.elim (hne0 rfl)
          · exact hb'
        have hmb : m ∣ b := Int.ofNat_dvd.mp (by simpa using hsz.neg_right)
        have hle : m ≤ b := Nat.le_of_dvd hb0 hmb
        have heq : b = m := le_antisymm hb hle
        exact hne1 (Prod.ext rfl heq)

/-! ### 5. Greedy Subdigit Selection & No-Borrow Criterion -/

private def selectSubdigitsParity : List ℕ → ℕ → ℕ → List ℕ
  | [], _, _ => []
  | [d], a, _ => [min d a]
  | d₀ :: d₁ :: tl, a, b =>
      min d₀ a :: min d₁ b :: selectSubdigitsParity tl (a - min d₀ a) (b - min d₁ b)

private lemma selectSubdigitsParity_getD_le :
    ∀ (L : List ℕ) (a b i : ℕ),
      (selectSubdigitsParity L a b).getD i 0 ≤ L.getD i 0
  | [], _, _, _ => by simp [selectSubdigitsParity]
  | [d], a, _, 0 => by simp [selectSubdigitsParity]
  | [d], a, _, i + 1 => by simp [selectSubdigitsParity]
  | d₀ :: d₁ :: tl, a, b, 0 => by simp [selectSubdigitsParity]
  | d₀ :: d₁ :: tl, a, b, 1 => by simp [selectSubdigitsParity]
  | d₀ :: d₁ :: tl, a, b, i + 2 => by
      simpa [selectSubdigitsParity] using
        selectSubdigitsParity_getD_le tl (a - min d₀ a) (b - min d₁ b) i

private lemma selectSubdigitsParity_length :
    ∀ (L : List ℕ) (a b : ℕ),
      (selectSubdigitsParity L a b).length = L.length
  | [], _, _ => rfl
  | [_], _, _ => rfl
  | _ :: _ :: tl, a, b => by
      simp [selectSubdigitsParity, selectSubdigitsParity_length tl]

private lemma selectSubdigitsParity_mem_lt {p : ℕ} :
    ∀ {L : List ℕ}, (∀ x ∈ L, x < p) → ∀ (a b x : ℕ),
      x ∈ selectSubdigitsParity L a b → x < p
  | [], _, _, _, _, hx => by simp [selectSubdigitsParity] at hx
  | [d], hL, a, _, x, hx => by
      simp only [selectSubdigitsParity, List.mem_singleton] at hx
      subst hx
      exact (min_le_left d a).trans_lt (hL d List.mem_cons_self)
  | d₀ :: d₁ :: tl, hL, a, b, x, hx => by
      simp only [selectSubdigitsParity, List.mem_cons] at hx
      rcases hx with rfl | rfl | htl
      · exact (min_le_left d₀ a).trans_lt (hL d₀ List.mem_cons_self)
      · exact (min_le_left d₁ b).trans_lt (hL d₁ (List.mem_cons_of_mem _ List.mem_cons_self))
      · exact selectSubdigitsParity_mem_lt
          (fun y hy ↦ hL y (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy))) _ _ _ htl

private lemma selectSubdigitsParity_sums :
    ∀ (L : List ℕ) {a b : ℕ},
      a ≤ (∑ i ∈ (Finset.range L.length).filter Even, L.getD i 0) →
      b ≤ (∑ i ∈ (Finset.range L.length).filter Odd, L.getD i 0) →
      (∑ i ∈ (Finset.range (selectSubdigitsParity L a b).length).filter Even,
        (selectSubdigitsParity L a b).getD i 0) = a ∧
      (∑ i ∈ (Finset.range (selectSubdigitsParity L a b).length).filter Odd,
        (selectSubdigitsParity L a b).getD i 0) = b
  | [], a, b, ha, hb => by
      simp only [List.length_nil, Finset.range_zero, Finset.filter_empty, Finset.sum_empty,
        nonpos_iff_eq_zero] at ha hb
      subst ha hb
      simp [selectSubdigitsParity]
  | [d], a, b, ha, hb => by
      rw [list_evenSum_cons] at ha
      rw [list_oddSum_cons] at hb
      simp only [List.length_nil, Finset.range_zero, Finset.filter_empty, Finset.sum_empty,
        add_zero, nonpos_iff_eq_zero] at ha hb
      subst hb
      simp only [selectSubdigitsParity]
      rw [list_evenSum_cons, list_oddSum_cons]
      simp [Nat.min_eq_right ha]
  | d₀ :: d₁ :: tl, a, b, ha, hb => by
      rw [list_evenSum_cons, list_oddSum_cons] at ha
      rw [list_oddSum_cons, list_evenSum_cons] at hb
      have ha' : a - min d₀ a ≤ ∑ i ∈ (Finset.range tl.length).filter Even, tl.getD i 0 := by lia
      have hb' : b - min d₁ b ≤ ∑ i ∈ (Finset.range tl.length).filter Odd, tl.getD i 0 := by lia
      have ⟨iha, ihb⟩ := selectSubdigitsParity_sums tl ha' hb'
      simp only [selectSubdigitsParity]
      rw [list_evenSum_cons, list_oddSum_cons, list_oddSum_cons, list_evenSum_cons, iha, ihb]
      constructor <;> lia

private lemma getD_digits_ofDigits_eq {p : ℕ} (hp : 2 ≤ p) {M : List ℕ} (hM : ∀ x ∈ M, x < p)
    (i : ℕ) :
    (Nat.digits p (Nat.ofDigits p M)).getD i 0 = M.getD i 0 := by
  have hp0 : 0 < p := by lia
  rw [Nat.getD_digits _ i hp, Nat.ofDigits_div_pow_eq_ofDigits_drop i hp0 M hM,
    Nat.ofDigits_mod_eq_head!]
  cases hdrop : M.drop i with
  | nil =>
    have hlen : M.length ≤ i := List.drop_eq_nil_iff.mp hdrop
    rw [List.getD_eq_default _ _ hlen]
    simp
  | cons x xs =>
    have hx : x ∈ M := List.mem_of_mem_drop (hdrop ▸ List.mem_cons_self)
    have hxlt : x < p := hM x hx
    have hget : M.getD i 0 = x := by
      rw [List.getD_eq_getElem?_getD, ← List.head?_drop, hdrop]
      rfl
    rw [hget]
    simp [Nat.mod_eq_of_lt hxlt]

/-- Given $p \ge 2$ and target totals $a \le E_p(N)$ and $b \le O_p(N)$, there exists an integer
$k \le N$ whose base-$p$ digits are positionwise bounded by those of $N$ and satisfy
$E_p(k) = a$ and $O_p(k) = b$. -/
lemma exists_subdigits_parity_sums_eq {p N a b : ℕ} (hp : 2 ≤ p)
    (ha : a ≤ evenDigitSum p N) (hb : b ≤ oddDigitSum p N) :
    ∃ k ≤ N, (∀ i, (Nat.digits p k).getD i 0 ≤ (Nat.digits p N).getD i 0) ∧
      evenDigitSum p k = a ∧ oddDigitSum p k = b := by
  let L := Nat.digits p N
  let M := selectSubdigitsParity L a b
  have hLlt : ∀ x ∈ L, x < p := fun _ hx ↦ Nat.digits_lt_base hp hx
  have hMlt : ∀ x ∈ M, x < p := selectSubdigitsParity_mem_lt hLlt a b
  let k := Nat.ofDigits p M
  have hkget : ∀ i, (Nat.digits p k).getD i 0 = M.getD i 0 := getD_digits_ofDigits_eq hp hMlt
  have hkle_dig : ∀ i, (Nat.digits p k).getD i 0 ≤ (Nat.digits p N).getD i 0 := by
    intro i
    rw [hkget i]
    exact selectSubdigitsParity_getD_le L a b i
  have hkN : k ≤ N := (le_and_borrowCount_eq_zero_of_digits_le hp hkle_dig).1
  have hklen : (Nat.digits p k).length ≤ M.length := by
    rw [Nat.digits_length_le_iff hp]
    exact Nat.ofDigits_lt_base_pow_length hp hMlt
  have ⟨hMa, hMb⟩ := selectSubdigitsParity_sums L ha hb
  refine ⟨k, hkN, hkle_dig, ?_, ?_⟩
  · rw [evenDigitSum_eq_sum_range hklen, ← hMa]
    exact Finset.sum_congr rfl fun i _ ↦ hkget i
  · rw [oddDigitSum_eq_sum_range hklen, ← hMb]
    exact Finset.sum_congr rfl fun i _ ↦ hkget i

/-- Given $p \ge 2$ and a target total $s \le \sum_i d_i(N)$, there exists an integer $k \le N$
whose base-$p$ digits are positionwise bounded by those of $N$ and sum to $s$. -/
lemma exists_subdigits_sum_eq {p N s : ℕ} (hp : 2 ≤ p) (hs : s ≤ (Nat.digits p N).sum) :
    ∃ k ≤ N, (∀ i, (Nat.digits p k).getD i 0 ≤ (Nat.digits p N).getD i 0) ∧
      (Nat.digits p k).sum = s := by
  rw [← evenDigitSum_add_oddDigitSum p N] at hs
  let a := min s (evenDigitSum p N)
  let b := s - a
  have ha : a ≤ evenDigitSum p N := min_le_right _ _
  have hb : b ≤ oddDigitSum p N := by lia
  obtain ⟨k, hkN, hdig, hev, hodd⟩ := exists_subdigits_parity_sums_eq hp ha hb
  refine ⟨k, hkN, hdig, ?_⟩
  rw [← evenDigitSum_add_oddDigitSum p k, hev, hodd]
  lia

private lemma digitSums_le_of_digits_le {p N k : ℕ}
    (h : ∀ i, (Nat.digits p k).getD i 0 ≤ (Nat.digits p N).getD i 0) :
    evenDigitSum p k ≤ evenDigitSum p N ∧ oddDigitSum p k ≤ oddDigitSum p N := by
  let B := max (Nat.digits p k).length (Nat.digits p N).length
  rw [evenDigitSum_eq_sum_range (le_max_left _ _ : (Nat.digits p k).length ≤ B),
    evenDigitSum_eq_sum_range (le_max_right _ _ : (Nat.digits p N).length ≤ B),
    oddDigitSum_eq_sum_range (le_max_left _ _ : (Nat.digits p k).length ≤ B),
    oddDigitSum_eq_sum_range (le_max_right _ _ : (Nat.digits p N).length ≤ B)]
  exact ⟨Finset.sum_le_sum fun i _ ↦ h i, Finset.sum_le_sum fun i _ ↦ h i⟩

private lemma eq_of_digits_le_and_sum_eq {p N k : ℕ} (hp : 2 ≤ p)
    (h : ∀ i, (Nat.digits p k).getD i 0 ≤ (Nat.digits p N).getD i 0)
    (hsum : (Nat.digits p k).sum = (Nat.digits p N).sum) :
    k = N := by
  let B := max (Nat.digits p k).length (Nat.digits p N).length
  have hsum_eq : ∀ x : ℕ, (Nat.digits p x).length ≤ B →
      (Nat.digits p x).sum = ∑ i ∈ Finset.range B, (Nat.digits p x).getD i 0 := by
    intro x hx
    rw [← evenDigitSum_add_oddDigitSum p x, evenDigitSum_eq_sum_range hx,
      oddDigitSum_eq_sum_range hx]
    have hunion : (Finset.range B).filter Even ∪ (Finset.range B).filter Odd = Finset.range B := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
      exact ⟨fun h ↦ h.elim And.left And.left, fun hi ↦
        (Nat.even_or_odd i).imp (fun he ↦ ⟨hi, he⟩) (fun ho ↦ ⟨hi, ho⟩)⟩
    have hdisj : Disjoint ((Finset.range B).filter Even) ((Finset.range B).filter Odd) := by
      rw [Finset.disjoint_filter]
      intro i _ he ho
      exact (Nat.not_odd_iff_even.mpr he) ho
    rw [← Finset.sum_union hdisj, hunion]
  rw [hsum_eq k (le_max_left _ _), hsum_eq N (le_max_right _ _)] at hsum
  have hall_eq : ∀ i ∈ Finset.range B, (Nat.digits p k).getD i 0 = (Nat.digits p N).getD i 0 :=
    (Finset.sum_eq_sum_iff_of_le fun i _ ↦ h i).mp hsum
  have hall : ∀ i, (Nat.digits p k).getD i 0 = (Nat.digits p N).getD i 0 := by
    intro i
    by_cases hi : i < B
    · exact hall_eq i (Finset.mem_range.mpr hi)
    · have hge : B ≤ i := Nat.not_lt.mp hi
      rw [List.getD_eq_default _ _ ((le_max_left _ _).trans hge),
        List.getD_eq_default _ _ ((le_max_right _ _).trans hge)]
  have hle1 : k ≤ N := (le_and_borrowCount_eq_zero_of_digits_le hp h).1
  have hle2 : N ≤ k :=
    (le_and_borrowCount_eq_zero_of_digits_le hp fun i ↦ (hall i).symm.le).1
  exact le_antisymm hle1 hle2

/-- No-borrow criterion: for $m \ge 3$, $m < N$, and prime $p \equiv -1 \pmod m$, the restricted
binomial greatest common divisor $G(N; m)$ has $p$-adic valuation $0$ if and only if there exists a
proper signed zero-sum modulo $m$ below $(E_p(N), O_p(N))$. -/
theorem padicValNat_restrictedBinomGcd_eq_zero_iff {m N p : ℕ} (hm : 3 ≤ m)
    (hlt : m < N) (hp : p.Prime) (hpm : (p : ℤ) ≡ -1 [ZMOD m]) :
    padicValNat p (restrictedBinomGcd N m) = 0 ↔
      ∃ ab, IsProperSignedZeroSumBelow m (evenDigitSum p N, oddDigitSum p N) ab := by
  have hm0 : 0 < m := by lia
  constructor
  · intro hv0
    by_contra hnone
    have hlow : ∀ k, 0 < k → k < N → m ∣ k → 1 ≤ padicValNat p (N.choose k) := by
      intro k hk0 hkN hmk
      by_contra hlt1
      have hval0 : padicValNat p (N.choose k) = 0 := by lia
      have hdig := (padicValNat_choose_eq_zero_iff_digits_le hp hkN.le).mp hval0
      have ⟨hev_le, hodd_le⟩ := digitSums_le_of_digits_le hdig
      have hsz : IsSignedZeroSum m (evenDigitSum p k, oddDigitSum p k) :=
        (dvd_iff_isSignedZeroSum_digitSums hpm).mp hmk
      apply hnone
      refine ⟨(evenDigitSum p k, oddDigitSum p k), hsz, hev_le, hodd_le, ?_, ?_⟩
      · intro h00
        have hev0 : evenDigitSum p k = 0 := congrArg Prod.fst h00
        have hodd0 : oddDigitSum p k = 0 := congrArg Prod.snd h00
        have hsum0 : (Nat.digits p k).sum = 0 := by
          rw [← evenDigitSum_add_oddDigitSum p k, hev0, hodd0]
        have hk_eq0 : k = 0 := by
          have hall0 : ∀ d ∈ Nat.digits p k, d = 0 := List.sum_eq_zero_iff.mp hsum0
          by_contra hkne0
          exact Nat.getLast_digit_ne_zero p hkne0
            (hall0 _ (List.getLast_mem (Nat.digits_ne_nil_iff_ne_zero.mpr hkne0)))
        exact hk0.ne' hk_eq0
      · intro heqN
        have hevN : evenDigitSum p k = evenDigitSum p N := congrArg Prod.fst heqN
        have hoddN : oddDigitSum p k = oddDigitSum p N := congrArg Prod.snd heqN
        have hsumN : (Nat.digits p k).sum = (Nat.digits p N).sum := by
          rw [← evenDigitSum_add_oddDigitSum p k, ← evenDigitSum_add_oddDigitSum p N, hevN, hoddN]
        exact hkN.ne (eq_of_digits_le_and_sum_eq hp.two_le hdig hsumN)
    have hge1 : 1 ≤ padicValNat p (restrictedBinomGcd N m) :=
      (le_padicValNat_restrictedBinomGcd_iff hp hm0 hlt).mpr hlow
    lia
  · rintro ⟨⟨a, b⟩, hsz, ha, hb, hne0, hneN⟩
    obtain ⟨k, hkN_le, hdig, hev, hodd⟩ := exists_subdigits_parity_sums_eq hp.two_le ha hb
    have hmk : m ∣ k := by
      rw [dvd_iff_isSignedZeroSum_digitSums hpm, hev, hodd]
      exact hsz
    have hk0 : 0 < k := by
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · exfalso
        exact hne0 (Prod.ext (hev.symm.trans (evenDigitSum_zero p))
          (hodd.symm.trans (oddDigitSum_zero p)))
      · exact hkpos
    have hkN : k < N := by
      rcases hkN_le.eq_or_lt with rfl | hklt
      · exfalso
        exact hneN (Prod.ext hev.symm hodd.symm)
      · exact hklt
    have hval0 : padicValNat p (N.choose k) = 0 :=
      (padicValNat_choose_eq_zero_iff_digits_le hp hkN.le).mpr hdig
    have hle : padicValNat p (restrictedBinomGcd N m) ≤ padicValNat p (N.choose k) :=
      (le_padicValNat_restrictedBinomGcd_iff hp hm0 hlt).mp le_rfl k hk0 hkN hmk
    lia

/-- When no proper signed zero-sum modulo $m$ exists below $(E_p(N), O_p(N))$, every admissible
interior binomial coefficient $\binom{N}{k}$ with $0 < k < N$ and $m \mid k$ has $p$-adic
valuation at least $1$. -/
lemma one_le_padicValNat_choose_of_not_exists_proper {m N p k : ℕ} (hm : 3 ≤ m)
    (hlt : m < N) (hp : p.Prime) (hpm : (p : ℤ) ≡ -1 [ZMOD m])
    (hmin : ¬∃ ab, IsProperSignedZeroSumBelow m (evenDigitSum p N, oddDigitSum p N) ab)
    (hk0 : 0 < k) (hkN : k < N) (hmk : m ∣ k) :
    1 ≤ padicValNat p (N.choose k) := by
  have hm0 : 0 < m := by lia
  have hnez : padicValNat p (restrictedBinomGcd N m) ≠ 0 := by
    intro h0
    exact hmin ((padicValNat_restrictedBinomGcd_eq_zero_iff hm hlt hp hpm).mp h0)
  have hge1 : 1 ≤ padicValNat p (restrictedBinomGcd N m) := Nat.pos_of_ne_zero hnez
  exact (le_padicValNat_restrictedBinomGcd_iff hp hm0 hlt).mp hge1 k hk0 hkN hmk

end Papers.arxiv_2609_37754
