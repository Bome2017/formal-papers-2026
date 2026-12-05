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

public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.Order.Interval.Finset.Nat

import PaperLib.NumberTheory.BernoulliPolynomial.ToddDenominator
import Mathlib.Tactic.Ring

/-!
# Von Staudt–Clausen Residue Bounds and Fermat-Tower Elimination

This module formalizes the number-theoretic elimination stage in John M. Campbell's solution to
the Büyükaşık–Göral–Sertbaş totient divisibility problem (`arXiv:2606.01633`), proved in Lean with
standard axioms. Starting from the integrality condition
$2 \frac{k!}{h!} B_h \in \mathbb{Z}$ for all even $h \in [2, k - 1]$ when $k > 1$ is odd, we apply
the von Staudt–Clausen theorem to deduce the strict prime-residue inequality
$k \bmod p < k \bmod (p - 1)$ for every odd prime $p \le k$, reduce $k$ to the Fermat power-tower
form $k = 2^{2^\lambda} - 1$ ($\lambda \ge 1$) via cyclotomic divisibility, and eliminate all
exponents $\lambda \ge 3$ using the odd primes $p = 7, 11, 29$ to conclude $k \in \{3, 15\}$.

## Main declarations

- `Papers.arxiv_2606_01633.exists_mem_Icc_prime_dvd_of_factorial_bernoulli_int`: von
  Staudt–Clausen prime divisibility in $\{h + 1, \dots, k\}$ from
  $2 \frac{k!}{h!} B_h \in \mathbb{Z}$.
- `Papers.arxiv_2606_01633.one_le_mod_sub_one_and_le_sub_two`,
  `Papers.arxiv_2606_01633.mod_lt_mod_sub_one_of_factorial_bernoulli_int`: residue bounds
  $1 \le k \bmod (p - 1) \le p - 2$ and strict inequality $k \bmod p < k \bmod (p - 1)$ for odd
  primes $p \le k$.
- `Papers.arxiv_2606_01633.not_odd_prime_dvd_add_one`,
  `Papers.arxiv_2606_01633.exists_pow_two_eq_add_one`,
  `Papers.arxiv_2606_01633.three_dvd_of_mod_lt`,
  `Papers.arxiv_2606_01633.even_exponent_of_pow_two_eq_add_one`,
  `Papers.arxiv_2606_01633.pow_add_one_dvd_pow_mul_add_one_of_odd`,
  `Papers.arxiv_2606_01633.pow_two_pow_add_one_dvd`,
  `Papers.arxiv_2606_01633.exists_fermat_tower_eq`: reduction of $k + 1$ to $2^a$ with $a$ even
  and cyclotomic elimination of odd factors of $a$, yielding $k = 2^{2^\lambda} - 1$.
- `Papers.arxiv_2606_01633.fermat_tower_mod_six_and_seven_of_odd`,
  `Papers.arxiv_2606_01633.fermat_tower_mod_ten_and_eleven_of_dvd_four`,
  `Papers.arxiv_2606_01633.fermat_tower_mod_twentyeight_and_twentynine_of_mod_four_eq_two`:
  periodic modular evaluations of $2^{2^\lambda} - 1$ modulo $(6, 7)$, $(10, 11)$, and $(28, 29)$.
- `Papers.arxiv_2606_01633.eq_three_or_eq_fifteen_of_mod_lt`,
  `Papers.arxiv_2606_01633.eq_three_or_eq_fifteen_of_factorial_bernoulli_int`: elimination of
  $\lambda \ge 3$, proving $k = 3 \vee k = 15$.
- `Papers.arxiv_2606_01633.mod_lt_mod_sub_one_fifteen`,
  `Papers.arxiv_2606_01633.factorial_bernoulli_int_fifteen`: intended-domain non-vacuity
  witnesses confirming that $k = 15$ satisfies both the residue-comparison hypothesis and the
  Bernoulli factorial integrality hypothesis.

## Source correspondence

- `PhiSolutionV167.tex`, Section 2 (second half of the proof of
  Theorem 1, lines 346–486):
  - `\eqref{2fracBinZ}`–`\eqref{displayinterval}` (lines 346–363):
    `exists_mem_Icc_prime_dvd_of_factorial_bernoulli_int`.
  - `\eqref{usewithq}`–`\eqref{comparepmod}` (lines 365–403):
    `one_le_mod_sub_one_and_le_sub_two`, `mod_lt_mod_sub_one_of_factorial_bernoulli_int`.
  - `\eqref{fromcyclotomic}`–`\eqref{kpowertower}` (lines 405–461):
    `not_odd_prime_dvd_add_one`, `exists_pow_two_eq_add_one`, `three_dvd_of_mod_lt`,
    `even_exponent_of_pow_two_eq_add_one`, `pow_add_one_dvd_pow_mul_add_one_of_odd`,
    `pow_two_pow_add_one_dvd`, `exists_fermat_tower_eq`.
  - Modular elimination of $\lambda \ge 3$ via $p = 7, 11, 29$ (lines 463–485):
    `fermat_tower_mod_six_and_seven_of_odd`,
    `fermat_tower_mod_ten_and_eleven_of_dvd_four`,
    `fermat_tower_mod_twentyeight_and_twentynine_of_mod_four_eq_two`,
    `eq_three_or_eq_fifteen_of_mod_lt`,
    `eq_three_or_eq_fifteen_of_factorial_bernoulli_int`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_01633

/-! ### Auxiliary factorial, prime-power, and modular periodicity lemmas -/

private lemma factorial_mul_prod_Icc {h k : ℕ} (hle : h ≤ k) :
    h.factorial * ∏ m ∈ Finset.Icc (h + 1) k, m = k.factorial := by
  induction k, hle using Nat.le_induction with
  | base => simp
  | succ n hhn ih =>
    rw [Finset.prod_Icc_succ_top (Nat.succ_le_succ hhn), ← mul_assoc, ih, Nat.factorial_succ,
      mul_comm]

private lemma cast_factorial_div_eq_prod_Icc {h k : ℕ} (hle : h ≤ k) :
    (k.factorial : ℚ) / (h.factorial : ℚ) = ((∏ m ∈ Finset.Icc (h + 1) k, m : ℕ) : ℚ) := by
  have hnz : (h.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero h)
  rw [div_eq_iff hnz, mul_comm, ← Nat.cast_mul, factorial_mul_prod_Icc hle]

private lemma odd_prime_three_le {p : ℕ} (hp : p.Prime) (hp_odd : Odd p) : 3 ≤ p := by
  have hp2 : 2 ≤ p := hp.two_le
  obtain ⟨m, rfl⟩ := hp_odd
  omega

private lemma eq_two_pow_of_prime_dvd_eq_two :
    ∀ m : ℕ, 0 < m → (∀ q : ℕ, q.Prime → q ∣ m → q = 2) → ∃ a : ℕ, m = 2 ^ a := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm hprim
    rcases Decidable.eq_or_ne m 1 with rfl | hm1
    · exact ⟨0, rfl⟩
    · have h2le : 2 ≤ m := by omega
      have hqP : m.minFac.Prime := Nat.minFac_prime hm1
      have hqdvd : m.minFac ∣ m := Nat.minFac_dvd m
      have hq2 : m.minFac = 2 := hprim m.minFac hqP hqdvd
      rw [hq2] at hqdvd
      obtain ⟨m', rfl⟩ := hqdvd
      have hm'pos : 0 < m' := by omega
      have hm'lt : m' < 2 * m' := by omega
      obtain ⟨b, rfl⟩ := ih m' hm'lt hm'pos fun q hq hm'q ↦
        hprim q hq (dvd_trans hm'q (dvd_mul_left m' 2))
      exact ⟨b + 1, by rw [pow_succ']⟩

private lemma exists_two_pow_mul_odd :
    ∀ a : ℕ, 0 < a → ∃ t u : ℕ, a = 2 ^ t * u ∧ Odd u := by
  intro a
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    intro ha
    rcases Nat.even_or_odd a with ⟨a', rfl⟩ | hodd
    · have ha'pos : 0 < a' := by omega
      have ha'lt : a' < a' + a' := by omega
      obtain ⟨t, u, rfl, hu⟩ := ih a' ha'lt ha'pos
      exact ⟨t + 1, u, by ring, hu⟩
    · exact ⟨0, a, by simp, hodd⟩

private lemma pow_add_mul_mod_eq {a m r d : ℕ} (hper : a ^ (r + d) % m = a ^ r % m) (q : ℕ) :
    a ^ (r + d * q) % m = a ^ r % m := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hexp : r + d * (q + 1) = (r + d) + d * q := by ring
    rw [hexp, pow_add, Nat.mul_mod, hper, ← Nat.mul_mod, ← pow_add, ih]

private lemma pow_mod_of_pow_add_eq {a m r d n : ℕ} (hr : r ≤ n)
    (hper : a ^ (r + d) % m = a ^ r % m) :
    a ^ n % m = a ^ (r + (n - r) % d) % m := by
  have hn : n = (r + d * ((n - r) / d)) + (n - r) % d := by
    have hdiv := Nat.div_add_mod (n - r) d
    omega
  conv_lhs => rw [hn]
  rw [pow_add, Nat.mul_mod, pow_add_mul_mod_eq hper, ← Nat.mul_mod, ← pow_add]

private lemma sub_one_mod_of_mod_eq {n m r : ℕ} (hr : 1 ≤ r) (hm : n % m = r) :
    (n - 1) % m = r - 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · simp only [Nat.mod_zero] at hm ⊢
    omega
  · have hlt : r < m := hm ▸ Nat.mod_lt n hmpos
    have hn : n - 1 = m * (n / m) + (r - 1) := by
      have hdiv := Nat.div_add_mod n m
      omega
    rw [hn, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

/-! ### Von Staudt–Clausen prime-interval divisibility -/

/-- If $k > 1$, $h \in [2, k - 1]$ is even, $p$ is an odd prime with $(p - 1) \mid h$, and
$2 \frac{k!}{h!} B_h$ is an integer, then $p$ divides at least one integer in the interval
$\{h + 1, h + 2, \dots, k\}$. -/
theorem exists_mem_Icc_prime_dvd_of_factorial_bernoulli_int
    {k h p : ℕ} (hh_even : Even h) (hh_lo : 2 ≤ h) (hh_hi : h ≤ k - 1) (hk : 1 < k)
    (hp : p.Prime) (hp_odd : Odd p) (hph : p - 1 ∣ h)
    (hB : 2 * ((k.factorial : ℚ) / (h.factorial : ℚ)) * bernoulli h ∈
      Set.range (Int.cast : ℤ → ℚ)) :
    ∃ m ∈ Finset.Icc (h + 1) k, p ∣ m := by
  have hhk : h + 1 ≤ k := (Nat.le_sub_iff_add_le (Nat.one_le_of_lt hk)).mp hh_hi
  obtain ⟨j, hj⟩ := hh_even
  have hj2 : h = 2 * j := by omega
  have hj_lo : 1 ≤ j := by omega
  have hp_den : p ∣ (bernoulli h).den := by
    rw [hj2] at hph ⊢
    exact (Bernoulli.prime_dvd_den_bernoulli_two_mul_iff hp hj_lo).mpr hph
  let P : ℕ := ∏ m ∈ Finset.Icc (h + 1) k, m
  rw [cast_factorial_div_eq_prod_Icc (Nat.le_of_succ_le hhk)] at hB
  obtain ⟨z, hz⟩ := hB
  have hmul : (z : ℚ) * ((bernoulli h).den : ℚ) =
      ((2 * P : ℕ) : ℚ) * ((bernoulli h).num : ℚ) := by
    calc
      (z : ℚ) * ((bernoulli h).den : ℚ) =
          (2 * (P : ℚ) * bernoulli h) * ((bernoulli h).den : ℚ) := by rw [hz]
      _ = ((2 * P : ℕ) : ℚ) * (bernoulli h * ((bernoulli h).den : ℚ)) := by
          push_cast; ring
      _ = ((2 * P : ℕ) : ℚ) * ((bernoulli h).num : ℚ) := by rw [Rat.mul_den_eq_num]
  have hint : z * ((bernoulli h).den : ℤ) = ((2 * P : ℕ) : ℤ) * (bernoulli h).num := by
    exact_mod_cast hmul
  have hnat : z.natAbs * (bernoulli h).den = (2 * P) * (bernoulli h).num.natAbs := by
    have h := congr_arg Int.natAbs hint
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using h
  have hdvd_all : p ∣ (2 * P) * (bernoulli h).num.natAbs :=
    dvd_trans hp_den ⟨z.natAbs, by rw [← hnat, mul_comm]⟩
  have hnot_num : ¬ p ∣ (bernoulli h).num.natAbs := fun hp_num ↦
    Nat.not_coprime_of_dvd_of_dvd hp.one_lt hp_num hp_den (bernoulli h).reduced
  have hdvd_2P : p ∣ 2 * P := (hp.dvd_mul.mp hdvd_all).resolve_right hnot_num
  have hnot_two : ¬ p ∣ 2 := by
    have hp3 : 3 ≤ p := odd_prime_three_le hp hp_odd
    intro hp2
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hp2
    omega
  have hdvd_P : p ∣ P := (hp.dvd_mul.mp hdvd_2P).resolve_left hnot_two
  exact hp.prime.exists_mem_finset_dvd hdvd_P

/-! ### Prime residue bounds and strict residue comparison -/

/-- For every odd natural number $k$ and every odd prime $p$, the least nonnegative residue of $k$
modulo $p - 1$ satisfies $1 \le k \bmod (p - 1) \le p - 2$. -/
theorem one_le_mod_sub_one_and_le_sub_two {k p : ℕ} (hk_odd : Odd k) (hp : p.Prime)
    (hp_odd : Odd p) :
    1 ≤ k % (p - 1) ∧ k % (p - 1) ≤ p - 2 := by
  have hp3 : 3 ≤ p := odd_prime_three_le hp hp_odd
  have hlt : k % (p - 1) < p - 1 := Nat.mod_lt k (by omega)
  refine ⟨?_, by omega⟩
  by_contra hlt1
  have h0 : k % (p - 1) = 0 := by omega
  have hdvd : p - 1 ∣ k := Nat.dvd_of_mod_eq_zero h0
  obtain ⟨m, rfl⟩ := hp_odd
  obtain ⟨n, rfl⟩ := hk_odd
  have h2dvd : 2 ∣ 2 * n + 1 := dvd_trans ⟨m, by omega⟩ hdvd
  omega

/-- If $k > 1$ is odd and $2 \frac{k!}{h!} B_h \in \mathbb{Z}$ for every even $h \in [2, k - 1]$,
then every odd prime $p \le k$ satisfies the strict residue inequality
$k \bmod p < k \bmod (p - 1)$. -/
theorem mod_lt_mod_sub_one_of_factorial_bernoulli_int {k : ℕ} (hk : 1 < k) (hk_odd : Odd k)
    (hB : ∀ h : ℕ, Even h → 2 ≤ h → h ≤ k - 1 →
      2 * ((k.factorial : ℚ) / (h.factorial : ℚ)) * bernoulli h ∈
        Set.range (Int.cast : ℤ → ℚ))
    {p : ℕ} (hp : p.Prime) (hp_odd : Odd p) (hpk : p ≤ k) :
    k % p < k % (p - 1) := by
  have hp3 : 3 ≤ p := odd_prime_three_le hp hp_odd
  obtain ⟨hρ_lo, hρ_hi⟩ := one_le_mod_sub_one_and_le_sub_two hk_odd hp hp_odd
  let ρ : ℕ := k % (p - 1)
  let h : ℕ := k - ρ
  have hρ_le_k : ρ ≤ k := Nat.mod_le k (p - 1)
  have hh_lo : 2 ≤ h := by omega
  have hh_hi : h ≤ k - 1 := by omega
  have hph : p - 1 ∣ h := by
    refine ⟨k / (p - 1), ?_⟩
    have hdiv := Nat.div_add_mod k (p - 1)
    change k - k % (p - 1) = (p - 1) * (k / (p - 1))
    omega
  have hh_even : Even h := by
    obtain ⟨u, hp_eq⟩ := hp_odd
    obtain ⟨c, hc⟩ := hph
    refine ⟨u * c, ?_⟩
    have hp1 : p - 1 = 2 * u := by omega
    rw [hc, hp1]
    ring
  obtain ⟨m, hmIcc, hpm⟩ := exists_mem_Icc_prime_dvd_of_factorial_bernoulli_int
    hh_even hh_lo hh_hi hk hp hp_odd hph (hB h hh_even hh_lo hh_hi)
  obtain ⟨hm_lo, hm_hi⟩ := Finset.mem_Icc.mp hmIcc
  obtain ⟨c, rfl⟩ := hpm
  have hdiv_p := Nat.div_add_mod k p
  have hr_lt : k % p < p := Nat.mod_lt k hp.pos
  have hc_lt : c < k / p + 1 := by
    apply (Nat.mul_lt_mul_left hp.pos).mp
    rw [mul_add, mul_one]
    omega
  have hpc_le : p * c ≤ p * (k / p) := Nat.mul_le_mul_left p (Nat.lt_succ_iff.mp hc_lt)
  have hk_sub : k - ρ + 1 ≤ k - k % p := by omega
  change k % p < ρ
  omega

/-! ### Power-of-two and cyclotomic Fermat-tower reduction -/

/-- If $k$ is odd and $k \bmod p < k \bmod (p - 1)$ holds for every odd prime $p \le k$, then no
odd prime divides $k + 1$. -/
theorem not_odd_prime_dvd_add_one {k : ℕ} (hk_odd : Odd k)
    (hmod : ∀ p : ℕ, p.Prime → Odd p → p ≤ k → k % p < k % (p - 1)) :
    ∀ q : ℕ, q.Prime → Odd q → ¬ q ∣ k + 1 := by
  intro q hq hq_odd hqdvd
  have hq3 : 3 ≤ q := odd_prime_three_le hq hq_odd
  have hq_le_succ : q ≤ k + 1 := Nat.le_of_dvd (Nat.succ_pos k) hqdvd
  have hq_ne_succ : q ≠ k + 1 := by
    obtain ⟨m, rfl⟩ := hk_odd
    obtain ⟨n, hn⟩ := hq_odd
    omega
  have hqk : q ≤ k := by omega
  obtain ⟨c, hc⟩ := hqdvd
  have hc_pos : 1 ≤ c := by
    rcases Nat.eq_zero_or_pos c with rfl | hpos
    · omega
    · exact hpos
  have hk_eq : k = q * (c - 1) + (q - 1) := by
    have hmul : q * c = q * (c - 1) + q := by
      conv_lhs => rw [show c = (c - 1) + 1 by omega]
      ring
    omega
  have hk_mod_q : k % q = q - 1 := by
    rw [hk_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hlt := hmod q hq hq_odd hqk
  have hhi := (one_le_mod_sub_one_and_le_sub_two hk_odd hq hq_odd).2
  omega

/-- If $k > 1$ is odd and $k \bmod p < k \bmod (p - 1)$ holds for every odd prime $p \le k$, then
$k + 1 = 2^a$ for some integer $a \ge 2$. -/
theorem exists_pow_two_eq_add_one {k : ℕ} (hk : 1 < k) (hk_odd : Odd k)
    (hmod : ∀ p : ℕ, p.Prime → Odd p → p ≤ k → k % p < k % (p - 1)) :
    ∃ a : ℕ, 2 ≤ a ∧ k + 1 = 2 ^ a := by
  obtain ⟨a, ha⟩ := eq_two_pow_of_prime_dvd_eq_two (k + 1) (Nat.succ_pos k) fun q hq hqdvd ↦ by
    rcases hq.eq_two_or_odd' with rfl | hq_odd
    · rfl
    · exact False.elim (not_odd_prime_dvd_add_one hk_odd hmod q hq hq_odd hqdvd)
  refine ⟨a, ?_, ha⟩
  by_contra hlt2
  have ha_cases : a = 0 ∨ a = 1 := by omega
  rcases ha_cases with rfl | rfl <;> omega

/-- If $k > 1$ is odd and $k \bmod p < k \bmod (p - 1)$ holds for every odd prime $p \le k$, then
$3 \mid k$. -/
theorem three_dvd_of_mod_lt {k : ℕ} (hk : 1 < k) (hk_odd : Odd k)
    (hmod : ∀ p : ℕ, p.Prime → Odd p → p ≤ k → k % p < k % (p - 1)) :
    3 ∣ k := by
  have h3k : 3 ≤ k := by
    obtain ⟨m, rfl⟩ := hk_odd
    omega
  have hlt : k % 3 < k % 2 := hmod 3 Nat.prime_three (by decide) h3k
  have hk2 : k % 2 = 1 := Nat.odd_iff.mp hk_odd
  exact Nat.dvd_of_mod_eq_zero (by omega)

/-- If $k > 1$ is odd, $k \bmod p < k \bmod (p - 1)$ holds for every odd prime $p \le k$, and
$k + 1 = 2^a$, then the exponent $a$ is even. -/
theorem even_exponent_of_pow_two_eq_add_one {k a : ℕ} (hk : 1 < k) (hk_odd : Odd k)
    (hmod : ∀ p : ℕ, p.Prime → Odd p → p ≤ k → k % p < k % (p - 1)) (ha : k + 1 = 2 ^ a) :
    Even a := by
  have h3k : 3 ∣ k := three_dvd_of_mod_lt hk hk_odd hmod
  have hmod3 : 2 ^ a % 3 = 1 := by
    obtain ⟨m, rfl⟩ := h3k
    rw [← ha]
    omega
  rcases Nat.even_or_odd a with heven | ⟨m, rfl⟩
  · exact heven
  · have hodd_mod : 2 ^ (2 * m + 1) % 3 = 2 := by
      have hper : (2 : ℕ) ^ (0 + 2) % 3 = 2 ^ 0 % 3 := by decide
      rw [pow_mod_of_pow_add_eq (Nat.zero_le _) hper]
      have hm : (2 * m + 1 - 0) % 2 = 1 := by omega
      rw [hm]
      decide
    rw [hodd_mod] at hmod3
    omega

/-- For every natural number $x$ and every odd natural number $u$, $x + 1$ divides $x^u + 1$. -/
theorem pow_add_one_dvd_pow_mul_add_one_of_odd (x u : ℕ) (hu : Odd u) :
    (x + 1) ∣ (x ^ u + 1) := by
  obtain ⟨m, rfl⟩ := hu
  rw [← Int.natCast_dvd_natCast]
  push_cast
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep : (x : ℤ) ^ (2 * (m + 1) + 1) + 1 =
        (x : ℤ) ^ 2 * ((x : ℤ) ^ (2 * m + 1) + 1) - ((x : ℤ) + 1) * ((x : ℤ) - 1) := by ring
    rw [hstep]
    exact dvd_sub (dvd_mul_of_dvd_right ih _) (dvd_mul_right _ _)

/-- For every natural number $t$ and every odd natural number $u$, the Fermat number $2^{2^t} + 1$
divides $2^{2^t u} + 1$. -/
theorem pow_two_pow_add_one_dvd (t u : ℕ) (hu : Odd u) :
    (2 ^ (2 ^ t) + 1) ∣ (2 ^ (2 ^ t * u) + 1) := by
  rw [pow_mul]
  exact pow_add_one_dvd_pow_mul_add_one_of_odd (2 ^ (2 ^ t)) u hu

/-- If $k > 1$ is odd and $k \bmod p < k \bmod (p - 1)$ holds for every odd prime $p \le k$, then
$k = 2^{2^\lambda} - 1$ for some integer $\lambda \ge 1$. -/
theorem exists_fermat_tower_eq {k : ℕ} (hk : 1 < k) (hk_odd : Odd k)
    (hmod : ∀ p : ℕ, p.Prime → Odd p → p ≤ k → k % p < k % (p - 1)) :
    ∃ lam : ℕ, 1 ≤ lam ∧ k = 2 ^ (2 ^ lam) - 1 := by
  obtain ⟨a, ha2, ha⟩ := exists_pow_two_eq_add_one hk hk_odd hmod
  have ha_even : Even a := even_exponent_of_pow_two_eq_add_one hk hk_odd hmod ha
  obtain ⟨lam, u, hau, hu_odd⟩ := exists_two_pow_mul_odd a (by omega)
  have hlam1 : 1 ≤ lam := by
    rcases Nat.eq_zero_or_pos lam with rfl | hpos
    · simp only [pow_zero, one_mul] at hau
      subst hau
      obtain ⟨m, hm⟩ := ha_even
      obtain ⟨n, hn⟩ := hu_odd
      omega
    · exact hpos
  suffices hu1 : u = 1 by
    refine ⟨lam, hlam1, ?_⟩
    rw [hau, hu1, mul_one] at ha
    omega
  by_contra hu_ne
  have hu3 : 3 ≤ u := by
    obtain ⟨n, rfl⟩ := hu_odd
    omega
  let F : ℕ := 2 ^ (2 ^ lam) + 1
  have h2lam : 2 ≤ 2 ^ lam := Nat.pow_le_pow_right (n := 2) (by decide) hlam1
  have hF_lo : 5 ≤ F := by
    have h4 : 4 ≤ 2 ^ (2 ^ lam) := Nat.pow_le_pow_right (n := 2) (by decide) h2lam
    omega
  have hF_odd : Odd F := by
    refine ⟨2 ^ (2 ^ lam - 1), ?_⟩
    have hpow : 2 ^ (2 ^ lam) = 2 * 2 ^ (2 ^ lam - 1) := by
      conv_lhs => rw [show 2 ^ lam = (2 ^ lam - 1) + 1 by omega]
      rw [pow_succ']
    omega
  let q : ℕ := F.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hqF : q ∣ F := Nat.minFac_dvd F
  have hq_odd : Odd q := Odd.of_dvd_nat hF_odd hqF
  have hq3 : 3 ≤ q := odd_prime_three_le hq hq_odd
  have hF_dvd_k2 : F ∣ k + 2 := by
    have hdvd := pow_two_pow_add_one_dvd lam u hu_odd
    have hk2 : 2 ^ (2 ^ lam * u) + 1 = k + 2 := by
      rw [← hau, ← ha]
    rwa [hk2] at hdvd
  have hqk2 : q ∣ k + 2 := dvd_trans hqF hF_dvd_k2
  have hq_le_F : q ≤ F := Nat.minFac_le (by omega)
  have hF_lt_k : F < k := by
    have hexp : 2 ^ lam + 2 ≤ 2 ^ lam * u := by
      calc
        2 ^ lam + 2 ≤ 2 ^ lam * 3 := by omega
        _ ≤ 2 ^ lam * u := Nat.mul_le_mul_left (2 ^ lam) hu3
    have hpow_le : 4 * 2 ^ (2 ^ lam) ≤ 2 ^ (2 ^ lam * u) := by
      calc
        4 * 2 ^ (2 ^ lam) = 2 ^ (2 ^ lam + 2) := by ring
        _ ≤ 2 ^ (2 ^ lam * u) := Nat.pow_le_pow_right (n := 2) (by decide) hexp
    rw [hau] at ha
    omega
  have hqk : q ≤ k := by omega
  obtain ⟨c, hc⟩ := hqk2
  have hc_pos : 1 ≤ c := by
    rcases Nat.eq_zero_or_pos c with rfl | hpos
    · omega
    · exact hpos
  have hk_eq : k = q * (c - 1) + (q - 2) := by
    have hmul : q * c = q * (c - 1) + q := by
      conv_lhs => rw [show c = (c - 1) + 1 by omega]
      ring
    omega
  have hk_mod_q : k % q = q - 2 := by
    rw [hk_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hlt := hmod q hq hq_odd hqk
  have hhi := (one_le_mod_sub_one_and_le_sub_two hk_odd hq hq_odd).2
  omega

/-! ### Modular elimination of $\lambda \ge 3$ -/

/-- For every odd exponent $\lambda \ge 3$, the Fermat-tower integer $2^{2^\lambda} - 1$ satisfies
$(2^{2^\lambda} - 1) \bmod 6 = 3$ and $(2^{2^\lambda} - 1) \bmod 7 = 3$. -/
theorem fermat_tower_mod_six_and_seven_of_odd {lam : ℕ} (hlam : 3 ≤ lam) (hodd : Odd lam) :
    (2 ^ (2 ^ lam) - 1) % 6 = 3 ∧ (2 ^ (2 ^ lam) - 1) % 7 = 3 := by
  have h8 : 8 ≤ 2 ^ lam := Nat.pow_le_pow_right (n := 2) (by decide) hlam
  have h2lam_even : 2 ^ lam = 2 * 2 ^ (lam - 1) := by
    conv_lhs => rw [show lam = (lam - 1) + 1 by omega]
    rw [pow_succ']
  have hmod6 : 2 ^ (2 ^ lam) % 6 = 4 := by
    have hper6 : (2 : ℕ) ^ (1 + 2) % 6 = 2 ^ 1 % 6 := by decide
    rw [pow_mod_of_pow_add_eq (by omega) hper6]
    have hexp : (2 ^ lam - 1) % 2 = 1 := by omega
    rw [hexp]
    decide
  have h2lam_mod3 : 2 ^ lam % 3 = 2 := by
    have hper3 : (2 : ℕ) ^ (0 + 2) % 3 = 2 ^ 0 % 3 := by decide
    rw [pow_mod_of_pow_add_eq (Nat.zero_le _) hper3]
    obtain ⟨m, rfl⟩ := hodd
    have hexp : (2 * m + 1 - 0) % 2 = 1 := by omega
    rw [hexp]
    decide
  have hmod7 : 2 ^ (2 ^ lam) % 7 = 4 := by
    have hper7 : (2 : ℕ) ^ (0 + 3) % 7 = 2 ^ 0 % 7 := by decide
    rw [pow_mod_of_pow_add_eq (Nat.zero_le _) hper7]
    simp only [Nat.sub_zero, zero_add, h2lam_mod3]
    decide
  exact ⟨sub_one_mod_of_mod_eq (by decide) hmod6, sub_one_mod_of_mod_eq (by decide) hmod7⟩

/-- For every exponent $\lambda \ge 3$ divisible by $4$, the Fermat-tower integer
$2^{2^\lambda} - 1$ satisfies $(2^{2^\lambda} - 1) \bmod 10 = 5$ and
$(2^{2^\lambda} - 1) \bmod 11 = 8$. -/
theorem fermat_tower_mod_ten_and_eleven_of_dvd_four {lam : ℕ} (hlam : 3 ≤ lam) (hdvd : 4 ∣ lam) :
    (2 ^ (2 ^ lam) - 1) % 10 = 5 ∧ (2 ^ (2 ^ lam) - 1) % 11 = 8 := by
  obtain ⟨c, rfl⟩ := hdvd
  have hc1 : 1 ≤ c := by omega
  have hlam4 : 4 ≤ 4 * c := by omega
  have h16 : 16 ≤ 2 ^ (4 * c) := Nat.pow_le_pow_right (n := 2) (by decide) hlam4
  have h4_dvd_pow : 2 ^ (4 * c) = 4 * 2 ^ (4 * c - 2) := by
    conv_lhs => rw [show 4 * c = (4 * c - 2) + 2 by omega]
    ring
  have hper10 : (2 : ℕ) ^ (1 + 4) % 10 = 2 ^ 1 % 10 := by decide
  have hmod10 : 2 ^ (2 ^ (4 * c)) % 10 = 6 := by
    rw [pow_mod_of_pow_add_eq (by omega) hper10]
    have hexp : (2 ^ (4 * c) - 1) % 4 = 3 := by omega
    rw [hexp]
    decide
  have h2lam_mod10 : 2 ^ (4 * c) % 10 = 6 := by
    rw [pow_mod_of_pow_add_eq (by omega) hper10]
    have hexp : (4 * c - 1) % 4 = 3 := by omega
    rw [hexp]
    decide
  have hmod11 : 2 ^ (2 ^ (4 * c)) % 11 = 9 := by
    have hper11 : (2 : ℕ) ^ (0 + 10) % 11 = 2 ^ 0 % 11 := by decide
    rw [pow_mod_of_pow_add_eq (Nat.zero_le _) hper11]
    simp only [Nat.sub_zero, zero_add, h2lam_mod10]
    decide
  exact ⟨sub_one_mod_of_mod_eq (by decide) hmod10, sub_one_mod_of_mod_eq (by decide) hmod11⟩

/-- For every exponent $\lambda \ge 6$ satisfying $\lambda \bmod 4 = 2$, the Fermat-tower integer
$2^{2^\lambda} - 1$ satisfies $(2^{2^\lambda} - 1) \bmod 28 = 15$ and
$(2^{2^\lambda} - 1) \bmod 29 \in \{15, 23, 24\}$. -/
theorem fermat_tower_mod_twentyeight_and_twentynine_of_mod_four_eq_two {lam : ℕ}
    (hlam : 6 ≤ lam) (hmod4 : lam % 4 = 2) :
    (2 ^ (2 ^ lam) - 1) % 28 = 15 ∧
      ((2 ^ (2 ^ lam) - 1) % 29 = 15 ∨
        (2 ^ (2 ^ lam) - 1) % 29 = 23 ∨
        (2 ^ (2 ^ lam) - 1) % 29 = 24) := by
  have h64 : 64 ≤ 2 ^ lam := Nat.pow_le_pow_right (n := 2) (by decide) hlam
  have h2lam_mod3 : 2 ^ lam % 3 = 1 := by
    have hper3 : (2 : ℕ) ^ (0 + 2) % 3 = 2 ^ 0 % 3 := by decide
    rw [pow_mod_of_pow_add_eq (Nat.zero_le _) hper3]
    have hexp : (lam - 0) % 2 = 0 := by omega
    rw [hexp]
    decide
  have hper28 : (2 : ℕ) ^ (2 + 3) % 28 = 2 ^ 2 % 28 := by decide
  have hmod28 : 2 ^ (2 ^ lam) % 28 = 16 := by
    rw [pow_mod_of_pow_add_eq (by omega) hper28]
    have hexp : (2 ^ lam - 2) % 3 = 2 := by
      have hdiv3 := Nat.div_add_mod (2 ^ lam) 3
      omega
    rw [hexp]
    decide
  have hper29 : (2 : ℕ) ^ (0 + 28) % 29 = 2 ^ 0 % 29 := by decide
  have h2lam_mod28 : 2 ^ lam % 28 = 2 ^ (2 + (lam - 2) % 3) % 28 :=
    pow_mod_of_pow_add_eq (by omega) hper28
  have hmod29_step : 2 ^ (2 ^ lam) % 29 = 2 ^ (2 ^ lam % 28) % 29 := by
    simpa only [Nat.sub_zero, zero_add] using
      pow_mod_of_pow_add_eq (n := 2 ^ lam) (Nat.zero_le _) hper29
  refine ⟨sub_one_mod_of_mod_eq (by decide) hmod28, ?_⟩
  have hrem3 : (lam - 2) % 3 = 0 ∨ (lam - 2) % 3 = 1 ∨ (lam - 2) % 3 = 2 := by omega
  rcases hrem3 with h0 | h1 | h2
  · left
    have hm29 : 2 ^ (2 ^ lam) % 29 = 16 := by
      rw [hmod29_step, h2lam_mod28, h0]
      decide
    exact sub_one_mod_of_mod_eq (by decide) hm29
  · right
    left
    have hm29 : 2 ^ (2 ^ lam) % 29 = 24 := by
      rw [hmod29_step, h2lam_mod28, h1]
      decide
    exact sub_one_mod_of_mod_eq (by decide) hm29
  · right
    right
    have hm29 : 2 ^ (2 ^ lam) % 29 = 25 := by
      rw [hmod29_step, h2lam_mod28, h2]
      decide
    exact sub_one_mod_of_mod_eq (by decide) hm29

/-- If $k > 1$ is odd and $k \bmod p < k \bmod (p - 1)$ holds for every odd prime $p \le k$, then
$k = 3$ or $k = 15$. -/
theorem eq_three_or_eq_fifteen_of_mod_lt {k : ℕ} (hk : 1 < k) (hk_odd : Odd k)
    (hmod : ∀ p : ℕ, p.Prime → Odd p → p ≤ k → k % p < k % (p - 1)) :
    k = 3 ∨ k = 15 := by
  obtain ⟨lam, hlam1, rfl⟩ := exists_fermat_tower_eq hk hk_odd hmod
  rcases lt_or_ge lam 3 with hlt3 | hge3
  · have hcases : lam = 1 ∨ lam = 2 := by omega
    rcases hcases with rfl | rfl
    · left; decide
    · right; decide
  · exfalso
    have h8 : 8 ≤ 2 ^ lam := Nat.pow_le_pow_right (n := 2) (by decide) hge3
    have h256 : 256 ≤ 2 ^ (2 ^ lam) := Nat.pow_le_pow_right (n := 2) (by decide) h8
    rcases Nat.even_or_odd lam with heven | hodd
    · have hrem4 : lam % 4 = 0 ∨ lam % 4 = 2 := by
        obtain ⟨m, rfl⟩ := heven
        omega
      rcases hrem4 with h0 | h2
      · obtain ⟨hm10, hm11⟩ :=
          fermat_tower_mod_ten_and_eleven_of_dvd_four hge3 (Nat.dvd_of_mod_eq_zero h0)
        have hlt := hmod 11 (by decide) (by decide) (by omega)
        omega
      · have hge6 : 6 ≤ lam := by omega
        obtain ⟨hm28, hm29⟩ :=
          fermat_tower_mod_twentyeight_and_twentynine_of_mod_four_eq_two hge6 h2
        have hlt := hmod 29 (by decide) (by decide) (by omega)
        omega
    · obtain ⟨hm6, hm7⟩ := fermat_tower_mod_six_and_seven_of_odd hge3 hodd
      have hlt := hmod 7 (by decide) (by decide) (by omega)
      omega

/-- If $k > 1$ is odd and $2 \frac{k!}{h!} B_h \in \mathbb{Z}$ holds for every even integer
$h \in [2, k - 1]$, then $k = 3$ or $k = 15$. -/
theorem eq_three_or_eq_fifteen_of_factorial_bernoulli_int {k : ℕ} (hk : 1 < k) (hk_odd : Odd k)
    (hB : ∀ h : ℕ, Even h → 2 ≤ h → h ≤ k - 1 →
      2 * ((k.factorial : ℚ) / (h.factorial : ℚ)) * bernoulli h ∈
        Set.range (Int.cast : ℤ → ℚ)) :
    k = 3 ∨ k = 15 :=
  eq_three_or_eq_fifteen_of_mod_lt hk hk_odd fun _ hp hp_odd hpk ↦
    mod_lt_mod_sub_one_of_factorial_bernoulli_int hk hk_odd hB hp hp_odd hpk

/-! ### Intended-domain non-vacuity checks -/

/-- Non-vacuity check on $k = 15$: every odd prime $p \le 15$ ($p \in \{3, 5, 7, 11, 13\}$)
satisfies $15 \bmod p < 15 \bmod (p - 1)$. -/
theorem mod_lt_mod_sub_one_fifteen :
    ∀ p : ℕ, p.Prime → Odd p → p ≤ 15 → 15 % p < 15 % (p - 1) := by
  have hdec : ∀ p ∈ Finset.range 16, p.Prime → Odd p → 15 % p < 15 % (p - 1) := by decide
  exact fun p hp hp_odd hp15 ↦ hdec p (Finset.mem_range.mpr (by omega)) hp hp_odd

/-- Non-vacuity check on $k = 15$: for every even integer $h \in [2, 14]$, the scaled Bernoulli
value $2 \frac{15!}{h!} B_h$ is an integer. -/
theorem factorial_bernoulli_int_fifteen :
    ∀ h : ℕ, Even h → 2 ≤ h → h ≤ 15 - 1 →
      2 * (((15 : ℕ).factorial : ℚ) / (h.factorial : ℚ)) * bernoulli h ∈
        Set.range (Int.cast : ℤ → ℚ) := by
  have hdec : ∀ j ∈ Finset.Icc 1 7,
      (∏ p ∈ (Finset.range (2 * j + 2)).filter (fun p ↦ p.Prime ∧ p - 1 ∣ 2 * j), p) ∣
        2 * ∏ m ∈ Finset.Icc (2 * j + 1) 15, m := by decide
  intro h hh_even hh_lo hh_hi
  obtain ⟨j, hj⟩ := hh_even
  have hj2 : h = 2 * j := by omega
  have hj1 : 1 ≤ j := by omega
  have hj7 : j ≤ 7 := by omega
  rw [cast_factorial_div_eq_prod_Icc (by omega)]
  have hdvd : (bernoulli h).den ∣ 2 * ∏ m ∈ Finset.Icc (h + 1) 15, m := by
    rw [hj2, Bernoulli.den_bernoulli_two_mul_eq_prod_primes hj1]
    exact hdec j (Finset.mem_Icc.mpr ⟨hj1, hj7⟩)
  obtain ⟨c, hc⟩ := hdvd
  refine ⟨(c : ℤ) * (bernoulli h).num, ?_⟩
  calc
    (((c : ℤ) * (bernoulli h).num : ℤ) : ℚ) =
        (c : ℚ) * (bernoulli h * ((bernoulli h).den : ℚ)) := by
        rw [Rat.mul_den_eq_num]; push_cast; rfl
    _ = (((bernoulli h).den * c : ℕ) : ℚ) * bernoulli h := by push_cast; ring
    _ = 2 * ((∏ m ∈ Finset.Icc (h + 1) 15, m : ℕ) : ℚ) * bernoulli h := by
        rw [← hc]; push_cast; ring

end Papers.arxiv_2606_01633
