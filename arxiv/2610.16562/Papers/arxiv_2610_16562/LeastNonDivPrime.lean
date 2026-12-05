module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Girard, Alain Plagne, "The
   Davenport constant of low-dimensional boxes", arXiv:2610.16562,
   https://arxiv.org/abs/2610.16562. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.Primorial

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Chebyshev
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

/-!
# Smallest Non-Dividing Prime, Logarithmic Bounds, and Box Coprimality Lemmas

This module defines `leastNonDivPrime m`, the smallest prime number not dividing a nonzero natural
number `m` (with fallback value `2` at `m = 0`), establishes its explicit upper bound
`1 + 4 * Real.log m` for `2 ≤ m`, its `O(log m)` asymptotic bound, and the coprimality and
maximal-coprime-residue lemmas used in the determination of three-supported Davenport constants of
two-dimensional boxes in Girard and Plagne (`arXiv:2610.16562v1`).

## Main declarations

- `exists_prime_not_dvd`: every nonzero natural number has a prime non-divisor.
- `leastNonDivPrime`, `leastNonDivPrime_def`: smallest prime not dividing `m` (returning `2` at
  `m = 0`), together with primality, divisibility, characterization (`leastNonDivPrime_eq_iff`,
  `leastNonDivPrime_eq_two_iff_odd`), and primorial divisibility
  (`primorial_leastNonDivPrime_sub_one_dvd`).
- `leastNonDivPrime_le_one_add_four_mul_log`, `leastNonDivPrime_lt_self`,
  `leastNonDivPrime_lt_four_mul_sq`, `leastNonDivPrime_isBigO_log`: explicit logarithmic and strict
  polynomial upper bounds and big-`O` asymptotics for `leastNonDivPrime`.
- `coprime_mul_two_mul_sub_one_leastNonDivPrime`, `coprime_self_sub_one`,
  `coprime_self_sub_leastNonDivPrime`, `le_sub_leastNonDivPrime_of_coprime_of_lt_sub_one`,
  `coprime_and_ne_of_gcd_det_eq_one`: arithmetic coprimality and greatest-coprime-integer
  properties for the extremal zero-sum box constructions.

## Source correspondence

- Arithmetic function $q(m)$ (`Davenport_low_dim_boxes.tex`,
  lines 145–194, Theorem 1, Corollary 2): `leastNonDivPrime`,
  `leastNonDivPrime_lt_four_mul_sq`, `leastNonDivPrime_isBigO_log`.
- Section 3 lower-bound coprimality (`Davenport_low_dim_boxes.tex`, lines 306–312):
  `coprime_mul_two_mul_sub_one_leastNonDivPrime`.
- Explicit logarithmic bound and strict inequality (`Davenport_low_dim_boxes.tex`, lines 325–363,
  Lemma 6): `leastNonDivPrime_le_one_add_four_mul_log`, `leastNonDivPrime_lt_self`.
- Section 3 determinant-gcd and largest coprime residues (`Davenport_low_dim_boxes.tex`,
  lines 798–816): `coprime_and_ne_of_gcd_det_eq_one`, `coprime_self_sub_one`,
  `coprime_self_sub_leastNonDivPrime`, `le_sub_leastNonDivPrime_of_coprime_of_lt_sub_one`.
-/

public section

namespace Papers.arxiv_2610_16562

/-! ### Definition and Basic API -/

/-- Every nonzero natural number `m` admits a prime number that does not divide `m`. -/
theorem exists_prime_not_dvd {m : ℕ} (hm : m ≠ 0) : ∃ p : ℕ, p.Prime ∧ ¬ p ∣ m := by
  obtain ⟨p, hpm, hp⟩ := _root_.Nat.exists_infinite_primes (m + 1)
  exact ⟨p, hp, fun hdvd ↦
    _root_.Nat.not_le_of_gt hpm (_root_.Nat.le_of_dvd (_root_.Nat.pos_of_ne_zero hm) hdvd)⟩

/-- For `m ≠ 0`, `m.leastNonDivPrime` is the smallest prime number not dividing `m`; at `m = 0`
(which is divisible by every prime), it takes the fallback value `2`. -/
def leastNonDivPrime (m : ℕ) : ℕ :=
  if hm : m = 0 then 2 else _root_.Nat.find (exists_prime_not_dvd hm)

/-- Definitional unfolding equation for `Nat.leastNonDivPrime`. -/
theorem leastNonDivPrime_def (m : ℕ) :
    leastNonDivPrime m = if hm : m = 0 then 2 else _root_.Nat.find (exists_prime_not_dvd hm) := by
  rfl

@[simp, grind =]
theorem leastNonDivPrime_zero : leastNonDivPrime 0 = 2 := by
  rfl

/-- For every natural number `m`, `m.leastNonDivPrime` is prime. -/
theorem leastNonDivPrime_prime (m : ℕ) : (leastNonDivPrime m).Prime := by
  rw [leastNonDivPrime_def]
  split_ifs with hm
  · exact _root_.Nat.prime_two
  · exact (_root_.Nat.find_spec (exists_prime_not_dvd hm)).1

/-- Every value of `Nat.leastNonDivPrime` is at least `2`. -/
theorem two_le_leastNonDivPrime (m : ℕ) : 2 ≤ leastNonDivPrime m :=
  (leastNonDivPrime_prime m).two_le

/-- Every value of `Nat.leastNonDivPrime` is strictly positive. -/
theorem leastNonDivPrime_pos (m : ℕ) : 0 < leastNonDivPrime m :=
  (leastNonDivPrime_prime m).pos

/-- For `m ≠ 0`, `m.leastNonDivPrime` does not divide `m`. -/
theorem not_dvd_leastNonDivPrime {m : ℕ} (hm : m ≠ 0) : ¬ leastNonDivPrime m ∣ m := by
  rw [leastNonDivPrime_def]
  split_ifs with h0
  · exact absurd h0 hm
  · exact (_root_.Nat.find_spec (exists_prime_not_dvd hm)).2

/-- Every prime strictly smaller than `m.leastNonDivPrime` divides `m`. -/
theorem dvd_of_prime_lt_leastNonDivPrime {m p : ℕ} (hp : p.Prime)
    (hlt : p < leastNonDivPrime m) : p ∣ m := by
  rw [leastNonDivPrime_def] at hlt
  split_ifs at hlt with hm
  · subst hm
    exact dvd_zero p
  · have hmin := _root_.Nat.find_min (exists_prime_not_dvd hm) hlt
    exact Classical.not_not.mp fun hndvd ↦ hmin ⟨hp, hndvd⟩

/-- For `m ≠ 0`, `m.leastNonDivPrime` is bounded above by any prime not dividing `m`. -/
theorem leastNonDivPrime_le_of_prime_not_dvd {m p : ℕ} (hm : m ≠ 0) (hp : p.Prime)
    (hndvd : ¬ p ∣ m) : leastNonDivPrime m ≤ p := by
  rw [leastNonDivPrime_def]
  split_ifs with h0
  · exact absurd h0 hm
  · exact _root_.Nat.find_min' (exists_prime_not_dvd hm) ⟨hp, hndvd⟩

/-- Characterization of `m.leastNonDivPrime` for `m ≠ 0` as the unique prime non-divisor of `m`
whose smaller primes all divide `m`. -/
theorem leastNonDivPrime_eq_iff {m q : ℕ} (hm : m ≠ 0) :
    leastNonDivPrime m = q ↔ q.Prime ∧ ¬ q ∣ m ∧ ∀ p : ℕ, p.Prime → p < q → p ∣ m := by
  refine ⟨?_, ?_⟩
  · rintro rfl
    exact ⟨leastNonDivPrime_prime m, not_dvd_leastNonDivPrime hm,
      fun p hp hlt ↦ dvd_of_prime_lt_leastNonDivPrime hp hlt⟩
  · rintro ⟨hq, hndvd, hmin⟩
    refine le_antisymm (leastNonDivPrime_le_of_prime_not_dvd hm hq hndvd) ?_
    exact not_lt.mp fun hlt ↦ not_dvd_leastNonDivPrime hm (hmin _ (leastNonDivPrime_prime m) hlt)

/-- For `m ≠ 0`, the primorial of `m.leastNonDivPrime - 1` divides `m`. -/
theorem primorial_leastNonDivPrime_sub_one_dvd {m : ℕ} (hm : m ≠ 0) :
    primorial (leastNonDivPrime m - 1) ∣ m := by
  have hmin := ((leastNonDivPrime_eq_iff hm).mp rfl).2.2
  rw [_root_.primorial_eq_prod_primesLE]
  refine Finset.prod_primes_dvd m
    (fun p hp ↦ (_root_.Nat.prime_of_mem_primesLE hp).prime) fun p hp ↦ ?_
  have hp_prime : p.Prime := _root_.Nat.prime_of_mem_primesLE hp
  have hp_le : p ≤ leastNonDivPrime m - 1 := _root_.Nat.le_of_mem_primesLE hp
  have hq_pos : 0 < leastNonDivPrime m := leastNonDivPrime_pos m
  exact hmin p hp_prime (by lia)

private lemma leastNonDivPrime_eq_of_lt {m q : ℕ} (hm : m ≠ 0) (hq : q.Prime) (hndvd : ¬ q ∣ m)
    (hmin : ∀ p < q, p.Prime → p ∣ m) : leastNonDivPrime m = q :=
  (leastNonDivPrime_eq_iff hm).mpr ⟨hq, hndvd, fun p hp hlt ↦ hmin p hlt hp⟩

@[simp, grind =]
theorem leastNonDivPrime_one : leastNonDivPrime 1 = 2 :=
  leastNonDivPrime_eq_of_lt (by decide) (by decide) (by decide) (by decide)

@[simp, grind =]
theorem leastNonDivPrime_two : leastNonDivPrime 2 = 3 :=
  leastNonDivPrime_eq_of_lt (by decide) (by decide) (by decide) (by decide)

@[simp, grind =]
theorem leastNonDivPrime_three : leastNonDivPrime 3 = 2 :=
  leastNonDivPrime_eq_of_lt (by decide) (by decide) (by decide) (by decide)

@[simp, grind =]
theorem leastNonDivPrime_four : leastNonDivPrime 4 = 3 :=
  leastNonDivPrime_eq_of_lt (by decide) (by decide) (by decide) (by decide)

@[simp, grind =]
theorem leastNonDivPrime_six : leastNonDivPrime 6 = 5 :=
  leastNonDivPrime_eq_of_lt (by decide) (by decide) (by decide) (by decide)

@[simp, grind =]
theorem leastNonDivPrime_thirty : leastNonDivPrime 30 = 7 :=
  leastNonDivPrime_eq_of_lt (by decide) (by decide) (by decide) (by decide)

/-- A nonzero natural number `m` has `m.leastNonDivPrime = 2` if and only if `m` is odd. -/
@[grind =]
theorem leastNonDivPrime_eq_two_iff_odd {m : ℕ} (hm : m ≠ 0) :
    leastNonDivPrime m = 2 ↔ Odd m := by
  have hodd : ¬ 2 ∣ m ↔ Odd m := by grind
  rw [leastNonDivPrime_eq_iff hm, hodd]
  refine ⟨fun h ↦ h.2.1, fun hndvd ↦ ⟨_root_.Nat.prime_two, hndvd, fun p hp hlt ↦ ?_⟩⟩
  exact absurd hlt (not_lt.mpr hp.two_le)

/-! ### Explicit Logarithmic Upper Bound and Asymptotics -/

private lemma nine_pow_le_primorial_of_list {lo k : ℕ} {l : List ℕ}
    (hchain : List.IsChain (· < ·) l) (hmem : ∀ p ∈ l, p.Prime ∧ p ≤ lo)
    (hpow : 9 ^ k ≤ l.prod) : 9 ^ k ≤ primorial lo := by
  have hnodup : l.Nodup := (List.isChain_iff_pairwise.mp hchain).nodup
  rw [_root_.primorial_eq_prod_primesLE]
  have hsub : l.toFinset ⊆ _root_.Nat.primesLE lo := fun p hp ↦ by
    obtain ⟨hpp, hplo⟩ := hmem p (List.mem_toFinset.mp hp)
    exact _root_.Nat.mem_primesLE.mpr ⟨hplo, hpp⟩
  calc
    9 ^ k ≤ l.prod := hpow
    _ = ∏ p ∈ l.toFinset, p := by simpa using (List.prod_toFinset id hnodup).symm
    _ ≤ ∏ p ∈ _root_.Nat.primesLE lo, p :=
      Finset.prod_le_prod_of_subset_of_one_le hsub
        fun _ hp _ ↦ (_root_.Nat.prime_of_mem_primesLE hp).one_le

private lemma div_four_le_theta_of_nine_pow {n lo k : ℕ} (hlo : lo ≤ n) (hhi : n ≤ 8 * k)
    (hprim : 9 ^ k ≤ primorial lo) : (n : ℝ) / 4 ≤ Chebyshev.theta n := by
  have hle : (9 : ℝ) ^ k ≤ (primorial n : ℝ) := by
    exact_mod_cast hprim.trans (_root_.primorial_mono hlo)
  have hlog : Real.log ((9 : ℝ) ^ k) ≤ Real.log (primorial n) :=
    Real.log_le_log (by positivity) hle
  have h9 : Real.log ((9 : ℝ) ^ k) = 2 * (k : ℝ) * Real.log 3 := by
    rw [Real.log_pow, show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]
    ring
  have htheta : Chebyshev.theta (n : ℝ) = Real.log (primorial n) := by
    simpa using Chebyshev.theta_eq_log_primorial (n : ℝ)
  have hlog3 : (1 : ℝ) < Real.log 3 := by linarith [Real.log_three_gt_d9]
  have hn_real : (n : ℝ) ≤ 8 * (k : ℝ) := by exact_mod_cast hhi
  nlinarith

private lemma div_four_le_theta_small {n : ℕ} (h10 : 10 ≤ n) (h1023 : n ≤ 1023) :
    (n : ℝ) / 4 ≤ Chebyshev.theta n := by
  rcases le_or_gt n 18 with h18 | h19
  · have hprim : 3 ^ 18 ≤ primorial 10 ^ 4 := by
      have hp10 : primorial 10 = 210 := by decide
      rw [hp10]
      norm_num
    have hle : (3 : ℝ) ^ 18 ≤ (primorial n : ℝ) ^ 4 := by
      exact_mod_cast hprim.trans (_root_.Nat.pow_le_pow_left (_root_.primorial_mono h10) 4)
    have hlog : Real.log ((3 : ℝ) ^ 18) ≤ Real.log ((primorial n : ℝ) ^ 4) :=
      Real.log_le_log (by positivity) hle
    rw [Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog
    have htheta : Chebyshev.theta (n : ℝ) = Real.log (primorial n) := by
      simpa using Chebyshev.theta_eq_log_primorial (n : ℝ)
    have hlog3 : (1 : ℝ) < Real.log 3 := by linarith [Real.log_three_gt_d9]
    have hn_real : (n : ℝ) ≤ 18 := by exact_mod_cast h18
    linarith
  rcases le_or_gt n 56 with h56 | h57
  · refine div_four_le_theta_of_nine_pow (lo := 19) (k := 7) (by lia) h56 ?_
    exact nine_pow_le_primorial_of_list
      (l := [2, 3, 5, 7, 11, 13, 17, 19])
      (by simp only [List.isChain_cons_cons, List.isChain_singleton]; norm_num)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq];
          norm_num)
      (by simp only [List.prod_cons, List.prod_nil]; norm_num)
  rcases le_or_gt n 160 with h160 | h161
  · refine div_four_le_theta_of_nine_pow (lo := 53) (k := 20) (by lia) h160 ?_
    exact nine_pow_le_primorial_of_list
      (l := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53])
      (by simp only [List.isChain_cons_cons, List.isChain_singleton]; norm_num)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq];
          norm_num)
      (by simp only [List.prod_cons, List.prod_nil]; norm_num)
  rcases le_or_gt n 512 with h512 | h513
  · refine div_four_le_theta_of_nine_pow (lo := 157) (k := 64) (by lia) h512 ?_
    exact nine_pow_le_primorial_of_list
      (l := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
        73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157])
      (by simp only [List.isChain_cons_cons, List.isChain_singleton]; norm_num)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq];
          norm_num)
      (by simp only [List.prod_cons, List.prod_nil]; norm_num)
  · refine div_four_le_theta_of_nine_pow (lo := 311) (k := 128) (by lia) (by lia) ?_
    exact nine_pow_le_primorial_of_list
      (l := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
        73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157,
        163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241,
        251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311])
      (by simp only [List.isChain_cons_cons, List.isChain_singleton]; norm_num)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq];
          norm_num)
      (by simp only [List.prod_cons, List.prod_nil]; norm_num)

private lemma div_four_le_theta_large {n : ℕ} (hn : 1024 ≤ n) :
    (n : ℝ) / 4 ≤ Chebyshev.theta n := by
  have hn_pos : (0 : ℝ) < n := by positivity
  let s : ℝ := Real.sqrt n
  have hs_sq : s * s = n := Real.mul_self_sqrt hn_pos.le
  have hs32 : 32 ≤ s := by
    have h1024 : (32 : ℝ) ^ 2 ≤ n := by
      have : (1024 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    exact Real.le_sqrt_of_sq_le h1024
  have hs_pos : 0 < s := by linarith
  have hlog_s : Real.log s ≤ s / 30 - 1 + (Real.log 2 + Real.log 3 + Real.log 5) := by
    have hsplit : Real.log s = Real.log (s / 30) + Real.log 30 := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      ring_nf
    have h30 : Real.log (30 : ℝ) = Real.log 2 + Real.log 3 + Real.log 5 := by
      rw [← Real.log_mul (by positivity) (by positivity),
        ← Real.log_mul (by positivity) (by positivity)]
      norm_num
    linarith [Real.log_le_sub_one_of_pos (show 0 < s / 30 by positivity)]
  have hlog_n : Real.log (n : ℝ) = 2 * Real.log s := by
    rw [← hs_sq, Real.log_mul hs_pos.ne' hs_pos.ne']
    ring
  have hpsi_ge : (n : ℝ) * Real.log 2 ≤ Chebyshev.psi n :=
    Chebyshev.psi_ge_of_seven_le (by lia)
  have hsub : Chebyshev.psi n - Chebyshev.theta n ≤ 2 * s * Real.log n :=
    Chebyshev.psi_sub_theta_le (show (1 : ℝ) ≤ n by exact_mod_cast (by lia : 1 ≤ n))
  have hl2_gt := Real.log_two_gt_d9
  have hl2_lt := Real.log_two_lt_d9
  have hl3_lt := Real.log_three_lt_d9
  have hl5_lt := Real.log_five_lt_d9
  nlinarith

private lemma div_four_le_theta_nat {n : ℕ} (hn : 10 ≤ n) :
    (n : ℝ) / 4 ≤ Chebyshev.theta n := by
  rcases le_or_gt n 1023 with hle | hgt
  · exact div_four_le_theta_small hn hle
  · exact div_four_le_theta_large hgt

/-- Explicit logarithmic upper bound on the smallest prime not dividing `m`: for every integer
`m ≥ 2`, `(m.leastNonDivPrime : ℝ) ≤ 1 + 4 * Real.log m`. -/
theorem leastNonDivPrime_le_one_add_four_mul_log {m : ℕ} (hm : 2 ≤ m) :
    (leastNonDivPrime m : ℝ) ≤ 1 + 4 * Real.log m := by
  set q := leastNonDivPrime m
  have hm0 : m ≠ 0 := by lia
  have hdvd : primorial (q - 1) ∣ m := primorial_leastNonDivPrime_sub_one_dvd hm0
  have hprim_le : primorial (q - 1) ≤ m := _root_.Nat.le_of_dvd (by lia) hdvd
  have hprim_pos : (0 : ℝ) < primorial (q - 1) := by
    exact_mod_cast _root_.primorial_pos (q - 1)
  have htheta_le : Chebyshev.theta (q - 1 : ℕ) ≤ Real.log m := by
    have htheta_eq : Chebyshev.theta ((q - 1 : ℕ) : ℝ) = Real.log (primorial (q - 1)) := by
      simpa using Chebyshev.theta_eq_log_primorial ((q - 1 : ℕ) : ℝ)
    rw [htheta_eq]
    exact Real.log_le_log hprim_pos (by exact_mod_cast hprim_le)
  have hq_prime : q.Prime := leastNonDivPrime_prime m
  have hq_two : 2 ≤ q := hq_prime.two_le
  rcases le_or_gt q 10 with hq10 | hq11
  · have hcases : (q = 2 ∨ q = 3) ∨ q = 5 ∨ q = 7 := by
      interval_cases q <;> norm_num at hq_prime <;> norm_num
    have hl2 := Real.log_two_gt_d9
    rcases hcases with (hq | hq) | hq | hq
    · have hlogm : Real.log 2 ≤ Real.log m :=
        Real.log_le_log (by positivity) (by exact_mod_cast hm)
      rw [hq]
      push_cast
      linarith
    · have hlogm : Real.log 2 ≤ Real.log m :=
        Real.log_le_log (by positivity) (by exact_mod_cast hm)
      rw [hq]
      push_cast
      linarith
    · rw [hq, show primorial (5 - 1) = 6 by decide] at hprim_le
      have hlogm : Real.log 4 ≤ Real.log m :=
        Real.log_le_log (by positivity) (show (4 : ℝ) ≤ m by exact_mod_cast (by lia : 4 ≤ m))
      rw [hq]
      push_cast
      linarith [Real.log_four_eq]
    · rw [hq, show primorial (7 - 1) = 30 by decide] at hprim_le
      have hlog8 : Real.log 8 = 3 * Real.log 2 := by
        rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
        ring
      have hlogm : Real.log 8 ≤ Real.log m :=
        Real.log_le_log (by positivity) (show (8 : ℝ) ≤ m by exact_mod_cast (by lia : 8 ≤ m))
      rw [hq]
      push_cast
      linarith
  · have hn10 : 10 ≤ q - 1 := by lia
    have htheta_lb : ((q - 1 : ℕ) : ℝ) / 4 ≤ Chebyshev.theta (q - 1 : ℕ) :=
      div_four_le_theta_nat hn10
    have hq_cast : (q : ℝ) = ((q - 1 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (Nat.sub_add_cancel (by lia)).symm
    linarith

/-- For every integer `m ≥ 3`, the smallest prime not dividing `m` is strictly less than `m`. -/
theorem leastNonDivPrime_lt_self {m : ℕ} (hm : 3 ≤ m) : leastNonDivPrime m < m := by
  rcases le_or_gt m 15 with hm15 | hm16
  · have hsmall : (¬ 2 ∣ m ∧ 2 < m) ∨ (¬ 3 ∣ m ∧ 3 < m) ∨ (¬ 5 ∣ m ∧ 5 < m) := by
      interval_cases m <;> decide
    rcases hsmall with ⟨hnd, hlt⟩ | ⟨hnd, hlt⟩ | ⟨hnd, hlt⟩
    · exact (leastNonDivPrime_le_of_prime_not_dvd (by lia) Nat.prime_two hnd).trans_lt hlt
    · exact (leastNonDivPrime_le_of_prime_not_dvd (by lia) Nat.prime_three hnd).trans_lt hlt
    · exact (leastNonDivPrime_le_of_prime_not_dvd (by lia) (by decide) hnd).trans_lt hlt
  · have hbound := leastNonDivPrime_le_one_add_four_mul_log (m := m) (by lia)
    have hlog8 : Real.log (8 : ℝ) = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
      ring
    have hlogm : Real.log (m : ℝ) ≤ (m : ℝ) / 8 - 1 + 3 * Real.log 2 := by
      have hsplit : Real.log (m : ℝ) = Real.log ((m : ℝ) / 8) + Real.log 8 := by
        rw [← Real.log_mul (by positivity) (by positivity)]
        ring_nf
      linarith [Real.log_le_sub_one_of_pos (show 0 < (m : ℝ) / 8 by positivity)]
    have hm16_real : (16 : ℝ) ≤ m := by exact_mod_cast hm16
    have hlt_real : (leastNonDivPrime m : ℝ) < m := by linarith [Real.log_two_lt_d9]
    exact_mod_cast hlt_real

/-- For every integer `m ≥ 2`, `m.leastNonDivPrime < 4 * m ^ 2`. -/
theorem leastNonDivPrime_lt_four_mul_sq {m : ℕ} (hm : 2 ≤ m) :
    leastNonDivPrime m < 4 * m ^ 2 := by
  rcases eq_or_lt_of_le hm with rfl | hm3
  · simp
  · exact (leastNonDivPrime_lt_self hm3).trans_le (by nlinarith)

/-- The smallest prime not dividing `m` grows as `O(log m)` as `m → ∞`. -/
theorem leastNonDivPrime_isBigO_log :
    (fun m : ℕ ↦ (leastNonDivPrime m : ℝ)) =O[Filter.atTop] (fun m : ℕ ↦ Real.log m) := by
  refine Asymptotics.IsBigO.of_bound 6 ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with m hm
  have hlog2 : Real.log 2 ≤ Real.log (m : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast hm)
  have hlog_nonneg : 0 ≤ Real.log (m : ℝ) := by linarith [Real.log_two_gt_d9]
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hlog_nonneg]
  linarith [leastNonDivPrime_le_one_add_four_mul_log hm, Real.log_two_gt_d9]

/-! ### Coprimality and Greatest-Coprime Residue Lemmas -/

/-- For every integer `m ≥ 2`, `m * (2 * m - 1)` and `m.leastNonDivPrime * (m - 1) + m` are
coprime. -/
theorem coprime_mul_two_mul_sub_one_leastNonDivPrime {m : ℕ} (hm : 2 ≤ m) :
    Nat.Coprime (m * (2 * m - 1)) (leastNonDivPrime m * (m - 1) + m) := by
  set q := leastNonDivPrime m
  have hq_prime : q.Prime := leastNonDivPrime_prime m
  have hq2 : 2 ≤ q := hq_prime.two_le
  by_contra hncop
  obtain ⟨p, hp, hdvd_left, hdvd_right⟩ := _root_.Nat.Prime.not_coprime_iff_dvd.mp hncop
  have hp_ndvd_m : ¬ p ∣ m := by
    intro hpm
    have hp_qm : p ∣ q * (m - 1) := (Nat.dvd_add_iff_left hpm).mpr hdvd_right
    rcases hp.dvd_mul.mp hp_qm with hpq | hpm1
    · have hp_eq_q : p = q := (_root_.Nat.prime_dvd_prime_iff_eq hp hq_prime).mp hpq
      exact not_dvd_leastNonDivPrime (by lia) (hp_eq_q ▸ hpm)
    · have hm_eq : m = (m - 1) + 1 := by lia
      have hp1 : p ∣ 1 := (Nat.dvd_add_iff_right hpm1).mpr (hm_eq ▸ hpm)
      exact hp.not_dvd_one hp1
  have hp_2m1 : p ∣ 2 * m - 1 :=
    (hp.dvd_mul.mp hdvd_left).resolve_left hp_ndvd_m
  have hid : q * (m - 1) + m = (q - 1) * (m - 1) + (2 * m - 1) := by
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hm
    obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le hq2
    rw [hb, show 2 + a - 1 = a + 1 by lia, show 2 + b - 1 = b + 1 by lia,
      show 2 * (2 + a) - 1 = 2 * a + 3 by lia]
    ring
  have hp_prod : p ∣ (q - 1) * (m - 1) :=
    (Nat.dvd_add_iff_left hp_2m1).mpr (hid ▸ hdvd_right)
  rcases hp.dvd_mul.mp hp_prod with hp_q1 | hp_m1
  · have hp_le : p ≤ q - 1 := _root_.Nat.le_of_dvd (by lia) hp_q1
    exact hp_ndvd_m (dvd_of_prime_lt_leastNonDivPrime hp (by lia))
  · have h2m_eq : 2 * m - 1 = (m - 1) + m := by lia
    exact hp_ndvd_m ((Nat.dvd_add_iff_right hp_m1).mpr (h2m_eq ▸ hp_2m1))

/-- Every positive natural number `m` is coprime to `m - 1`. -/
theorem coprime_self_sub_one {m : ℕ} (hm : 1 ≤ m) : Nat.Coprime m (m - 1) :=
  (Nat.coprime_self_sub_right hm).mpr (Nat.coprime_one_right m)

/-- For every integer `m ≥ 3`, `m` is coprime to `m - m.leastNonDivPrime`. -/
theorem coprime_self_sub_leastNonDivPrime {m : ℕ} (hm : 3 ≤ m) :
    Nat.Coprime m (m - leastNonDivPrime m) := by
  have hle : leastNonDivPrime m ≤ m := (leastNonDivPrime_lt_self hm).le
  rw [Nat.coprime_self_sub_right hle, Nat.coprime_comm,
    (leastNonDivPrime_prime m).coprime_iff_not_dvd]
  exact not_dvd_leastNonDivPrime (by lia)

/-- For every integer `m ≥ 3`, any integer `k < m - 1` coprime to `m` satisfies
`k ≤ m - m.leastNonDivPrime`; thus `m - m.leastNonDivPrime` is the largest integer strictly less
than `m - 1` that is coprime to `m`. -/
theorem le_sub_leastNonDivPrime_of_coprime_of_lt_sub_one {m k : ℕ} (hm : 3 ≤ m)
    (hcop : Nat.Coprime m k) (hlt : k < m - 1) :
    k ≤ m - leastNonDivPrime m := by
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd (n := m - k) (by lia)
  have hp_ndvd_m : ¬ p ∣ m := by
    intro hpm
    have hm_eq : m = (m - k) + k := by lia
    have hpk : p ∣ k := (Nat.dvd_add_iff_right hpdvd).mpr (hm_eq ▸ hpm)
    exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hpm hpk)
  have hq_le_p : leastNonDivPrime m ≤ p :=
    leastNonDivPrime_le_of_prime_not_dvd (by lia) hp hp_ndvd_m
  have hp_le : p ≤ m - k := _root_.Nat.le_of_dvd (by lia) hpdvd
  lia

/-- For integers `m ≥ 2` and `y, z ≥ 0`, if `gcd(m^2 + m y, m^2 + m z, m^2 - y z) = 1`, then `m`
is coprime to both `y` and `z`, and `y ≠ z`. -/
theorem coprime_and_ne_of_gcd_det_eq_one {m y z : ℤ} (hm : 2 ≤ m) (hy0 : 0 ≤ y) (hz0 : 0 ≤ z)
    (hgcd : Int.gcd (Int.gcd (m ^ 2 + m * y) (m ^ 2 + m * z)) (m ^ 2 - y * z) = 1) :
    IsCoprime m y ∧ IsCoprime m z ∧ y ≠ z := by
  have hdvd1 {d : ℤ} (h1 : d ∣ m ^ 2 + m * y) (h2 : d ∣ m ^ 2 + m * z)
      (h3 : d ∣ m ^ 2 - y * z) : d ∣ 1 := by
    simpa [hgcd] using Int.dvd_coe_gcd (Int.dvd_coe_gcd h1 h2) h3
  have hcop {a b : ℤ} (hab : y * z = a * b) : IsCoprime m a := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    refine Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp ?_)
    have hdm : (Int.gcd m a : ℤ) ∣ m := Int.gcd_dvd_left m a
    have hda : (Int.gcd m a : ℤ) ∣ a := Int.gcd_dvd_right m a
    refine hdvd1 ?_ ?_ ?_
    · rw [show m ^ 2 + m * y = m * (m + y) by ring]
      exact dvd_mul_of_dvd_left hdm _
    · rw [show m ^ 2 + m * z = m * (m + z) by ring]
      exact dvd_mul_of_dvd_left hdm _
    · rw [hab]
      exact _root_.dvd_sub (dvd_pow hdm two_ne_zero) (dvd_mul_of_dvd_left hda b)
  refine ⟨hcop rfl, hcop (mul_comm y z), fun hyz ↦ ?_⟩
  have h1 : m + y ∣ m ^ 2 + m * y := ⟨m, by ring⟩
  have h2 : m + y ∣ m ^ 2 + m * z := ⟨m, by rw [hyz]; ring⟩
  have h3 : m + y ∣ m ^ 2 - y * z := ⟨m - z, by rw [hyz]; ring⟩
  have hle1 : m + y ≤ 1 := Int.le_of_dvd zero_lt_one (hdvd1 h1 h2 h3)
  have hge4 : (2 + 0) + (2 + 0) ≤ (m + y) + (m + z) :=
    Int.add_le_add (Int.add_le_add hm hy0) (Int.add_le_add hm hz0)
  linarith

end Papers.arxiv_2610_16562
