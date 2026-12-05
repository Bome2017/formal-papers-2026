module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hayat Bensella, "On Carmichael Numbers
   Constructed from Consecutive Jacobsthal Numbers", arXiv:2610.26065,
   https://arxiv.org/abs/2610.26065. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.FibonacciPolynomial.Lucas
public import Mathlib.NumberTheory.CarmichaelNumber

/-!
# Jacobsthal Preliminaries and Korselt Divisibility Conditions

This module formalizes the Binet formula bridges for the Jacobsthal sequence `Nat.jacobsthal`,
basic parity and coprimality properties of consecutive Jacobsthal numbers, and the necessary
Korselt divisibility conditions for a three-prime product of the form
`(2 ^ m * J_t + 1) * (2 ^ m * J_{t+1} + 1) * (2 ^ m * J_{t+2} + 1)` to be a Carmichael number.

## Main declarations

* `Papers.arxiv_2610_26065.three_mul_jacobsthal_int`: integer Binet identity
  `3 * J_k = 2 ^ k - (-1) ^ k`.
* `Papers.arxiv_2610_26065.jacobsthal_eq_binet_int`: integer division Binet formula
  `J_k = (2 ^ k - (-1) ^ k) / 3`.
* `Papers.arxiv_2610_26065.jacobsthal_eq_binet_rat`: rational Binet formula
  `J_k = (2 ^ k - (-1) ^ k) / 3`.
* `Papers.arxiv_2610_26065.jacobsthal_pos`: positivity `0 < J_k` for `k ≥ 1`.
* `Papers.arxiv_2610_26065.odd_jacobsthal`: oddness of `J_k` for `k ≥ 1`.
* `Papers.arxiv_2610_26065.coprime_jacobsthal_succ`,
  `Papers.arxiv_2610_26065.coprime_jacobsthal_add_two`,
  `Papers.arxiv_2610_26065.jacobsthal_gcd_eq_one`: coprimality and `gcd = 1` relations between
  `J_k`, `J_{k+1}`, and `J_{k+2}`.
* `Papers.arxiv_2610_26065.korselt_jacobsthal_dvd`: Korselt divisibility conditions on `J_t`,
  `J_{t+1}`, and `J_{t+2}`.

## Source correspondence

* `sn-article.tex`:
  * Section 1: `three_mul_jacobsthal_int`,
    `jacobsthal_eq_binet_int`, `jacobsthal_eq_binet_rat`.
  * Section 2, Lemma : `odd_jacobsthal` (with `jacobsthal_pos`).
  * Section 2, Lemma : `coprime_jacobsthal_succ`,
    `coprime_jacobsthal_add_two`, `jacobsthal_gcd_eq_one`.
  * Section 3, Lemma : `korselt_jacobsthal_dvd`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_26065

/-- Integer Binet multiplication identity `3 * J_k = 2 ^ k - (-1) ^ k` for all `k : ℕ`. -/
theorem three_mul_jacobsthal_int (k : ℕ) :
    (3 : ℤ) * (Nat.jacobsthal k : ℤ) = (2 : ℤ) ^ k - (-1 : ℤ) ^ k := by
  simpa using Nat.three_mul_cast_jacobsthal_eq ℤ k

/-- Integer Binet formula `J_k = (2 ^ k - (-1) ^ k) / 3` for all `k : ℕ`. -/
theorem jacobsthal_eq_binet_int (k : ℕ) :
    (Nat.jacobsthal k : ℤ) = ((2 : ℤ) ^ k - (-1 : ℤ) ^ k) / 3 := by
  rw [← three_mul_jacobsthal_int k, Int.mul_ediv_cancel_left _ (by decide)]

/-- Rational Binet formula `J_k = (2 ^ k - (-1) ^ k) / 3` for all `k : ℕ`. -/
theorem jacobsthal_eq_binet_rat (k : ℕ) :
    (Nat.jacobsthal k : ℚ) = ((2 : ℚ) ^ k - (-1 : ℚ) ^ k) / 3 := by
  have h := Nat.three_mul_cast_jacobsthal_eq ℚ k
  linarith

/-- Positivity of the Jacobsthal sequence: `0 < J_k` for every `k ≥ 1`. -/
theorem jacobsthal_pos {k : ℕ} (hk : 1 ≤ k) : 0 < Nat.jacobsthal k := by
  induction k using Nat.twoStepInduction with
  | zero => omega
  | one => rw [Nat.jacobsthal_one]; decide
  | more m _ ih1 =>
    rw [Nat.jacobsthal_add_two]
    have h1 := ih1 (by omega)
    omega

/-- Every Jacobsthal number `J_k` with `k ≥ 1` is odd. -/
theorem odd_jacobsthal {k : ℕ} (hk : 1 ≤ k) : Odd (Nat.jacobsthal k) := by
  have h := three_mul_jacobsthal_int k
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hpow : (-1 : ℤ) ^ (m + 1) = 1 ∨ (-1 : ℤ) ^ (m + 1) = -1 := by
    rcases Nat.even_or_odd (m + 1) with ⟨r, hr⟩ | ⟨r, hr⟩
    · left
      rw [hr, ← two_mul, pow_mul]
      norm_num
    · right
      rw [hr, pow_add, pow_mul]
      norm_num
  have h2 : (2 : ℤ) ^ (m + 1) = 2 * (2 : ℤ) ^ m := by ring
  rw [h2] at h
  rcases hpow with hp | hp <;> rw [hp] at h <;> rw [Nat.odd_iff] <;> omega

/-- Consecutive Jacobsthal numbers `J_k` and `J_{k+1}` are coprime for all `k : ℕ`. -/
theorem coprime_jacobsthal_succ (k : ℕ) :
    Nat.Coprime (Nat.jacobsthal k) (Nat.jacobsthal (k + 1)) := by
  induction k with
  | zero =>
    rw [Nat.jacobsthal_zero, Nat.jacobsthal_one]
    exact (Nat.coprime_zero_left 1).mpr rfl
  | succ k ih =>
    rw [show k + 1 + 1 = k + 2 from rfl, Nat.jacobsthal_add_two, Nat.coprime_self_add_right]
    refine Nat.Coprime.mul_right ?_ ih.symm
    exact (odd_jacobsthal (by omega : 1 ≤ k + 1)).coprime_two_right

/-- Jacobsthal numbers `J_k` and `J_{k+2}` are coprime for all `k : ℕ`. -/
theorem coprime_jacobsthal_add_two (k : ℕ) :
    Nat.Coprime (Nat.jacobsthal k) (Nat.jacobsthal (k + 2)) := by
  rw [Nat.jacobsthal_add_two, add_comm, mul_comm 2, Nat.coprime_mul_left_add_right]
  exact coprime_jacobsthal_succ k

/-- For every `k ≥ 1`, `gcd(J_k, J_{k+1}) = 1` and `gcd(J_k, J_{k+2}) = 1`. -/
theorem jacobsthal_gcd_eq_one {k : ℕ} (hk : 1 ≤ k) :
    Nat.gcd (Nat.jacobsthal k) (Nat.jacobsthal (k + 1)) = 1 ∧
      Nat.gcd (Nat.jacobsthal k) (Nat.jacobsthal (k + 2)) = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact ⟨(coprime_jacobsthal_succ (m + 1)).gcd_eq_one,
    (coprime_jacobsthal_add_two (m + 1)).gcd_eq_one⟩

private lemma int_dvd_of_nat_coprime {a b c : ℕ} (hcop : Nat.Coprime a b)
    (hdvd : (a : ℤ) ∣ (b : ℤ) * (c : ℤ)) : (a : ℤ) ∣ (c : ℤ) := by
  have h : (a : ℤ) ∣ ((b * c : ℕ) : ℤ) := by
    push_cast
    exact hdvd
  exact Int.natCast_dvd_natCast.mpr (hcop.dvd_of_dvd_mul_left (Int.natCast_dvd_natCast.mp h))

private lemma dvd_korselt_component {m a b c : ℕ} (ha : Odd a)
    (hdvd : a ∣ (2 ^ m * a + 1) * (2 ^ m * b + 1) * (2 ^ m * c + 1) - 1) :
    (a : ℤ) ∣ (b : ℤ) + c + (2 : ℤ) ^ m * b * c := by
  have hexp : (2 ^ m * a + 1) * (2 ^ m * b + 1) * (2 ^ m * c + 1) - 1 =
      2 ^ m * ((a + b + c) + 2 ^ m * (a * b + a * c + b * c) +
        2 ^ m * 2 ^ m * a * b * c) := by
    have hge : 1 ≤ (2 ^ m * a + 1) * (2 ^ m * b + 1) * (2 ^ m * c + 1) :=
      Nat.succ_le_of_lt (by positivity)
    zify [hge]
    ring
  rw [hexp] at hdvd
  have hcop : Nat.Coprime a (2 ^ m) := ha.coprime_two_right.pow_right m
  have hdiv := hcop.dvd_of_dvd_mul_left hdvd
  have hdivZ : (a : ℤ) ∣ ((a + b + c + 2 ^ m * (a * b + a * c + b * c) +
      2 ^ m * 2 ^ m * a * b * c : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hdiv
  have hdecomp : ((a + b + c + 2 ^ m * (a * b + a * c + b * c) +
      2 ^ m * 2 ^ m * a * b * c : ℕ) : ℤ) =
      (a : ℤ) * (1 + 2 ^ m * (b + c) + 2 ^ m * 2 ^ m * b * c) +
        ((b : ℤ) + c + (2 : ℤ) ^ m * b * c) := by
    push_cast
    ring
  rw [hdecomp] at hdivZ
  exact (Int.dvd_add_right ⟨_, rfl⟩).mp hdivZ

/-- Necessary Korselt divisibility conditions for a product of three primes of the form
`(2 ^ m * J_t + 1) * (2 ^ m * J_{t+1} + 1) * (2 ^ m * J_{t+2} + 1)` to be Carmichael. -/
theorem korselt_jacobsthal_dvd {m t : ℕ} (hm : 1 ≤ m) (ht : 1 ≤ t)
    (hp1 : Nat.Prime (2 ^ m * Nat.jacobsthal t + 1))
    (hp2 : Nat.Prime (2 ^ m * Nat.jacobsthal (t + 1) + 1))
    (hp3 : Nat.Prime (2 ^ m * Nat.jacobsthal (t + 2) + 1))
    (hN : Nat.IsCarmichael
      ((2 ^ m * Nat.jacobsthal t + 1) * (2 ^ m * Nat.jacobsthal (t + 1) + 1) *
        (2 ^ m * Nat.jacobsthal (t + 2) + 1))) :
    ((Nat.jacobsthal t : ℤ) ∣ (-1 : ℤ) ^ t * (2 : ℤ) ^ m + 2) ∧
      ((Nat.jacobsthal (t + 1) : ℤ) ∣ 3 - (-1 : ℤ) ^ t * (2 : ℤ) ^ m) ∧
      ((Nat.jacobsthal (t + 2) : ℤ) ∣ 1 - (-1 : ℤ) ^ t * (2 : ℤ) ^ (m - 1)) := by
  set k1 := Nat.jacobsthal t
  set k2 := Nat.jacobsthal (t + 1)
  set k3 := Nat.jacobsthal (t + 2)
  set p1 := 2 ^ m * k1 + 1
  set p2 := 2 ^ m * k2 + 1
  set p3 := 2 ^ m * k3 + 1
  have hrec : (k3 : ℤ) = (k2 : ℤ) + 2 * (k1 : ℤ) := by
    change (Nat.jacobsthal (t + 2) : ℤ) = (Nat.jacobsthal (t + 1) : ℤ) + 2 * (Nat.jacobsthal t : ℤ)
    rw [Nat.jacobsthal_add_two]
    push_cast
    rfl
  have hb0 : (3 : ℤ) * (k1 : ℤ) = (2 : ℤ) ^ t - (-1 : ℤ) ^ t :=
    three_mul_jacobsthal_int t
  have hb1 : (3 : ℤ) * (k2 : ℤ) = 2 * (2 : ℤ) ^ t + (-1 : ℤ) ^ t := by
    have h := three_mul_jacobsthal_int (t + 1)
    rw [pow_succ', pow_succ'] at h
    linarith
  have hb2 : (3 : ℤ) * (k3 : ℤ) = 4 * (2 : ℤ) ^ t - (-1 : ℤ) ^ t := by
    have h := three_mul_jacobsthal_int (t + 2)
    rw [pow_add, pow_add] at h
    norm_num at h
    linarith
  have hk1_odd : Odd k1 := odd_jacobsthal ht
  have hk2_odd : Odd k2 := odd_jacobsthal (by omega : 1 ≤ t + 1)
  have hk3_odd : Odd k3 := odd_jacobsthal (by omega : 1 ≤ t + 2)
  have hdvd1 : (k1 : ℤ) ∣ (k2 : ℤ) + k3 + (2 : ℤ) ^ m * k2 * k3 := by
    have hp := hN.prime_sub_one_dvd hp1 ⟨p2 * p3, by ring⟩
    rw [Nat.add_sub_cancel] at hp
    exact dvd_korselt_component hk1_odd (dvd_of_mul_left_dvd hp)
  have hdvd2 : (k2 : ℤ) ∣ (k1 : ℤ) + k3 + (2 : ℤ) ^ m * k1 * k3 := by
    have hp := hN.prime_sub_one_dvd hp2 (dvd_mul_of_dvd_left (dvd_mul_left p2 p1) p3)
    rw [Nat.add_sub_cancel] at hp
    have hp' : 2 ^ m * k2 ∣ p2 * p1 * p3 - 1 := by
      simpa only [show p2 * p1 * p3 = p1 * p2 * p3 by ring] using hp
    exact dvd_korselt_component hk2_odd (dvd_of_mul_left_dvd hp')
  have hdvd3 : (k3 : ℤ) ∣ (k1 : ℤ) + k2 + (2 : ℤ) ^ m * k1 * k2 := by
    have hp := hN.prime_sub_one_dvd hp3 (dvd_mul_left p3 (p1 * p2))
    rw [Nat.add_sub_cancel] at hp
    have hp' : 2 ^ m * k3 ∣ p3 * p1 * p2 - 1 := by
      simpa only [show p3 * p1 * p2 = p1 * p2 * p3 by ring] using hp
    exact dvd_korselt_component hk3_odd (dvd_of_mul_left_dvd hp')
  have h1_step : (k1 : ℤ) ∣ (2 : ℤ) ^ m * k2 + 2 := by
    have hrew : (k2 : ℤ) + k3 + (2 : ℤ) ^ m * k2 * k3 =
        (k1 : ℤ) * (2 + 2 * (2 : ℤ) ^ m * k2) + (k2 : ℤ) * ((2 : ℤ) ^ m * k2 + 2) := by
      rw [hrec]
      ring
    rw [hrew] at hdvd1
    have hmul : (k1 : ℤ) ∣ (k2 : ℤ) * ((2 ^ m * k2 + 2 : ℕ) : ℤ) := by
      push_cast
      exact (Int.dvd_add_right ⟨_, rfl⟩).mp hdvd1
    have hres := int_dvd_of_nat_coprime (coprime_jacobsthal_succ t) hmul
    push_cast at hres
    exact hres
  have h1 : (k1 : ℤ) ∣ (-1 : ℤ) ^ t * (2 : ℤ) ^ m + 2 := by
    have h3 : (3 : ℤ) * (k1 : ℤ) ∣ (3 : ℤ) * ((2 : ℤ) ^ m * k2 + 2) :=
      mul_dvd_mul_left 3 h1_step
    have halg : (3 : ℤ) * ((2 : ℤ) ^ m * (k2 : ℤ) + 2) =
        (3 : ℤ) * (k1 : ℤ) * (2 * (2 : ℤ) ^ m) +
          3 * ((-1 : ℤ) ^ t * (2 : ℤ) ^ m + 2) := by
      have hmul : (2 : ℤ) ^ m * ((3 : ℤ) * (k2 : ℤ)) =
          (2 : ℤ) ^ m * (2 * (2 : ℤ) ^ t + (-1 : ℤ) ^ t) := by
        rw [hb1]
      calc
        (3 : ℤ) * ((2 : ℤ) ^ m * (k2 : ℤ) + 2)
            = (2 : ℤ) ^ m * ((3 : ℤ) * (k2 : ℤ)) + 6 := by ring
        _ = (2 : ℤ) ^ m * (2 * (2 : ℤ) ^ t + (-1 : ℤ) ^ t) + 6 := by rw [hmul]
        _ = ((2 : ℤ) ^ t - (-1 : ℤ) ^ t) * (2 * (2 : ℤ) ^ m) +
              3 * ((-1 : ℤ) ^ t * (2 : ℤ) ^ m + 2) := by ring
        _ = (3 : ℤ) * (k1 : ℤ) * (2 * (2 : ℤ) ^ m) +
              3 * ((-1 : ℤ) ^ t * (2 : ℤ) ^ m + 2) := by rw [← hb0]
    rw [halg] at h3
    exact Int.dvd_of_mul_dvd_mul_left (by decide) ((Int.dvd_add_right ⟨_, rfl⟩).mp h3)
  have h2_step : (k2 : ℤ) ∣ (2 : ℤ) ^ m * k3 + 3 := by
    have hdvd2' : (k2 : ℤ) ∣ 2 * ((k1 : ℤ) + k3 + (2 : ℤ) ^ m * k1 * k3) :=
      dvd_mul_of_dvd_right hdvd2 2
    have hrew : 2 * ((k1 : ℤ) + k3 + (2 : ℤ) ^ m * k1 * k3) =
        (k2 : ℤ) * (-1 - (2 : ℤ) ^ m * k3) + (k3 : ℤ) * ((2 : ℤ) ^ m * k3 + 3) := by
      have hk1 : 2 * (k1 : ℤ) = (k3 : ℤ) - k2 := by linarith
      calc
        2 * ((k1 : ℤ) + k3 + (2 : ℤ) ^ m * k1 * k3)
            = 2 * (k1 : ℤ) + 2 * k3 + (2 : ℤ) ^ m * (2 * k1) * k3 := by ring
        _ = ((k3 : ℤ) - k2) + 2 * k3 + (2 : ℤ) ^ m * (k3 - k2) * k3 := by rw [hk1]
        _ = (k2 : ℤ) * (-1 - (2 : ℤ) ^ m * k3) + (k3 : ℤ) * ((2 : ℤ) ^ m * k3 + 3) := by ring
    rw [hrew] at hdvd2'
    have hmul : (k2 : ℤ) ∣ (k3 : ℤ) * ((2 ^ m * k3 + 3 : ℕ) : ℤ) := by
      push_cast
      exact (Int.dvd_add_right ⟨_, rfl⟩).mp hdvd2'
    have hres := int_dvd_of_nat_coprime (coprime_jacobsthal_succ (t + 1)) hmul
    push_cast at hres
    exact hres
  have h2 : (k2 : ℤ) ∣ 3 - (-1 : ℤ) ^ t * (2 : ℤ) ^ m := by
    have h3 : (3 : ℤ) * (k2 : ℤ) ∣ (3 : ℤ) * ((2 : ℤ) ^ m * k3 + 3) :=
      mul_dvd_mul_left 3 h2_step
    have halg : (3 : ℤ) * ((2 : ℤ) ^ m * (k3 : ℤ) + 3) =
        (3 : ℤ) * (k2 : ℤ) * (2 * (2 : ℤ) ^ m) +
          3 * (3 - (-1 : ℤ) ^ t * (2 : ℤ) ^ m) := by
      have hmul : (2 : ℤ) ^ m * ((3 : ℤ) * (k3 : ℤ)) =
          (2 : ℤ) ^ m * (4 * (2 : ℤ) ^ t - (-1 : ℤ) ^ t) := by
        rw [hb2]
      calc
        (3 : ℤ) * ((2 : ℤ) ^ m * (k3 : ℤ) + 3)
            = (2 : ℤ) ^ m * ((3 : ℤ) * (k3 : ℤ)) + 9 := by ring
        _ = (2 : ℤ) ^ m * (4 * (2 : ℤ) ^ t - (-1 : ℤ) ^ t) + 9 := by rw [hmul]
        _ = (2 * (2 : ℤ) ^ t + (-1 : ℤ) ^ t) * (2 * (2 : ℤ) ^ m) +
              3 * (3 - (-1 : ℤ) ^ t * (2 : ℤ) ^ m) := by ring
        _ = (3 : ℤ) * (k2 : ℤ) * (2 * (2 : ℤ) ^ m) +
              3 * (3 - (-1 : ℤ) ^ t * (2 : ℤ) ^ m) := by rw [← hb1]
    rw [halg] at h3
    exact Int.dvd_of_mul_dvd_mul_left (by decide) ((Int.dvd_add_right ⟨_, rfl⟩).mp h3)
  have h3_step : (k3 : ℤ) ∣ 2 * (2 : ℤ) ^ m * k1 + 1 := by
    have hrew : (k1 : ℤ) + k2 + (2 : ℤ) ^ m * k1 * k2 =
        (k3 : ℤ) * (1 + (2 : ℤ) ^ m * k1) - (k1 : ℤ) * (2 * (2 : ℤ) ^ m * k1 + 1) := by
      have hk2 : (k2 : ℤ) = (k3 : ℤ) - 2 * k1 := by linarith
      calc
        (k1 : ℤ) + k2 + (2 : ℤ) ^ m * k1 * k2
            = k1 + ((k3 : ℤ) - 2 * k1) + (2 : ℤ) ^ m * k1 * (k3 - 2 * k1) := by rw [hk2]
        _ = (k3 : ℤ) * (1 + (2 : ℤ) ^ m * k1) - (k1 : ℤ) * (2 * (2 : ℤ) ^ m * k1 + 1) := by ring
    rw [hrew] at hdvd3
    have hmul : (k3 : ℤ) ∣ (k1 : ℤ) * ((2 * 2 ^ m * k1 + 1 : ℕ) : ℤ) := by
      have hsub := dvd_sub (dvd_mul_right (k3 : ℤ) (1 + (2 : ℤ) ^ m * k1)) hdvd3
      rw [sub_sub_cancel] at hsub
      push_cast
      exact hsub
    have hres := int_dvd_of_nat_coprime (coprime_jacobsthal_add_two t).symm hmul
    push_cast at hres
    exact hres
  have h3 : (k3 : ℤ) ∣ 1 - (-1 : ℤ) ^ t * (2 : ℤ) ^ (m - 1) := by
    have h3d : (3 : ℤ) * (k3 : ℤ) ∣ (3 : ℤ) * (2 * (2 : ℤ) ^ m * k1 + 1) :=
      mul_dvd_mul_left 3 h3_step
    have hm_pow : (2 : ℤ) ^ m = 2 * (2 : ℤ) ^ (m - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hm]
    have halg : (3 : ℤ) * (2 * (2 : ℤ) ^ m * (k1 : ℤ) + 1) =
        (3 : ℤ) * (k3 : ℤ) * (2 : ℤ) ^ (m - 1) +
          3 * (1 - (-1 : ℤ) ^ t * (2 : ℤ) ^ (m - 1)) := by
      have hmul : 2 * (2 : ℤ) ^ m * ((3 : ℤ) * (k1 : ℤ)) =
          4 * (2 : ℤ) ^ (m - 1) * ((2 : ℤ) ^ t - (-1 : ℤ) ^ t) := by
        rw [hm_pow, hb0]
        ring
      calc
        (3 : ℤ) * (2 * (2 : ℤ) ^ m * (k1 : ℤ) + 1)
            = 2 * (2 : ℤ) ^ m * ((3 : ℤ) * (k1 : ℤ)) + 3 := by ring
        _ = 4 * (2 : ℤ) ^ (m - 1) * ((2 : ℤ) ^ t - (-1 : ℤ) ^ t) + 3 := by rw [hmul]
        _ = (4 * (2 : ℤ) ^ t - (-1 : ℤ) ^ t) * (2 : ℤ) ^ (m - 1) +
              3 * (1 - (-1 : ℤ) ^ t * (2 : ℤ) ^ (m - 1)) := by ring
        _ = (3 : ℤ) * (k3 : ℤ) * (2 : ℤ) ^ (m - 1) +
              3 * (1 - (-1 : ℤ) ^ t * (2 : ℤ) ^ (m - 1)) := by rw [← hb2]
    rw [halg] at h3d
    exact Int.dvd_of_mul_dvd_mul_left (by decide) ((Int.dvd_add_right ⟨_, rfl⟩).mp h3d)
  exact ⟨h1, h2, h3⟩

end Papers.arxiv_2610_26065
