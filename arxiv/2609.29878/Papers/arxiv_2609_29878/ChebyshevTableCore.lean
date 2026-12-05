module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Guoqing Wang, "Disproving Conjectures on the Davenport and Narkiewicz Constants",
arXiv:2609.29878v5, https://arxiv.org/abs/2609.29878v5.
Original paper copyright (c) 2026 Guoqing Wang, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Mathlib.NumberTheory.Chebyshev
public import Papers.arxiv_2609_29878.ChebyshevInterval

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Soundness Engine for Certified Rational Chebyshev $\psi(x)$ Tables (`arXiv:2609.29878`)

Proves the real-analysis soundness theorem (`checkSeg_sound`) for the computable
rational-interval upper bound `lamUp` and segment verifier `checkSeg` defined in
`ChebyshevInterval`, used to discharge the finite range $[2, 458752)$ for `\label{ub:lem:lcm}`
in Guoqing Wang, *Disproving Conjectures on the Davenport and Narkiewicz Constants*
(`arXiv:2609.29878`).

## Main declarations

- `Papers.«arxiv-2609.29878».checkSeg_sound`

## Source correspondence

`arXiv:2609.29878`
(`Disproving_Conjectures_on_the_Davenport_and_Narkiewicz_Constants-for_Arxiv-11-2.tex`):
- Section 6 (`\label{ub:lem:lcm}`, lines 1362–1376): finite-range verification on $[2, e^{13})$.
-/

public section

namespace Papers.arxiv_2609_29878

private lemma floorLog2Small_spec {p : ℕ} (hp2 : 2 ≤ p) (hp_le : p ≤ 458752) :
    let b := floorLog2Small p
    b ≤ 18 ∧ 2 ^ b ≤ p ∧ p < 2 ^ (b + 1) := by
  dsimp only
  rw [floorLog2Small_def]
  split_ifs <;> refine ⟨by omega, by norm_num; omega, by norm_num; omega⟩

private lemma fpStep_spec {p k : ℕ} (st : ℕ × ℕ)
    (hx_lt : st.2 < 8589934592)
    (hinv : (p : ℝ) ^ (2 ^ k) ≤ (2 : ℝ) ^ st.1 * ((st.2 : ℝ) / 4294967296)) :
    (fpStep st).2 < 8589934592 ∧
      (p : ℝ) ^ (2 ^ (k + 1)) ≤ (2 : ℝ) ^ (fpStep st).1 * (((fpStep st).2 : ℝ) / 4294967296) := by
  rw [fpStep_def]
  dsimp only
  set sq : ℕ := st.2 * st.2 / 4294967296 + 1
  have hsq_lt : sq ≤ 17179869181 := by
    have hmul : st.2 * st.2 ≤ 8589934591 * 8589934591 := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hsq_geR : ((st.2 : ℝ) / 4294967296) ^ 2 ≤ (sq : ℝ) / 4294967296 := by
    have hnat : st.2 * st.2 < sq * 4294967296 := by
      have hrem := Nat.lt_div_mul_add (by norm_num : 0 < 4294967296) (a := st.2 * st.2)
      omega
    have hR : (st.2 : ℝ) * (st.2 : ℝ) ≤ (sq : ℝ) * 4294967296 := by exact_mod_cast hnat.le
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hpow_step : (p : ℝ) ^ (2 ^ (k + 1)) ≤ (2 : ℝ) ^ (2 * st.1) * ((sq : ℝ) / 4294967296) := by
    have h1 : (p : ℝ) ^ (2 ^ (k + 1)) = ((p : ℝ) ^ (2 ^ k)) ^ 2 := by
      rw [← pow_mul, ← pow_succ]
    have h2 : ((p : ℝ) ^ (2 ^ k)) ^ 2 ≤
        (2 : ℝ) ^ (2 * st.1) * ((st.2 : ℝ) / 4294967296) ^ 2 := by
      calc ((p : ℝ) ^ (2 ^ k)) ^ 2
        _ ≤ ((2 : ℝ) ^ st.1 * ((st.2 : ℝ) / 4294967296)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hinv 2
        _ = (2 : ℝ) ^ (2 * st.1) * ((st.2 : ℝ) / 4294967296) ^ 2 := by
            rw [mul_pow, ← pow_mul, mul_comm st.1 2]
    calc (p : ℝ) ^ (2 ^ (k + 1))
      _ = ((p : ℝ) ^ (2 ^ k)) ^ 2 := h1
      _ ≤ (2 : ℝ) ^ (2 * st.1) * ((st.2 : ℝ) / 4294967296) ^ 2 := h2
      _ ≤ (2 : ℝ) ^ (2 * st.1) * ((sq : ℝ) / 4294967296) :=
          mul_le_mul_of_nonneg_left hsq_geR (by positivity)
  split_ifs with hge
  · refine ⟨by omega, ?_⟩
    have hsq_halfR : (sq : ℝ) ≤ 2 * ((sq / 2 + 1 : ℕ) : ℝ) := by
      have hnat : sq ≤ 2 * (sq / 2 + 1) := by omega
      exact_mod_cast hnat
    have hpow2 : (2 : ℝ) ^ (2 * st.1 + 1) = (2 : ℝ) ^ (2 * st.1) * 2 := pow_succ _ _
    rw [hpow2]
    calc (p : ℝ) ^ (2 ^ (k + 1))
      _ ≤ (2 : ℝ) ^ (2 * st.1) * ((sq : ℝ) / 4294967296) := hpow_step
      _ ≤ (2 : ℝ) ^ (2 * st.1) * ((2 * ((sq / 2 + 1 : ℕ) : ℝ)) / 4294967296) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsq_halfR (by positivity))
            (by positivity)
      _ = (2 : ℝ) ^ (2 * st.1) * 2 * (((sq / 2 + 1 : ℕ) : ℝ) / 4294967296) := by ring
  · exact ⟨by omega, hpow_step⟩

private lemma fpStep_iterate_spec {p : ℕ} (st₀ : ℕ × ℕ)
    (hx_lt : st₀.2 < 8589934592)
    (hinv₀ : (p : ℝ) ≤ (2 : ℝ) ^ st₀.1 * ((st₀.2 : ℝ) / 4294967296)) :
    ∀ k : ℕ,
      (Nat.iterate fpStep k st₀).2 < 8589934592 ∧
      (p : ℝ) ^ (2 ^ k) ≤
        (2 : ℝ) ^ (Nat.iterate fpStep k st₀).1 * (((Nat.iterate fpStep k st₀).2 : ℝ) / 4294967296)
  | 0 => by simpa using ⟨hx_lt, hinv₀⟩
  | k + 1 => by
      rw [Function.iterate_succ_apply']
      obtain ⟨hxk, hinvk⟩ := fpStep_iterate_spec st₀ hx_lt hinv₀ k
      exact fpStep_spec (Nat.iterate fpStep k st₀) hxk hinvk

private lemma fpIterate_eq_iterate : ∀ (k : ℕ) (st : ℕ × ℕ),
    fpIterate k st = Nat.iterate fpStep k st
  | 0, _ => by rw [fpIterate_zero]; rfl
  | k + 1, st => by
      rw [fpIterate_succ, fpIterate_eq_iterate k (fpStep st), Function.iterate_succ_apply]

private lemma log_le_logPrimeUp_small {p : ℕ} (hp2 : 2 ≤ p) (hp_le : p ≤ 458752) :
    let b := floorLog2Small p
    let st := fpIterate 16 (b, p * 2 ^ (32 - b))
    Real.log (p : ℝ) ≤
      ((((st.1 + 1) * 693147181 + 65535) / 65536 : ℕ) : ℝ) / 1000000000 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  obtain ⟨hb_le, _, hp_lt_2b1⟩ := floorLog2Small_spec hp2 hp_le
  set b : ℕ := floorLog2Small p
  set x₀ : ℕ := p * 2 ^ (32 - b)
  have hx₀_lt : x₀ < 8589934592 := by
    have h1 : x₀ < 2 ^ (b + 1) * 2 ^ (32 - b) :=
      Nat.mul_lt_mul_of_pos_right hp_lt_2b1 (by positivity)
    rw [← pow_add, show b + 1 + (32 - b) = 33 by omega] at h1
    exact lt_of_lt_of_le h1 (by norm_num)
  have hinv₀ : (p : ℝ) ≤ (2 : ℝ) ^ b * ((x₀ : ℝ) / 4294967296) := by
    have hpow : (2 : ℝ) ^ b * (2 : ℝ) ^ (32 - b) = 4294967296 := by
      rw [← pow_add, show b + (32 - b) = 32 by omega]; norm_num
    have hx₀R : (x₀ : ℝ) = (p : ℝ) * (2 : ℝ) ^ (32 - b) := by
      simp only [x₀]; push_cast; rfl
    rw [hx₀R]
    have heq : (2 : ℝ) ^ b * ((p : ℝ) * (2 : ℝ) ^ (32 - b) / 4294967296) = (p : ℝ) := by
      calc (2 : ℝ) ^ b * ((p : ℝ) * (2 : ℝ) ^ (32 - b) / 4294967296)
        _ = (p : ℝ) * ((2 : ℝ) ^ b * (2 : ℝ) ^ (32 - b)) / 4294967296 := by ring
        _ = (p : ℝ) * 4294967296 / 4294967296 := by rw [hpow]
        _ = (p : ℝ) := by ring
    exact heq.ge
  obtain ⟨hx16, hinv16⟩ := fpStep_iterate_spec (b, x₀) hx₀_lt hinv₀ 16
  set st : ℕ × ℕ := fpIterate 16 (b, x₀)
  have hst_eq : st = Nat.iterate fpStep 16 (b, x₀) := fpIterate_eq_iterate 16 (b, x₀)
  rw [← hst_eq] at hx16 hinv16
  have hx16_div : (st.2 : ℝ) / 4294967296 ≤ 2 := by
    have hx16R : (st.2 : ℝ) ≤ 8589934592 := by exact_mod_cast hx16.le
    linarith
  have hp_pow_leR : (p : ℝ) ^ (65536 : ℕ) ≤ (2 : ℝ) ^ (st.1 + 1) := by
    have hpow16 : (2 : ℕ) ^ 16 = 65536 := by norm_num
    rw [← hpow16, pow_succ]
    calc (p : ℝ) ^ (2 ^ 16)
      _ ≤ (2 : ℝ) ^ st.1 * ((st.2 : ℝ) / 4294967296) := hinv16
      _ ≤ (2 : ℝ) ^ st.1 * 2 := mul_le_mul_of_nonneg_left hx16_div (by positivity)
  have hlog_le : (65536 : ℝ) * Real.log (p : ℝ) ≤ ((st.1 + 1 : ℕ) : ℝ) * Real.log 2 := by
    have h1 := Real.log_le_log (pow_pos hp_pos 65536) hp_pow_leR
    rw [Real.log_pow, Real.log_pow] at h1
    exact h1
  have hlog2 : Real.log 2 < 693147181 / 1000000000 := by linarith [Real.log_two_lt_d9]
  have hmul : ((st.1 + 1 : ℕ) : ℝ) * Real.log 2 ≤
      ((st.1 + 1 : ℕ) : ℝ) * (693147181 / 1000000000) :=
    mul_le_mul_of_nonneg_left hlog2.le (by positivity)
  generalize hN_def : (st.1 + 1) * 693147181 = N
  have hdiv_lt : N ≤ ((N + 65535) / 65536) * 65536 := by
    have hrem := Nat.lt_div_mul_add (by norm_num : 0 < 65536) (a := N + 65535)
    omega
  have hdivR : (N : ℝ) ≤ (((N + 65535) / 65536 : ℕ) : ℝ) * 65536 := by
    exact_mod_cast hdiv_lt
  have hN_eq : (N : ℝ) = ((st.1 + 1 : ℕ) : ℝ) * 693147181 := by
    rw [← hN_def]; push_cast; ring
  have hcalc : (65536 : ℝ) * Real.log (p : ℝ) ≤
      (((N + 65535) / 65536 : ℕ) : ℝ) * (65536 / 1000000000) := by
    calc (65536 : ℝ) * Real.log (p : ℝ)
      _ ≤ ((st.1 + 1 : ℕ) : ℝ) * Real.log 2 := hlog_le
      _ ≤ ((st.1 + 1 : ℕ) : ℝ) * (693147181 / 1000000000) := hmul
      _ = (N : ℝ) / 1000000000 := by rw [hN_eq]; ring
      _ ≤ (((N + 65535) / 65536 : ℕ) : ℝ) * (65536 / 1000000000) := by linarith
  dsimp only
  rw [hN_def]
  linarith

private lemma log_le_logPrimeUp {p : ℕ} (hp2 : 2 ≤ p) (hp_le : p ≤ 458752) :
    Real.log (p : ℝ) ≤ (logPrimeUp p : ℝ) / 1000000000 := by
  rw [logPrimeUp_def]
  split_ifs with hlt
  · exact log_le_logPrimeUp_small hp2 hp_le
  · have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
    obtain ⟨_, h2b_le, hp_lt_2b1⟩ := floorLog2Small_spec hp2 hp_le
    set b : ℕ := floorLog2Small p
    have h2b_pos : 0 < 2 ^ b := pow_pos (by norm_num) b
    have hq_ge : 128 ≤ (p * 128) / (2 ^ b) := by
      rw [Nat.le_div_iff_mul_le h2b_pos]
      nlinarith
    set m : ℕ := (p * 128) / (2 ^ b) - 128
    have hp_mul_lt : p * 128 < (m + 129) * (2 ^ b) := by
      have hrem := Nat.lt_div_mul_add h2b_pos (a := p * 128)
      have hm_eq : m + 129 = (p * 128) / (2 ^ b) + 1 := by omega
      rw [hm_eq, add_mul, one_mul]
      omega
    have hp_leR : (p : ℝ) ≤ (2 : ℝ) ^ b * (((m + 129 : ℕ) : ℝ) / 128) := by
      have hnatR : (p : ℝ) * 128 ≤ ((m + 129 : ℕ) : ℝ) * (2 : ℝ) ^ b := by
        exact_mod_cast hp_mul_lt.le
      linarith
    have hlog_le : Real.log (p : ℝ) ≤
        (b : ℝ) * Real.log 2 + Real.log (((m + 129 : ℕ) : ℝ) / 128) := by
      have h1 := Real.log_le_log hp_pos hp_leR
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at h1
      exact h1
    have hlog_frac : Real.log (((m + 129 : ℕ) : ℝ) / 128) ≤ ((m + 1 : ℕ) : ℝ) / 128 := by
      have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < ((m + 129 : ℕ) : ℝ) / 128)
      push_cast at h1 ⊢
      linarith
    have hlog2 : Real.log 2 < 693147181 / 1000000000 := by linarith [Real.log_two_lt_d9]
    have hb_mul : (b : ℝ) * Real.log 2 ≤ (b : ℝ) * (693147181 / 1000000000) :=
      mul_le_mul_of_nonneg_left hlog2.le (by positivity)
    set M : ℕ := (m + 1) * 1000000000
    have hdiv_lt : M ≤ ((M + 127) / 128) * 128 := by
      have hrem := Nat.lt_div_mul_add (by norm_num : 0 < 128) (a := M + 127)
      omega
    have hdivR : (M : ℝ) ≤ (((M + 127) / 128 : ℕ) : ℝ) * 128 := by exact_mod_cast hdiv_lt
    have hM_eq : (M : ℝ) = ((m + 1 : ℕ) : ℝ) * 1000000000 := by
      simp only [M]; push_cast; ring
    have hm_bound : ((m + 1 : ℕ) : ℝ) / 128 ≤
        (((M + 127) / 128 : ℕ) : ℝ) / 1000000000 := by
      linarith
    push_cast
    linarith

private lemma dvd_prime_pow_self {p a : ℕ} (ha : 1 ≤ a) :
    p ^ a % p = 0 := by
  obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  rw [hb, Nat.pow_succ p b]
  exact Nat.mul_mod_left _ _

private lemma not_dvd_prime_pow {p q a : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    p ^ a % q ≠ 0 := by
  intro hmod
  have hqp : q ∣ p := hq.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero hmod)
  exact hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp hqp).symm

private lemma pow_mod_pow_eq_zero {p K a : ℕ} (h : a ≤ K) : p ^ K % p ^ a = 0 :=
  Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow p h)

private def isSmallPrime29to677 (n : ℕ) : Bool :=
  (29 ≤ n) && (n ≤ 677) &&
  (n % 2 != 0) && (n % 3 != 0) && (n % 5 != 0) && (n % 7 != 0) &&
  (n % 11 != 0) && (n % 13 != 0) && (n % 17 != 0) && (n % 19 != 0) &&
  (n % 23 != 0)

private lemma isSmallPrime29to677_sound {n : ℕ} (h : isSmallPrime29to677 n = true) :
    n.Prime ∧ 29 ≤ n ∧ n ≤ 677 := by
  simp only [isSmallPrime29to677, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hn29, hn677⟩, h2⟩, h3⟩, h5⟩, h7⟩, h11⟩, h13⟩, h17⟩, h19⟩, h23⟩
  refine ⟨?_, hn29, hn677⟩
  by_contra hnp
  have hsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
  have hlt29 : n.minFac < 29 := by nlinarith
  have hmp : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hdvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hge2 := hmp.two_le
  interval_cases hm : n.minFac <;>
    (try exact absurd hmp (by decide)) <;>
    (have hmod0 : n % _ = 0 := Nat.mod_eq_zero_of_dvd hdvd; omega)

private lemma isSmallPrime29to677_of_prime {p : ℕ} (hp : p.Prime)
    (hp29 : 29 ≤ p) (hp677 : p ≤ 677) : isSmallPrime29to677 p = true := by
  have hndvd : ∀ q : ℕ, q.Prime → q ≤ 23 → p % q ≠ 0 := fun q hq hq23 hmod ↦ by
    have hqp : q ∣ p := Nat.dvd_of_mod_eq_zero hmod
    have := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
    omega
  simp only [isSmallPrime29to677, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp29, hp677⟩,
    hndvd 2 (by decide) (by omega)⟩, hndvd 3 (by decide) (by omega)⟩,
    hndvd 5 (by decide) (by omega)⟩, hndvd 7 (by decide) (by omega)⟩,
    hndvd 11 (by decide) (by omega)⟩, hndvd 13 (by decide) (by omega)⟩,
    hndvd 17 (by decide) (by omega)⟩, hndvd 19 (by decide) (by omega)⟩,
    hndvd 23 (by decide) (by omega)⟩

private def listStrictInc (prev : ℕ) : List ℕ → Bool
  | [] => true
  | x :: xs => decide (prev < x) && listStrictInc x xs

private lemma listStrictInc_sound :
    ∀ (prev : ℕ) (L : List ℕ), listStrictInc prev L = true →
      L.Pairwise (· < ·) ∧ ∀ q ∈ L, prev < q
  | _, [], _ => ⟨List.Pairwise.nil, by simp⟩
  | prev, x :: xs, h => by
      simp only [listStrictInc, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨hpw, hall⟩ := listStrictInc_sound x xs h.2
      refine ⟨List.pairwise_cons.mpr ⟨fun q hq ↦ hall q hq, hpw⟩, fun q hq ↦ ?_⟩
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact h.1
      · exact h.1.trans (hall q hq')

private def covSmallPrimes29to677 (fuel lo hi : ℕ) : Bool :=
  if hi ≤ lo then true
  else if lo + 1 == hi then !isSmallPrime29to677 lo || smallPrimes29to677.elem lo
  else match fuel with
    | 0 => false
    | fuel + 1 =>
        let mid := (lo + hi) / 2
        covSmallPrimes29to677 fuel lo mid && covSmallPrimes29to677 fuel mid hi

private lemma covSmallPrimes29to677_sound :
    ∀ (fuel lo hi : ℕ), covSmallPrimes29to677 fuel lo hi = true →
      ∀ m, lo ≤ m → m < hi → (!isSmallPrime29to677 m || smallPrimes29to677.elem m) = true
  | fuel, lo, hi, h, m, hm_lo, hm_hi => by
      have hne : ¬ hi ≤ lo := by omega
      cases fuel with
      | zero =>
          unfold covSmallPrimes29to677 at h
          simp only [hne, ite_false] at h
          split_ifs at h with heq
          have hmeq : m = lo := by simp only [beq_iff_eq] at heq; omega
          subst hmeq; exact h
      | succ fuel =>
          unfold covSmallPrimes29to677 at h
          simp only [hne, ite_false] at h
          split_ifs at h with heq
          · have hmeq : m = lo := by simp only [beq_iff_eq] at heq; omega
            subst hmeq; exact h
          · simp only [Bool.and_eq_true] at h
            set mid := (lo + hi) / 2
            by_cases hm : m < mid
            · exact covSmallPrimes29to677_sound fuel lo mid h.1 m hm_lo hm
            · exact covSmallPrimes29to677_sound fuel mid hi h.2 m (by omega) hm_hi

private lemma smallPrimes29to677_inc : listStrictInc 0 smallPrimes29to677 = true := by decide

private lemma smallPrimes29to677_all :
    smallPrimes29to677.all isSmallPrime29to677 = true := by decide

private lemma smallPrimes29to677_cov :
    covSmallPrimes29to677 10 29 678 = true := by decide

private lemma smallPrimes29to677_prod : smallPrimes29to677.prod = prim29to677 := rfl

private lemma smallPrimes29to677_spec :
    smallPrimes29to677.Pairwise (· < ·) ∧
      ∀ q ∈ smallPrimes29to677, q.Prime ∧ 29 ≤ q ∧ q ≤ 677 := by
  refine ⟨(listStrictInc_sound 0 smallPrimes29to677 smallPrimes29to677_inc).1, fun q hq ↦ ?_⟩
  exact isSmallPrime29to677_sound (List.all_eq_true.mp smallPrimes29to677_all q hq)

private lemma mem_smallPrimes29to677_of_prime {p : ℕ} (hp : p.Prime)
    (hp29 : 29 ≤ p) (hp677 : p ≤ 677) : p ∈ smallPrimes29to677 := by
  have hmem := covSmallPrimes29to677_sound 10 29 678 smallPrimes29to677_cov p hp29 (by omega)
  have hsm : isSmallPrime29to677 p = true := isSmallPrime29to677_of_prime hp hp29 hp677
  simp only [hsm, Bool.not_true, Bool.false_or, List.elem_eq_mem, decide_eq_true_eq] at hmem
  exact hmem

private lemma coprime_list_prod_right {x : ℕ} :
    ∀ {L : List ℕ}, (∀ q ∈ L, Nat.Coprime x q) → Nat.Coprime x L.prod
  | [], _ => Nat.coprime_one_right x
  | y :: ys, h => by
      rw [List.prod_cons]
      exact (h y List.mem_cons_self).mul_right
        (coprime_list_prod_right fun q hq ↦ h q (List.mem_cons_of_mem y hq))

private lemma not_sq_dvd_prod_of_pairwise_prime :
    ∀ (L : List ℕ), L.Pairwise (· < ·) → (∀ q ∈ L, q.Prime) → ∀ p ∈ L, ¬ p * p ∣ L.prod
  | [], _, _, _, hp => by cases hp
  | x :: xs, hpw, hpr, p, hp_mem => by
      rw [List.pairwise_cons] at hpw
      have hxP : x.Prime := hpr x List.mem_cons_self
      have hxsP : ∀ q ∈ xs, q.Prime := fun q hq ↦ hpr q (List.mem_cons_of_mem x hq)
      rcases List.mem_cons.mp hp_mem with rfl | htail
      · intro hdvd
        rw [List.prod_cons] at hdvd
        have hp_dvd_xs : p ∣ xs.prod := (Nat.mul_dvd_mul_iff_left hxP.pos).mp hdvd
        have hcop : Nat.Coprime p xs.prod := coprime_list_prod_right fun q hq ↦
          (Nat.coprime_primes hxP (hxsP q hq)).mpr (hpw.1 q hq).ne
        exact hxP.not_dvd_one (hcop.symm ▸ Nat.dvd_gcd hp_dvd_xs dvd_rfl)
      · intro hdvd
        rw [List.prod_cons] at hdvd
        have hpP : p.Prime := hxsP p htail
        have hcop_x : Nat.Coprime (p * p) x :=
          Nat.Coprime.mul_left ((Nat.coprime_primes hpP hxP).mpr (hpw.1 p htail).ne')
            ((Nat.coprime_primes hpP hxP).mpr (hpw.1 p htail).ne')
        exact not_sq_dvd_prod_of_pairwise_prime xs hpw.2 hxsP p htail
          (hcop_x.dvd_of_dvd_mul_left hdvd)

private lemma gcd_prime_pow_prim29to677 {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a)
    (hp29 : 29 ≤ p) (hp677 : p ≤ 677) : Nat.gcd (p ^ a) prim29to677 = p := by
  have hp_mem : p ∈ smallPrimes29to677 := mem_smallPrimes29to677_of_prime hp hp29 hp677
  have hp_dvd_prim : p ∣ prim29to677 := by
    rw [← smallPrimes29to677_prod]
    exact List.dvd_prod hp_mem
  have hp_dvd_pa : p ∣ p ^ a := dvd_pow_self p (by omega)
  have hp_dvd_g : p ∣ Nat.gcd (p ^ a) prim29to677 := Nat.dvd_gcd hp_dvd_pa hp_dvd_prim
  rcases (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_left (p ^ a) prim29to677) with
    ⟨k, _, hk_eq⟩
  rcases Nat.lt_trichotomy k 1 with hk0 | hk1 | hk2
  · have : k = 0 := by omega
    subst this
    rw [pow_zero] at hk_eq
    rw [hk_eq] at hp_dvd_g
    exact absurd hp_dvd_g hp.not_dvd_one
  · rw [hk1, pow_one] at hk_eq
    exact hk_eq
  · have hsq_dvd_g : p * p ∣ Nat.gcd (p ^ a) prim29to677 := by
      rw [hk_eq, ← sq]
      exact Nat.pow_dvd_pow p hk2
    have hsq_dvd_prim : p * p ∣ smallPrimes29to677.prod := by
      rw [smallPrimes29to677_prod]
      exact hsq_dvd_g.trans (Nat.gcd_dvd_right (p ^ a) prim29to677)
    exact absurd hsq_dvd_prim
      (not_sq_dvd_prod_of_pairwise_prime smallPrimes29to677 smallPrimes29to677_spec.1
        (fun q hq ↦ (smallPrimes29to677_spec.2 q hq).1) p hp_mem)

private lemma coprime_prime_pow_prim29to677 {p a : ℕ} (hp : p.Prime) (hp677 : 677 < p) :
    Nat.gcd (p ^ a) prim29to677 = 1 := by
  rw [← smallPrimes29to677_prod]
  change Nat.Coprime (p ^ a) smallPrimes29to677.prod
  refine Nat.Coprime.pow_left a (coprime_list_prod_right fun q hq ↦ ?_)
  obtain ⟨hqP, _, hq677⟩ := smallPrimes29to677_spec.2 q hq
  exact (Nat.coprime_primes hp hqP).mpr (by omega)

private lemma vonMangoldt_le_lamUp {n : ℕ} (hnN : n ≤ 458752) :
    ArithmeticFunction.vonMangoldt n ≤ (lamUp n : ℝ) / 1000000000 := by
  by_cases hpp : IsPrimePow n
  · rcases hpp with ⟨p, a, hp, ha_pos, rfl⟩
    have ha : 1 ≤ a := ha_pos
    have hpN : Nat.Prime p := Nat.prime_iff.mpr hp
    have ha_ne : a ≠ 0 := by omega
    rw [ArithmeticFunction.vonMangoldt_apply_pow ha_ne,
      ArithmeticFunction.vonMangoldt_apply_prime hpN]
    have hp_le_pa : p ≤ p ^ a := Nat.le_self_pow ha_ne p
    have hpa_ge2 : 2 ≤ p ^ a := hpN.two_le.trans hp_le_pa
    have hlog_p : Real.log (p : ℝ) ≤ (logPrimeUp p : ℝ) / 1000000000 :=
      log_le_logPrimeUp hpN.two_le (hp_le_pa.trans hnN)
    have hlog_pa : Real.log (p : ℝ) ≤ (logPrimeUp (p ^ a) : ℝ) / 1000000000 := by
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpN.pos
      have hleR : (p : ℝ) ≤ ((p ^ a : ℕ) : ℝ) := by exact_mod_cast hp_le_pa
      exact (Real.log_le_log hp_pos hleR).trans (log_le_logPrimeUp hpa_ge2 hnN)
    rw [lamUp_def]
    have hnot_lt2 : ¬ p ^ a < 2 := by omega
    simp only [hnot_lt2, reduceIte]
    have hne : ∀ q : ℕ, q.Prime → p ≠ q → ¬ p ^ a % q = 0 :=
      fun q hq hpq ↦ not_dvd_prime_pow hpN hq hpq
    by_cases hp2 : p = 2
    · subst hp2
      have ha19 : a ≤ 19 := by
        by_contra hgt; push Not at hgt
        have h1 : (2 : ℕ) ^ 20 ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) hgt
        omega
      have hmod : 524288 % 2 ^ a = 0 := by
        rw [show (524288 : ℕ) = 2 ^ 19 by norm_num]
        exact pow_mod_pow_eq_zero ha19
      simp [dvd_prime_pow_self ha, hmod]
      simpa using hlog_p
    by_cases hp3 : p = 3
    · subst hp3
      have ha12 : a ≤ 12 := by
        by_contra hgt; push Not at hgt
        have h1 : (3 : ℕ) ^ 13 ≤ 3 ^ a := Nat.pow_le_pow_right (by omega) hgt
        omega
      have hmod : 531441 % 3 ^ a = 0 := by
        rw [show (531441 : ℕ) = 3 ^ 12 by norm_num]
        exact pow_mod_pow_eq_zero ha12
      simp [hne 2 (by decide) (by omega), dvd_prime_pow_self ha, hmod]
      simpa using hlog_p
    by_cases hp5 : p = 5
    · subst hp5
      have ha9 : a ≤ 9 := by
        by_contra hgt; push Not at hgt
        have h1 : (5 : ℕ) ^ 10 ≤ 5 ^ a := Nat.pow_le_pow_right (by omega) hgt
        omega
      have hmod : 1953125 % 5 ^ a = 0 := by
        rw [show (1953125 : ℕ) = 5 ^ 9 by norm_num]
        exact pow_mod_pow_eq_zero ha9
      simp [hne 2 (by decide) (by omega), hne 3 (by decide) (by omega),
        dvd_prime_pow_self ha, hmod]
      simpa using hlog_p
    by_cases hp7 : p = 7
    · subst hp7
      have ha7 : a ≤ 7 := by
        by_contra hgt; push Not at hgt
        have h1 : (7 : ℕ) ^ 8 ≤ 7 ^ a := Nat.pow_le_pow_right (by omega) hgt
        omega
      have hmod : 823543 % 7 ^ a = 0 := by
        rw [show (823543 : ℕ) = 7 ^ 7 by norm_num]
        exact pow_mod_pow_eq_zero ha7
      simp [hne 2 (by decide) (by omega), hne 3 (by decide) (by omega),
        hne 5 (by decide) (by omega), dvd_prime_pow_self ha, hmod]
      simpa using hlog_p
    by_cases hp11 : p = 11
    · subst hp11
      have ha6 : a ≤ 6 := by
        by_contra hgt; push Not at hgt
        have h1 : (11 : ℕ) ^ 7 ≤ 11 ^ a := Nat.pow_le_pow_right (by omega) hgt
        omega
      have hmod : 1771561 % 11 ^ a = 0 := by
        rw [show (1771561 : ℕ) = 11 ^ 6 by norm_num]
        exact pow_mod_pow_eq_zero ha6
      simp [hne 2 (by decide) (by omega), hne 3 (by decide) (by omega),
        hne 5 (by decide) (by omega), hne 7 (by decide) (by omega),
        dvd_prime_pow_self ha, hmod]
      simpa using hlog_p
    by_cases hp13 : p = 13
    · subst hp13
      have ha6 : a ≤ 6 := by
        by_contra hgt; push Not at hgt
        have h1 : (13 : ℕ) ^ 7 ≤ 13 ^ a := Nat.pow_le_pow_right (by omega) hgt
        omega
      have hmod : 4826809 % 13 ^ a = 0 := by
        rw [show (4826809 : ℕ) = 13 ^ 6 by norm_num]
        exact pow_mod_pow_eq_zero ha6
      simp [hne 2 (by decide) (by omega), hne 3 (by decide) (by omega),
        hne 5 (by decide) (by omega), hne 7 (by decide) (by omega),
        hne 11 (by decide) (by omega), dvd_prime_pow_self ha, hmod]
      simpa using hlog_p
    by_cases hp17 : p = 17
    · subst hp17
      have ha5 : a ≤ 5 := by
        by_contra hgt; push Not at hgt
        have h1 : (17 : ℕ) ^ 6 ≤ 17 ^ a := Nat.pow_le_pow_right (by omega) hgt
        omega
      have hmod : 1419857 % 17 ^ a = 0 := by
        rw [show (1419857 : ℕ) = 17 ^ 5 by norm_num]
        exact pow_mod_pow_eq_zero ha5
      simp [hne 2 (by decide) (by omega), hne 3 (by decide) (by omega),
        hne 5 (by decide) (by omega), hne 7 (by decide) (by omega),
        hne 11 (by decide) (by omega), hne 13 (by decide) (by omega),
        dvd_prime_pow_self ha, hmod]
      simpa using hlog_p
    by_cases hp19 : p = 19
    · subst hp19
      have ha5 : a ≤ 5 := by
        by_contra hgt; push Not at hgt
        have h1 : (19 : ℕ) ^ 6 ≤ 19 ^ a := Nat.pow_le_pow_right (by omega) hgt
        omega
      have hmod : 2476099 % 19 ^ a = 0 := by
        rw [show (2476099 : ℕ) = 19 ^ 5 by norm_num]
        exact pow_mod_pow_eq_zero ha5
      simp [hne 2 (by decide) (by omega), hne 3 (by decide) (by omega),
        hne 5 (by decide) (by omega), hne 7 (by decide) (by omega),
        hne 11 (by decide) (by omega), hne 13 (by decide) (by omega),
        hne 17 (by decide) (by omega), dvd_prime_pow_self ha, hmod]
      simpa using hlog_p
    by_cases hp23 : p = 23
    · subst hp23
      have ha5 : a ≤ 5 := by
        by_contra hgt; push Not at hgt
        have h1 : (23 : ℕ) ^ 6 ≤ 23 ^ a := Nat.pow_le_pow_right (by omega) hgt
        omega
      have hmod : 6436343 % 23 ^ a = 0 := by
        rw [show (6436343 : ℕ) = 23 ^ 5 by norm_num]
        exact pow_mod_pow_eq_zero ha5
      simp [hne 2 (by decide) (by omega), hne 3 (by decide) (by omega),
        hne 5 (by decide) (by omega), hne 7 (by decide) (by omega),
        hne 11 (by decide) (by omega), hne 13 (by decide) (by omega),
        hne 17 (by decide) (by omega), hne 19 (by decide) (by omega),
        dvd_prime_pow_self ha, hmod]
      simpa using hlog_p
    have hp29 : 29 ≤ p := by
      by_contra hlt; push Not at hlt
      have hmem :
          p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23 :=
        (by decide : ∀ q : ℕ, q < 29 → Nat.Prime q →
          q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13 ∨ q = 17 ∨ q = 19 ∨ q = 23) p hlt hpN
      omega
    simp only [hne 2 (by decide) hp2, hne 3 (by decide) hp3, hne 5 (by decide) hp5,
      hne 7 (by decide) hp7, hne 11 (by decide) hp11, hne 13 (by decide) hp13,
      hne 17 (by decide) hp17, hne 19 (by decide) hp19, hne 23 (by decide) hp23, reduceIte]
    by_cases hp677 : p ≤ 677
    · have hgcd : Nat.gcd (p ^ a) prim29to677 = p :=
        gcd_prime_pow_prim29to677 hpN ha hp29 hp677
      have ha3 : a ≤ 3 := by
        by_contra hgt; push Not at hgt
        have h1 : 29 ^ 4 ≤ p ^ 4 := Nat.pow_le_pow_left hp29 4
        have h2 : p ^ 4 ≤ p ^ a := Nat.pow_le_pow_right hpN.pos hgt
        omega
      have ha_cases : a = 1 ∨ a = 2 ∨ a = 3 := by omega
      simp only [hgcd, hpN.ne_one, show ¬ 677 < p by omega, reduceIte]
      rcases ha_cases with rfl | rfl | rfl
      · simp [hlog_p]
      · simp [pow_two, hlog_p]
      · simp [pow_succ, mul_assoc, hlog_p]
    · push Not at hp677
      have hgcd1 : Nat.gcd (p ^ a) prim29to677 = 1 :=
        coprime_prime_pow_prim29to677 hpN hp677
      simp [hgcd1, hlog_pa]
  · rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp]
    positivity

private lemma sumLamUpBin_eq_sum_Ico :
    ∀ (fuel lo hi : ℕ), hi - lo ≤ 2 ^ fuel →
      sumLamUpBin fuel lo hi = ∑ j ∈ Finset.Ico lo hi, lamUp j
  | 0, lo, hi, hspan => by
      simp only [pow_zero] at hspan
      rw [sumLamUpBin_zero]
      split_ifs with hle heq
      · rw [Finset.Ico_eq_empty_of_le hle, Finset.sum_empty]
      · simp only [beq_iff_eq] at heq
        subst heq
        simp
      · simp only [beq_iff_eq] at heq
        omega
  | fuel + 1, lo, hi, hspan => by
      rw [sumLamUpBin_succ]
      split_ifs with hle heq
      · rw [Finset.Ico_eq_empty_of_le hle, Finset.sum_empty]
      · simp only [beq_iff_eq] at heq
        subst heq
        simp
      · set mid := (lo + hi) / 2
        have ih1 := sumLamUpBin_eq_sum_Ico fuel lo mid (by rw [Nat.pow_succ'] at hspan; omega)
        have ih2 := sumLamUpBin_eq_sum_Ico fuel mid hi (by rw [Nat.pow_succ'] at hspan; omega)
        change sumLamUpBin fuel lo mid + sumLamUpBin fuel mid hi = _
        rw [ih1, ih2, Finset.sum_Ico_consecutive lamUp (by omega) (by omega)]

private lemma sumLamUp2_eq_sum_Ico (lo : ℕ) :
    sumLamUp2 lo = ∑ j ∈ Finset.Ico lo (lo + 2), lamUp j := by
  change lamUp lo + lamUp (1 + lo) = _
  rw [Nat.add_comm 1 lo, Finset.sum_Ico_succ_top (by omega), Finset.sum_Ico_succ_top (by omega)]
  simp

private lemma sumLamUp4_eq_sum_Ico (lo : ℕ) :
    sumLamUp4 lo = ∑ j ∈ Finset.Ico lo (lo + 4), lamUp j := by
  change sumLamUp2 lo + sumLamUp2 (2 + lo) = _
  rw [sumLamUp2_eq_sum_Ico lo, Nat.add_comm 2 lo, sumLamUp2_eq_sum_Ico (lo + 2),
    show lo + 2 + 2 = lo + 4 by omega, Finset.sum_Ico_consecutive lamUp (by omega) (by omega)]

private lemma sumLamUp8_eq_sum_Ico (lo : ℕ) :
    sumLamUp8 lo = ∑ j ∈ Finset.Ico lo (lo + 8), lamUp j := by
  change sumLamUp4 lo + sumLamUp4 (4 + lo) = _
  rw [sumLamUp4_eq_sum_Ico lo, Nat.add_comm 4 lo, sumLamUp4_eq_sum_Ico (lo + 4),
    show lo + 4 + 4 = lo + 8 by omega, Finset.sum_Ico_consecutive lamUp (by omega) (by omega)]

private lemma sumLamUp16_eq_sum_Ico (lo : ℕ) :
    sumLamUp16 lo = ∑ j ∈ Finset.Ico lo (lo + 16), lamUp j := by
  change sumLamUp8 lo + sumLamUp8 (8 + lo) = _
  rw [sumLamUp8_eq_sum_Ico lo, Nat.add_comm 8 lo, sumLamUp8_eq_sum_Ico (lo + 8),
    show lo + 8 + 8 = lo + 16 by omega, Finset.sum_Ico_consecutive lamUp (by omega) (by omega)]

private lemma sumLamUp32_eq_sum_Ico (lo : ℕ) :
    sumLamUp32 lo = ∑ j ∈ Finset.Ico lo (lo + 32), lamUp j := by
  change sumLamUp16 lo + sumLamUp16 (16 + lo) = _
  rw [sumLamUp16_eq_sum_Ico lo, Nat.add_comm 16 lo, sumLamUp16_eq_sum_Ico (lo + 16),
    show lo + 16 + 16 = lo + 32 by omega, Finset.sum_Ico_consecutive lamUp (by omega) (by omega)]

private lemma sumLamUp64_eq_sum_Ico (lo : ℕ) :
    sumLamUp64 lo = ∑ j ∈ Finset.Ico lo (lo + 64), lamUp j := by
  change sumLamUp32 lo + sumLamUp32 (32 + lo) = _
  rw [sumLamUp32_eq_sum_Ico lo, Nat.add_comm 32 lo, sumLamUp32_eq_sum_Ico (lo + 32),
    show lo + 32 + 32 = lo + 64 by omega, Finset.sum_Ico_consecutive lamUp (by omega) (by omega)]

private lemma sumLamUpFast_eq_sum_Ico (lo len : ℕ) (hlen : len ≤ 128) :
    sumLamUpFast lo len = ∑ j ∈ Finset.Ico lo (lo + len), lamUp j := by
  rw [sumLamUpFast_def]
  split_ifs with h64 h32 h16 h8 h4 h2 h1
  · subst h64; exact sumLamUp64_eq_sum_Ico lo
  · subst h32; exact sumLamUp32_eq_sum_Ico lo
  · subst h16; exact sumLamUp16_eq_sum_Ico lo
  · subst h8; exact sumLamUp8_eq_sum_Ico lo
  · subst h4; exact sumLamUp4_eq_sum_Ico lo
  · subst h2; exact sumLamUp2_eq_sum_Ico lo
  · subst h1; simp
  · exact sumLamUpBin_eq_sum_Ico 7 lo (lo + len) (by omega)

private lemma checkCoarseStep_sound
    (step kBase lo acc₀ acc_end : ℕ)
    (hstep_le : step ≤ 128)
    (hchk : checkCoarseStep step kBase lo acc₀ = some acc_end) :
    acc_end = acc₀ + ∑ j ∈ Finset.Ico (kBase + lo * step) (kBase + (lo + 1) * step), lamUp j ∧
    let xᵢ := kBase + lo * step
    let Sᵢ := acc₀ + ∑ j ∈ Finset.Ico (kBase + lo * step) (xᵢ + step), lamUp j
    (Sᵢ : ℝ) / 1000000000 <
      min (1.03883 * (xᵢ : ℝ)) (1.01624 * (xᵢ : ℝ) + 1.42620 * Real.sqrt (xᵢ : ℝ)) := by
  rw [checkCoarseStep_def] at hchk
  dsimp only at hchk
  set k₀ := kBase + lo * step
  set acc' := acc₀ + sumLamUpFast k₀ step
  have hcond_bool : (acc' < 1038830000 * k₀ &&
      (acc' ≤ 1016240000 * k₀ ||
        (acc' - 1016240000 * k₀) ^ 2 ≤ 2034046439999999999 * k₀)) = true := by
    split_ifs at hchk with hc
    exact hc
  simp only [hcond_bool, reduceIte, Option.some.injEq] at hchk
  subst hchk
  have hcond : acc' < 1038830000 * k₀ ∧
      (acc' ≤ 1016240000 * k₀ ∨
        (acc' - 1016240000 * k₀) ^ 2 ≤ 2034046439999999999 * k₀) := by
    simpa only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] using hcond_bool
  have hsum_eq : sumLamUpFast k₀ step = ∑ j ∈ Finset.Ico k₀ (k₀ + step), lamUp j :=
    sumLamUpFast_eq_sum_Ico k₀ step hstep_le
  have hacc'_eq : acc' = acc₀ + ∑ j ∈ Finset.Ico k₀ (k₀ + step), lamUp j := by
    simp only [acc', hsum_eq]
  have htop : kBase + (lo + 1) * step = k₀ + step := by simp only [k₀]; ring
  rw [htop]
  refine ⟨hacc'_eq, ?_⟩
  dsimp only
  rw [← hsum_eq]
  change (acc' : ℝ) / 1000000000 <
    min (1.03883 * (k₀ : ℝ)) (1.01624 * (k₀ : ℝ) + 1.42620 * Real.sqrt (k₀ : ℝ))
  refine lt_min ?_ ?_
  · have h1R : (acc' : ℝ) < 1038830000 * (k₀ : ℝ) := by exact_mod_cast hcond.1
    linarith
  · have hk₀_pos : 0 < (k₀ : ℝ) := by
      rcases eq_or_ne k₀ 0 with hk0_eq | hk0
      · rw [hk0_eq] at hcond
        omega
      · positivity
    have hsqrt_pos : 0 < Real.sqrt (k₀ : ℝ) := Real.sqrt_pos.mpr hk₀_pos
    rcases hcond.2 with hle1 | hsq
    · have h2R : (acc' : ℝ) ≤ 1016240000 * (k₀ : ℝ) := by exact_mod_cast hle1
      linarith
    · have hsqR : ((acc' - 1016240000 * k₀ : ℕ) : ℝ) ^ 2 ≤
          2034046439999999999 * (k₀ : ℝ) := by exact_mod_cast hsq
      have hsub_le : (acc' : ℝ) - 1016240000 * (k₀ : ℝ) ≤
          ((acc' - 1016240000 * k₀ : ℕ) : ℝ) := by
        by_cases hcmp : 1016240000 * k₀ ≤ acc'
        · rw [Nat.cast_sub hcmp]; push_cast; rfl
        · push Not at hcmp
          have hltR : (acc' : ℝ) < 1016240000 * (k₀ : ℝ) := by exact_mod_cast hcmp
          have hnn : (0 : ℝ) ≤ ((acc' - 1016240000 * k₀ : ℕ) : ℝ) := by positivity
          linarith
      have hdiff_lt : (acc' : ℝ) - 1016240000 * (k₀ : ℝ) <
          1426200000 * Real.sqrt (k₀ : ℝ) := by
        by_cases hnonneg_lhs : 0 ≤ (acc' : ℝ) - 1016240000 * (k₀ : ℝ)
        · have hsq1 : ((acc' : ℝ) - 1016240000 * (k₀ : ℝ)) ^ 2 ≤
              2034046439999999999 * (k₀ : ℝ) := by nlinarith
          have hsq2 : 2034046439999999999 * (k₀ : ℝ) <
              (1426200000 * Real.sqrt (k₀ : ℝ)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hk₀_pos.le]; norm_num; linarith
          have hsq_lt : ((acc' : ℝ) - 1016240000 * (k₀ : ℝ)) ^ 2 <
              (1426200000 * Real.sqrt (k₀ : ℝ)) ^ 2 := hsq1.trans_lt hsq2
          nlinarith [Real.sqrt_nonneg (k₀ : ℝ)]
        · linarith
      linarith

private lemma checkCoarseBin_sound (step kBase : ℕ) :
    ∀ (fuel lo hi acc₀ acc_end : ℕ),
      hi - lo ≤ 2 ^ fuel →
      step ≤ 128 →
      checkCoarseBin step kBase fuel lo hi acc₀ = some acc_end →
      acc_end = acc₀ + ∑ j ∈ Finset.Ico (kBase + lo * step) (kBase + hi * step), lamUp j ∧
      ∀ (i : ℕ), lo ≤ i → i < hi →
        let xᵢ := kBase + i * step
        let Sᵢ := acc₀ + ∑ j ∈ Finset.Ico (kBase + lo * step) (xᵢ + step), lamUp j
        (Sᵢ : ℝ) / 1000000000 <
          min (1.03883 * (xᵢ : ℝ)) (1.01624 * (xᵢ : ℝ) + 1.42620 * Real.sqrt (xᵢ : ℝ))
  | 0, lo, hi, acc₀, acc_end, hspan, hstep_le, hchk => by
      simp only [pow_zero] at hspan
      rw [checkCoarseBin_zero] at hchk
      split_ifs at hchk with hle heq
      · simp only [Option.some.injEq] at hchk
        subst hchk
        have htop : kBase + hi * step ≤ kBase + lo * step :=
          Nat.add_le_add_left (Nat.mul_le_mul_right step hle) kBase
        rw [Finset.Ico_eq_empty_of_le htop, Finset.sum_empty, add_zero]
        exact ⟨rfl, fun i hi1 hi2 ↦ by omega⟩
      · simp only [beq_iff_eq] at heq
        subst heq
        obtain ⟨hend, hbnd⟩ := checkCoarseStep_sound step kBase lo acc₀ acc_end hstep_le hchk
        exact ⟨hend, fun i hi1 hi2 ↦ by
          have hi_eq : i = lo := by omega
          subst hi_eq
          exact hbnd⟩
  | fuel + 1, lo, hi, acc₀, acc_end, hspan, hstep_le, hchk => by
      rw [checkCoarseBin_succ] at hchk
      split_ifs at hchk with hle heq
      · simp only [Option.some.injEq] at hchk
        subst hchk
        have htop : kBase + hi * step ≤ kBase + lo * step :=
          Nat.add_le_add_left (Nat.mul_le_mul_right step hle) kBase
        rw [Finset.Ico_eq_empty_of_le htop, Finset.sum_empty, add_zero]
        exact ⟨rfl, fun i hi1 hi2 ↦ by omega⟩
      · simp only [beq_iff_eq] at heq
        subst heq
        obtain ⟨hend, hbnd⟩ := checkCoarseStep_sound step kBase lo acc₀ acc_end hstep_le hchk
        exact ⟨hend, fun i hi1 hi2 ↦ by
          have hi_eq : i = lo := by omega
          subst hi_eq
          exact hbnd⟩
      · set mid := (lo + hi) / 2
        cases hleft : checkCoarseBin step kBase fuel lo mid acc₀ with
        | none => simp [hleft] at hchk
        | some accMid =>
            simp only [hleft] at hchk
            obtain ⟨hend1, hbnd1⟩ := checkCoarseBin_sound step kBase fuel lo mid acc₀ accMid
              (by rw [Nat.pow_succ'] at hspan; omega) hstep_le hleft
            obtain ⟨hend2, hbnd2⟩ := checkCoarseBin_sound step kBase fuel mid hi accMid acc_end
              (by rw [Nat.pow_succ'] at hspan; omega) hstep_le hchk
            refine ⟨?_, ?_⟩
            · rw [hend2, hend1, add_assoc,
                Finset.sum_Ico_consecutive lamUp
                  (m := kBase + lo * step) (n := kBase + mid * step) (k := kBase + hi * step)
                  (Nat.add_le_add_left (Nat.mul_le_mul_right step (by omega)) kBase)
                  (Nat.add_le_add_left (Nat.mul_le_mul_right step (by omega)) kBase)]
            · intro i hi1 hi2
              by_cases himid : i < mid
              · exact hbnd1 i hi1 himid
              · push Not at himid
                have hstep2 := hbnd2 i himid hi2
                dsimp only at hstep2 ⊢
                rw [hend1, add_assoc,
                  Finset.sum_Ico_consecutive lamUp
                    (m := kBase + lo * step) (n := kBase + mid * step)
                    (k := kBase + i * step + step)
                    (Nat.add_le_add_left (Nat.mul_le_mul_right step (by omega)) kBase)
                    (by
                      have h1 : mid * step ≤ i * step := Nat.mul_le_mul_right step himid
                      omega)] at hstep2
                exact hstep2

private lemma checkCoarse_sound
    (n step k₀ acc₀ acc_end : ℕ)
    (hstep_le : step ≤ 128) (hn_le : n ≤ 128)
    (hchk : checkCoarse n step k₀ acc₀ = some acc_end) :
    acc_end = acc₀ + ∑ j ∈ Finset.Ico k₀ (k₀ + n * step), lamUp j ∧
    ∀ (i : ℕ), i < n →
      let xᵢ := k₀ + i * step
      let Sᵢ := acc₀ + ∑ j ∈ Finset.Ico k₀ (xᵢ + step), lamUp j
      (Sᵢ : ℝ) / 1000000000 <
        min (1.03883 * (xᵢ : ℝ)) (1.01624 * (xᵢ : ℝ) + 1.42620 * Real.sqrt (xᵢ : ℝ)) := by
  rw [checkCoarse_def] at hchk
  obtain ⟨hend, hbnd⟩ := checkCoarseBin_sound step k₀ 7 0 n acc₀ acc_end
    (by omega) hstep_le hchk
  simp only [Nat.zero_mul, Nat.add_zero] at hend hbnd
  exact ⟨hend, fun i hi ↦ hbnd i (Nat.zero_le i) hi⟩

-- Pointwise soundness of `checkCoarse` across `[k₀, k₀ + n * step)`.
private lemma psi_le_of_checkCoarse {n step k₀ acc₀ acc_end : ℕ} {x : ℝ}
    (hstep : 1 ≤ step) (hstep_le : step ≤ 128) (hn_le : n ≤ 128) (hk₀ : 1 ≤ k₀)
    (hpre : Chebyshev.psi ((k₀ - 1 : ℕ) : ℝ) ≤ (acc₀ : ℝ) / 1000000000)
    (hchk : checkCoarse n step k₀ acc₀ = some acc_end)
    (hx_lo : (k₀ : ℝ) ≤ x) (hx_hi : x < ((k₀ + n * step : ℕ) : ℝ))
    (hmax : k₀ + n * step ≤ 458752) :
    Chebyshev.psi x <
      min (1.03883 * x) (1.01624 * x + 1.42620 * Real.sqrt x) := by
  obtain ⟨_, hbnd⟩ := checkCoarse_sound n step k₀ acc₀ acc_end hstep_le hn_le hchk
  have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hx_lo
  set m : ℕ := Nat.floor x
  have hm_ge : k₀ ≤ m := Nat.le_floor hx_lo
  have hm_le_x : (m : ℝ) ≤ x := Nat.floor_le hx_pos.le
  have hm_lt : m < k₀ + n * step := by
    have : (m : ℝ) < ((k₀ + n * step : ℕ) : ℝ) := hm_le_x.trans_lt hx_hi
    exact_mod_cast this
  set i : ℕ := (m - k₀) / step
  have hi_lt : i < n := by
    rw [Nat.div_lt_iff_lt_mul hstep]
    omega
  have hi_mul_le : i * step ≤ m - k₀ := Nat.div_mul_le_self (m - k₀) step
  have hlt_mul_succ : m - k₀ < (i + 1) * step := by
    have h : m - k₀ < i * step + step := Nat.lt_div_mul_add hstep (a := m - k₀)
    have heq : (i + 1) * step = i * step + step := by ring
    omega
  have hxi_le_m : k₀ + i * step ≤ m := by omega
  have hm_lt_xi_step : m < k₀ + i * step + step := by
    have heq : (i + 1) * step = i * step + step := by ring
    omega
  have hxi_le_x : ((k₀ + i * step : ℕ) : ℝ) ≤ x :=
    (by exact_mod_cast hxi_le_m : ((k₀ + i * step : ℕ) : ℝ) ≤ (m : ℝ)).trans hm_le_x
  have hpsi_m : Chebyshev.psi x = Chebyshev.psi (m : ℝ) := Chebyshev.psi_eq_psi_coe_floor x
  have hpsi_split : Chebyshev.psi (m : ℝ) =
      Chebyshev.psi ((k₀ - 1 : ℕ) : ℝ) +
        ∑ j ∈ Finset.Ico k₀ (m + 1), ArithmeticFunction.vonMangoldt j := by
    rw [Chebyshev.psi_eq_sum_Icc, Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast, Nat.floor_natCast]
    have hIcc_split : Finset.Icc 0 m = Finset.Icc 0 (k₀ - 1) ∪ Finset.Ico k₀ (m + 1) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_Ico, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 0 (k₀ - 1)) (Finset.Ico k₀ (m + 1)) := by
      rw [Finset.disjoint_left]; intro j hj1 hj2
      simp only [Finset.mem_Icc, Finset.mem_Ico] at hj1 hj2; omega
    rw [hIcc_split, Finset.sum_union hdisj]
  have hsum_lam_le : ∑ j ∈ Finset.Ico k₀ (m + 1), ArithmeticFunction.vonMangoldt j ≤
      ((∑ j ∈ Finset.Ico k₀ (k₀ + i * step + step), lamUp j : ℕ) : ℝ) / 1000000000 := by
    have hsub : Finset.Ico k₀ (m + 1) ⊆ Finset.Ico k₀ (k₀ + i * step + step) := by
      intro j hj; simp only [Finset.mem_Ico] at hj ⊢; omega
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
      ArithmeticFunction.vonMangoldt_nonneg).trans ?_
    rw [Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    simp only [Finset.mem_Ico] at hj
    have hi_succ : (i + 1) * step ≤ n * step := Nat.mul_le_mul_right step hi_lt
    have heq : (i + 1) * step = i * step + step := by ring
    exact vonMangoldt_le_lamUp (by omega)
  have hpsi_le_S : Chebyshev.psi x ≤
      ((acc₀ + ∑ j ∈ Finset.Ico k₀ (k₀ + i * step + step), lamUp j : ℕ) : ℝ) / 1000000000 := by
    rw [hpsi_m, hpsi_split, Nat.cast_add, add_div]
    exact add_le_add hpre hsum_lam_le
  have hS_lt := hbnd i hi_lt
  dsimp only at hS_lt
  have hmin_mono :
      min (1.03883 * ((k₀ + i * step : ℕ) : ℝ))
          (1.01624 * ((k₀ + i * step : ℕ) : ℝ) +
            1.42620 * Real.sqrt ((k₀ + i * step : ℕ) : ℝ)) ≤
        min (1.03883 * x) (1.01624 * x + 1.42620 * Real.sqrt x) := by
    have hsqrt_mono : Real.sqrt ((k₀ + i * step : ℕ) : ℝ) ≤ Real.sqrt x :=
      Real.sqrt_le_sqrt hxi_le_x
    exact min_le_min (by linarith) (by linarith)
  exact (hpsi_le_S.trans_lt hS_lt).trans_le hmin_mono

private lemma checkSeg_bounds :
    ∀ (tbl : List Row5) (k₀ acc₀ k₁ acc₁ : ℕ),
      checkSeg k₀ acc₀ k₁ acc₁ tbl = true → k₀ ≤ k₁ ∧ k₁ ≤ 458752
  | [], k₀, acc₀, k₁, acc₁, hc => by
      rw [checkSeg_nil] at hc
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc] at hc
      omega
  | (n, step, kStart, aStart, aEnd) :: rest, k₀, acc₀, k₁, acc₁, hc => by
      rw [checkSeg_cons] at hc
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc] at hc
      rcases hc with ⟨-, -, -, -, -, -, hrest⟩
      obtain ⟨h1, h2⟩ := checkSeg_bounds rest (k₀ + n * step) aEnd k₁ acc₁ hrest
      omega

/-- Soundness theorem for `checkSeg`: any certified table segment from `(k₀, acc₀)` to `(k₁, acc₁)`
preserves the $\psi$-accumulator invariant at `k₁` and establishes the Rosser--Schoenfeld bound
across the entire interval $[k₀, k₁)$. -/
theorem checkSeg_sound :
    ∀ (tbl : List Row5) (k₀ acc₀ k₁ acc₁ : ℕ),
      1 ≤ k₀ →
      Chebyshev.psi ((k₀ - 1 : ℕ) : ℝ) ≤ (acc₀ : ℝ) / 1000000000 →
      checkSeg k₀ acc₀ k₁ acc₁ tbl = true →
      1 ≤ k₁ ∧
      Chebyshev.psi ((k₁ - 1 : ℕ) : ℝ) ≤ (acc₁ : ℝ) / 1000000000 ∧
      ∀ {x : ℝ}, (k₀ : ℝ) ≤ x → x < (k₁ : ℝ) →
        Chebyshev.psi x <
          min (1.03883 * x) (1.01624 * x + 1.42620 * Real.sqrt x)
  | [], k₀, acc₀, k₁, acc₁, hk₀, hpre, hseg => by
      rw [checkSeg_nil] at hseg
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc] at hseg
      rcases hseg with ⟨rfl, rfl, _⟩
      exact ⟨hk₀, hpre, fun hx_lo hx_hi ↦ by linarith⟩
  | (n, step, kStart, aStart, aEnd) :: rest, k₀, acc₀, k₁, acc₁, hk₀, hpre, hseg => by
      rw [checkSeg_cons] at hseg
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc] at hseg
      rcases hseg with ⟨hk_eq, ha_eq, hstep1, hstep2, hn2, hhead, hrest⟩
      subst hk_eq
      subst ha_eq
      obtain ⟨hmid_le, hk₁_le⟩ := checkSeg_bounds rest (kStart + n * step) aEnd k₁ acc₁ hrest
      have hmax_all : kStart + n * step ≤ 458752 := hmid_le.trans hk₁_le
      have haEnd_eq : aEnd = aStart + ∑ j ∈ Finset.Ico kStart (kStart + n * step), lamUp j :=
        (checkCoarse_sound n step kStart aStart aEnd hstep2 hn2 hhead).1
      have hpre_next :
          Chebyshev.psi ((kStart + n * step - 1 : ℕ) : ℝ) ≤ (aEnd : ℝ) / 1000000000 := by
        rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast] at hpre ⊢
        rw [haEnd_eq, Nat.cast_add, add_div]
        have hIcc_split :
            Finset.Icc 0 (kStart + n * step - 1) =
              Finset.Icc 0 (kStart - 1) ∪ Finset.Ico kStart (kStart + n * step) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_Ico, Finset.mem_union]; omega
        have hdisj :
            Disjoint (Finset.Icc 0 (kStart - 1)) (Finset.Ico kStart (kStart + n * step)) := by
          rw [Finset.disjoint_left]; intro j hj1 hj2
          simp only [Finset.mem_Icc, Finset.mem_Ico] at hj1 hj2; omega
        rw [hIcc_split, Finset.sum_union hdisj]
        refine add_le_add hpre ?_
        rw [Nat.cast_sum, Finset.sum_div]
        refine Finset.sum_le_sum fun j hj ↦ ?_
        simp only [Finset.mem_Ico] at hj
        exact vonMangoldt_le_lamUp (by omega)
      have hk_next : 1 ≤ kStart + n * step := by omega
      obtain ⟨hk₁_pos, hpost, htail⟩ :=
        checkSeg_sound rest (kStart + n * step) aEnd k₁ acc₁ hk_next hpre_next hrest
      refine ⟨hk₁_pos, hpost, fun {x} hx_lo hx_hi ↦ ?_⟩
      by_cases hx_seg : x < ((kStart + n * step : ℕ) : ℝ)
      · exact psi_le_of_checkCoarse hstep1 hstep2 hn2 hk₀ hpre hhead hx_lo hx_seg hmax_all
      · push Not at hx_seg
        exact htail hx_seg hx_hi

end Papers.arxiv_2609_29878

end
