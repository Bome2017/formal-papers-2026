module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Fairfax-Ball, "Sharp $p$-adic Extrema
   and Least Extremal Rows for Restricted Binomial GCDs", arXiv:2610.01328,
   https://arxiv.org/abs/2610.01328. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Papers.arxiv_2610_01328.Basic

import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand

/-!
# Restricted Binomial GCDs: Attainment for $m = p^a + 1$

This module formalizes Section 6 (, Proposition ) of
John Fairfax-Ball, *Sharp $p$-adic Extrema and Least Extremal Rows for Restricted Binomial GCDs*
(`arXiv:2610.01328`), establishing target-row properties for $m = p^a + 1$ and $N_0 = p^{3a} + 1$
together with the exact $p$-adic valuation $v_p(G(p^{3a} + 1; p^a + 1)) = a + 1$ for every prime
$p$ and integer $a \ge 2$.

## Main declarations

* `RestrictedBinomialGcd.pow_add_one_mul_targetMultiplier`: target-row factorization
  $(p^a + 1)(p^{2a} - p^a + 1) = p^{3a} + 1$.
* `RestrictedBinomialGcd.cyclotomic_six_eval_pow`: evaluation of the sixth cyclotomic polynomial
  $\Phi_6(p^a) = p^{2a} - p^a + 1$ in $\mathbb{Z}$.
* `RestrictedBinomialGcd.not_dvd_pow_add_one`: non-divisibility $p \nmid p^a + 1$ for $a \ge 1$.
* `RestrictedBinomialGcd.minPowGt_pow_add_one`: threshold exponent $r_p(p^a + 1) = a + 1$ for
  $a \ge 1$.
* `RestrictedBinomialGcd.isAdmissibleRow_pow_three_mul_add_one`: admissibility of $p^{3a} + 1$ for
  $p^a + 1$ when $a \ge 1$.
* `RestrictedBinomialGcd.padicValNat_choose_pow_three_mul_add_one_of_dvd`: exact borrow count
  $3a - v_p(d)$ and lower bound $a + 1 \le v_p\binom{p^{3a} + 1}{(p^a + 1) d}$ when $p \mid d$ and
  $1 \le d < p^{2a} - p^a + 1$.
* `RestrictedBinomialGcd.padicValNat_choose_pow_three_mul_add_one_of_not_dvd`: exact borrow count
  $3a - v_p((p^a + 1) d - 1)$ and lower bound $a + 1 \le v_p\binom{p^{3a} + 1}{(p^a + 1) d}$ when
  $p \nmid d$ and $1 \le d < p^{2a} - p^a + 1$.
* `RestrictedBinomialGcd.pow_two_mul_sub_one_lt_targetMultiplier`: witness multiplier bound
  $p^{2a - 1} < p^{2a} - p^a + 1$ for $a \ge 2$.
* `RestrictedBinomialGcd.padicValNat_choose_pow_three_mul_add_one_witness`: exact valuation
  $v_p\binom{p^{3a} + 1}{(p^a + 1) p^{2a - 1}} = a + 1$ at the witness multiplier for $a \ge 2$.
* `RestrictedBinomialGcd.padicValNat_restrictedBinomGcd_pow_three_mul_add_one`: target-row
  attainment $v_p(G(p^{3a} + 1; p^a + 1)) = a + 1$ for every prime $p$ and $a \ge 2$.

## Source correspondence

* `main.tex`:
  * Section 6 setup: `pow_add_one_mul_targetMultiplier`,
    `cyclotomic_six_eval_pow`, `not_dvd_pow_add_one`, `minPowGt_pow_add_one`,
    `isAdmissibleRow_pow_three_mul_add_one`.
  * Proposition: `padicValNat_choose_pow_three_mul_add_one_of_dvd`,
    `padicValNat_choose_pow_three_mul_add_one_of_not_dvd`,
    `pow_two_mul_sub_one_lt_targetMultiplier`,
    `padicValNat_choose_pow_three_mul_add_one_witness`,
    `padicValNat_restrictedBinomGcd_pow_three_mul_add_one`.

## Formalization Notes

None.
-/

public section

namespace RestrictedBinomialGcd

open scoped Finset

private lemma pow_le_pow_two_mul (p a : ℕ) : p ^ a ≤ p ^ (2 * a) := by
  rcases p with _ | p
  · rcases a with _ | a <;> simp
  · exact Nat.pow_le_pow_right (Nat.succ_pos p) (by omega)

/-- Target-row factorization $(p^a + 1)(p^{2a} - p^a + 1) = p^{3a} + 1$ in $\mathbb{N}$. -/
theorem pow_add_one_mul_targetMultiplier (p a : ℕ) :
    (p ^ a + 1) * (p ^ (2 * a) - p ^ a + 1) = p ^ (3 * a) + 1 := by
  have hle : p ^ a ≤ p ^ (2 * a) := pow_le_pow_two_mul p a
  zify [hle]
  have h2 : (p : ℤ) ^ (2 * a) = ((p : ℤ) ^ a) ^ 2 := by rw [← pow_mul, mul_comm 2 a]
  have h3 : (p : ℤ) ^ (3 * a) = ((p : ℤ) ^ a) ^ 3 := by rw [← pow_mul, mul_comm 3 a]
  rw [h2, h3]
  ring

/-- Evaluation of the sixth cyclotomic polynomial $\Phi_6(p^a) = p^{2a} - p^a + 1$ in
$\mathbb{Z}$. -/
theorem cyclotomic_six_eval_pow (p a : ℕ) :
    (Polynomial.cyclotomic 6 ℤ).eval ((p ^ a : ℕ) : ℤ) = ((p ^ (2 * a) - p ^ a + 1 : ℕ) : ℤ) := by
  have hle : p ^ a ≤ p ^ (2 * a) := pow_le_pow_two_mul p a
  rw [Polynomial.cyclotomic_six ℤ, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  push_cast [hle]
  rw [← pow_mul, mul_comm a 2]

/-- For a prime $p$ and $a \ge 1$, $p$ does not divide $p^a + 1$. -/
theorem not_dvd_pow_add_one {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) : ¬ p ∣ (p ^ a + 1) := by
  intro hdvd
  have hpa : p ∣ p ^ a := dvd_pow_self p (by omega)
  exact hp.not_dvd_one ((Nat.dvd_add_right hpa).mp hdvd)

/-- For a prime $p$ and $a \ge 1$, the threshold exponent $r_p(p^a + 1)$ equals $a + 1$. -/
theorem minPowGt_pow_add_one {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) :
    minPowGt p (p ^ a + 1) = a + 1 := by
  rw [minPowGt_eq_iff hp.one_lt]
  have hpa : 2 ≤ p ^ a := hp.two_le.trans (Nat.le_self_pow (by omega) p)
  refine ⟨by omega, ?_, fun _ ↦ Nat.le_succ (p ^ a)⟩
  calc
    p ^ a + 1 < p ^ a + p ^ a := Nat.add_lt_add_left (by omega) (p ^ a)
    _ = p ^ a * 2 := by ring
    _ ≤ p ^ a * p := Nat.mul_le_mul_left (p ^ a) hp.two_le
    _ = p ^ (a + 1) := (pow_succ p a).symm

/-- For a prime $p$ and $a \ge 1$, the row $p^{3a} + 1$ is admissible for $p^a + 1$. -/
theorem isAdmissibleRow_pow_three_mul_add_one {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) :
    IsAdmissibleRow (p ^ a + 1) (p ^ (3 * a) + 1) := by
  have hlt : p ^ a < p ^ (2 * a) := Nat.pow_lt_pow_right hp.one_lt (by omega)
  rw [← pow_add_one_mul_targetMultiplier p a]
  exact IsAdmissibleRow.mul (Nat.succ_pos _) (by omega)

private lemma targetMultiplier_lt_pow_two_mul {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) :
    p ^ (2 * a) - p ^ a + 1 < p ^ (2 * a) := by
  have hpa : 2 ≤ p ^ a := hp.two_le.trans (Nat.le_self_pow (by omega) p)
  have hle : p ^ a ≤ p ^ (2 * a) := pow_le_pow_two_mul p a
  omega

private lemma padicValNat_choose_pow_three_mul_add_one_eq_card {p a d : ℕ} (hp : p.Prime)
    (ha : 1 ≤ a) (hd : d < p ^ (2 * a) - p ^ a + 1) :
    padicValNat p ((p ^ (3 * a) + 1).choose ((p ^ a + 1) * d)) =
      #{i ∈ Finset.Ico 1 (3 * a + 1) | 1 < ((p ^ a + 1) * d) % p ^ i} := by
  have hk_lt : (p ^ a + 1) * d < p ^ (3 * a) + 1 := by
    rw [← pow_add_one_mul_targetMultiplier p a]
    exact Nat.mul_lt_mul_of_pos_left hd (Nat.succ_pos _)
  have hpow3 : 2 ≤ p ^ (3 * a) := hp.two_le.trans (Nat.le_self_pow (by omega) p)
  have hlt_pow : p ^ (3 * a) + 1 < p ^ (3 * a + 1) := by
    calc
      p ^ (3 * a) + 1 < p ^ (3 * a) + p ^ (3 * a) := Nat.add_lt_add_left (by omega) _
      _ = p ^ (3 * a) * 2 := by ring
      _ ≤ p ^ (3 * a) * p := Nat.mul_le_mul_left _ hp.two_le
      _ = p ^ (3 * a + 1) := (pow_succ p (3 * a)).symm
  have hlog : Nat.log p (p ^ (3 * a) + 1) < 3 * a + 1 :=
    Nat.log_lt_of_lt_pow' (by omega) hlt_pow
  rw [padicValNat_choose_eq_card_mod_lt hp hk_lt.le hlog]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_Ico]
  refine and_congr_right fun hi ↦ ?_
  have hdvd : p ^ i ∣ p ^ (3 * a) := Nat.pow_dvd_pow p (by omega)
  obtain ⟨c, hc⟩ := hdvd
  have hpow_gt : 1 < p ^ i := Nat.one_lt_pow (by omega) hp.one_lt
  rw [hc, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hpow_gt]

/-- Divisible-multiplier valuation formula for the target row: for prime $p$, $a \ge 1$, and
$1 \le d < p^{2a} - p^a + 1$ with $p \mid d$, the binomial coefficient
$\binom{p^{3a} + 1}{(p^a + 1) d}$ has exact $p$-adic valuation $3a - v_p(d) \ge a + 1$. -/
theorem padicValNat_choose_pow_three_mul_add_one_of_dvd {p a d : ℕ} (hp : p.Prime)
    (ha : 1 ≤ a) (hd0 : 1 ≤ d) (hd : d < p ^ (2 * a) - p ^ a + 1) (hpd : p ∣ d) :
    padicValNat p ((p ^ (3 * a) + 1).choose ((p ^ a + 1) * d)) = 3 * a - padicValNat p d ∧
      a + 1 ≤ padicValNat p ((p ^ (3 * a) + 1).choose ((p ^ a + 1) * d)) := by
  set k := (p ^ a + 1) * d
  set t := padicValNat p d
  have hd_ne : d ≠ 0 := by omega
  have hm_ne : p ^ a + 1 ≠ 0 := Nat.succ_ne_zero _
  have hk_ne : k ≠ 0 := Nat.mul_ne_zero hm_ne hd_ne
  have hvk : padicValNat p k = t := by
    rw [padicValNat_eq_factorization hp,
      show t = d.factorization p from padicValNat_eq_factorization hp,
      Nat.factorization_mul hm_ne hd_ne, Finsupp.coe_add, Pi.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (not_dvd_pow_add_one hp ha), zero_add]
  have ht_pos : 1 ≤ t := by
    rw [show t = d.factorization p from padicValNat_eq_factorization hp]
    exact hp.factorization_pos_of_dvd hd_ne hpd
  have hpt_dvd_d : p ^ t ∣ d :=
    (hp.pow_dvd_iff_le_factorization hd_ne).mpr (padicValNat_eq_factorization hp).le
  have hpt_le_d : p ^ t ≤ d := Nat.le_of_dvd hd0 hpt_dvd_d
  have hpt_lt_pow : p ^ t < p ^ (2 * a) :=
    hpt_le_d.trans_lt (hd.trans (targetMultiplier_lt_pow_two_mul hp ha))
  have ht_lt : t < 2 * a := (Nat.pow_lt_pow_iff_right hp.one_lt).mp hpt_lt_pow
  have hset : {i ∈ Finset.Ico 1 (3 * a + 1) | 1 < k % p ^ i} = Finset.Ico (t + 1) (3 * a + 1) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hi1, hi3a⟩, hlt⟩
      refine ⟨?_, hi3a⟩
      by_contra! hit
      have hdvd_k : p ^ i ∣ k :=
        dvd_mul_of_dvd_right ((Nat.pow_dvd_pow p (by omega)).trans hpt_dvd_d) _
      rw [Nat.mod_eq_zero_of_dvd hdvd_k] at hlt
      omega
    · rintro ⟨ht1, hi3a⟩
      refine ⟨⟨by omega, hi3a⟩, ?_⟩
      have hndvd_k : ¬ p ^ i ∣ k := by
        intro hdvd_k
        have hle : i ≤ k.factorization p := (hp.pow_dvd_iff_le_factorization hk_ne).mp hdvd_k
        rw [← padicValNat_eq_factorization hp, hvk] at hle
        omega
      have hmod_ne : k % p ^ i ≠ 0 := fun h0 ↦ hndvd_k (Nat.dvd_of_mod_eq_zero h0)
      have hp_dvd_k : p ∣ k := dvd_mul_of_dvd_right hpd _
      have hp_dvd_pow : p ∣ p ^ i := dvd_pow_self p (by omega)
      have hp_dvd_mod : p ∣ k % p ^ i := by
        have hsplit := Nat.div_add_mod k (p ^ i)
        exact (Nat.dvd_add_right (dvd_mul_of_dvd_left hp_dvd_pow _)).mp (hsplit.symm ▸ hp_dvd_k)
      have hp_le_mod : p ≤ k % p ^ i := Nat.le_of_dvd (Nat.pos_of_ne_zero hmod_ne) hp_dvd_mod
      exact lt_of_lt_of_le hp.one_lt hp_le_mod
  have heq : padicValNat p ((p ^ (3 * a) + 1).choose k) = 3 * a - t := by
    rw [padicValNat_choose_pow_three_mul_add_one_eq_card hp ha hd, hset, Nat.card_Ico]
    omega
  exact ⟨heq, by omega⟩

/-- Coprime-multiplier valuation formula for the target row: for prime $p$, $a \ge 1$, and
$1 \le d < p^{2a} - p^a + 1$ with $p \nmid d$, the binomial coefficient
$\binom{p^{3a} + 1}{(p^a + 1) d}$ has exact $p$-adic valuation
$3a - v_p((p^a + 1) d - 1) \ge a + 1$. -/
theorem padicValNat_choose_pow_three_mul_add_one_of_not_dvd {p a d : ℕ} (hp : p.Prime)
    (ha : 1 ≤ a) (hd0 : 1 ≤ d) (hd : d < p ^ (2 * a) - p ^ a + 1) (hndvd : ¬ p ∣ d) :
    padicValNat p ((p ^ (3 * a) + 1).choose ((p ^ a + 1) * d)) =
        3 * a - padicValNat p ((p ^ a + 1) * d - 1) ∧
      a + 1 ≤ padicValNat p ((p ^ (3 * a) + 1).choose ((p ^ a + 1) * d)) := by
  set k := (p ^ a + 1) * d
  set s := padicValNat p (k - 1)
  have hm2 : 2 ≤ p ^ a + 1 := by
    have hpa : 1 ≤ p ^ a := Nat.one_le_pow a p hp.pos
    omega
  have hk2 : 2 ≤ k := by
    calc
      2 ≤ p ^ a + 1 := hm2
      _ = (p ^ a + 1) * 1 := (Nat.mul_one _).symm
      _ ≤ (p ^ a + 1) * d := Nat.mul_le_mul_left _ hd0
  have hk1_ne : k - 1 ≠ 0 := by omega
  have hpk : ¬ p ∣ k := fun h ↦ (hp.dvd_mul.mp h).elim (not_dvd_pow_add_one hp ha) hndvd
  have hs_lt : s < 2 * a := by
    by_contra! hge
    have hdvd_k1 : p ^ (2 * a) ∣ k - 1 :=
      (hp.pow_dvd_iff_le_factorization hk1_ne).mpr
        ((padicValNat_eq_factorization hp).symm ▸ hge)
    have hmod_k : k ≡ 1 [MOD p ^ (2 * a)] :=
      ((Nat.modEq_iff_dvd' (by omega : 1 ≤ k)).mpr hdvd_k1).symm
    set q0 := p ^ (2 * a) - p ^ a + 1
    have h1 : q0 * k ≡ q0 * 1 [MOD p ^ (2 * a)] := hmod_k.mul_left q0
    have hq0k : q0 * k = (p ^ (3 * a) + 1) * d := by
      calc
        q0 * k = ((p ^ a + 1) * q0) * d := by ring
        _ = (p ^ (3 * a) + 1) * d := by rw [pow_add_one_mul_targetMultiplier p a]
    have hN0_mod : p ^ (3 * a) + 1 ≡ 1 [MOD p ^ (2 * a)] := by
      obtain ⟨c, hc⟩ := Nat.pow_dvd_pow p (by omega : 2 * a ≤ 3 * a)
      rw [Nat.ModEq, hc, Nat.mul_add_mod_self_left]
    have h2 : (p ^ (3 * a) + 1) * d ≡ d [MOD p ^ (2 * a)] := by
      simpa only [Nat.one_mul] using hN0_mod.mul_right d
    have hmod_dq : d ≡ q0 [MOD p ^ (2 * a)] := by
      rw [hq0k] at h1
      simpa only [Nat.mul_one] using h2.symm.trans h1
    have hq0_lt : q0 < p ^ (2 * a) := targetMultiplier_lt_pow_two_mul hp ha
    have heq_dq : d = q0 := hmod_dq.eq_of_lt_of_lt (hd.trans hq0_lt) hq0_lt
    exact hd.ne heq_dq
  have hmod_eq_one_iff : ∀ {i : ℕ}, 1 ≤ i → (k % p ^ i = 1 ↔ i ≤ s) := by
    intro i hi1
    have hpow_gt : 1 < p ^ i := Nat.one_lt_pow (by omega) hp.one_lt
    constructor
    · intro hmod1
      have hmodEq : 1 ≡ k [MOD p ^ i] := by
        rw [Nat.ModEq, Nat.mod_eq_of_lt hpow_gt, hmod1]
      have hdvd : p ^ i ∣ k - 1 := (Nat.modEq_iff_dvd' (by omega : 1 ≤ k)).mp hmodEq
      rw [show s = (k - 1).factorization p from padicValNat_eq_factorization hp]
      exact (hp.pow_dvd_iff_le_factorization hk1_ne).mp hdvd
    · intro his
      have hdvd : p ^ i ∣ k - 1 :=
        (hp.pow_dvd_iff_le_factorization hk1_ne).mpr
          ((padicValNat_eq_factorization hp).symm ▸ his)
      obtain ⟨c, hc⟩ := hdvd
      have hk_eq : k = p ^ i * c + 1 := by omega
      rw [hk_eq, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hpow_gt]
  have hmod_ne_zero : ∀ {i : ℕ}, 1 ≤ i → k % p ^ i ≠ 0 := by
    intro i hi1 h0
    exact hpk ((dvd_pow_self p (by omega)).trans (Nat.dvd_of_mod_eq_zero h0))
  have hset : {i ∈ Finset.Ico 1 (3 * a + 1) | 1 < k % p ^ i} = Finset.Ico (s + 1) (3 * a + 1) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hi1, hi3a⟩, hlt⟩
      refine ⟨?_, hi3a⟩
      by_contra! his
      have h1 := (hmod_eq_one_iff hi1).mpr (Nat.lt_succ_iff.mp his)
      omega
    · rintro ⟨hs1, hi3a⟩
      have hi1 : 1 ≤ i := by omega
      refine ⟨⟨hi1, hi3a⟩, ?_⟩
      have h0 : k % p ^ i ≠ 0 := hmod_ne_zero hi1
      have h1 : k % p ^ i ≠ 1 := fun h ↦ by
        have his : i ≤ s := (hmod_eq_one_iff hi1).mp h
        omega
      exact lt_of_le_of_ne (Nat.pos_of_ne_zero h0) h1.symm
  have heq : padicValNat p ((p ^ (3 * a) + 1).choose k) = 3 * a - s := by
    rw [padicValNat_choose_pow_three_mul_add_one_eq_card hp ha hd, hset, Nat.card_Ico]
    omega
  exact ⟨heq, by omega⟩

/-- For a prime $p$ and $a \ge 2$, the witness multiplier $p^{2a - 1}$ lies strictly below
$p^{2a} - p^a + 1$. -/
theorem pow_two_mul_sub_one_lt_targetMultiplier {p a : ℕ} (hp : p.Prime) (ha : 2 ≤ a) :
    p ^ (2 * a - 1) < p ^ (2 * a) - p ^ a + 1 := by
  have hlt_exp : a < 2 * a - 1 := by omega
  have hpa_lt : p ^ a < p ^ (2 * a - 1) := Nat.pow_lt_pow_right hp.one_lt hlt_exp
  have hsum : p ^ (2 * a - 1) + p ^ a < p ^ (2 * a) := by
    calc
      p ^ (2 * a - 1) + p ^ a < p ^ (2 * a - 1) + p ^ (2 * a - 1) :=
        Nat.add_lt_add_left hpa_lt _
      _ = 2 * p ^ (2 * a - 1) := by ring
      _ ≤ p * p ^ (2 * a - 1) := Nat.mul_le_mul_right _ hp.two_le
      _ = p ^ (2 * a - 1 + 1) := (pow_succ' p (2 * a - 1)).symm
      _ = p ^ (2 * a) := by rw [Nat.sub_add_cancel (by omega)]
  have hle : p ^ a ≤ p ^ (2 * a) := pow_le_pow_two_mul p a
  omega

/-- For a prime $p$ and $a \ge 2$, the selected binomial coefficient at $d_0 = p^{2a - 1}$ has
exact $p$-adic valuation $a + 1$. -/
theorem padicValNat_choose_pow_three_mul_add_one_witness {p a : ℕ} (hp : p.Prime) (ha : 2 ≤ a) :
    padicValNat p ((p ^ (3 * a) + 1).choose ((p ^ a + 1) * p ^ (2 * a - 1))) = a + 1 := by
  have hd0 : 1 ≤ p ^ (2 * a - 1) := Nat.one_le_pow (2 * a - 1) p hp.pos
  have hd : p ^ (2 * a - 1) < p ^ (2 * a) - p ^ a + 1 :=
    pow_two_mul_sub_one_lt_targetMultiplier hp ha
  have hpd : p ∣ p ^ (2 * a - 1) := dvd_pow_self p (by omega)
  have hval :=
    (padicValNat_choose_pow_three_mul_add_one_of_dvd hp (by omega) hd0 hd hpd).1
  have hpow : padicValNat p (p ^ (2 * a - 1)) = 2 * a - 1 := by
    rw [padicValNat_eq_factorization hp, Nat.factorization_pow_self hp]
  rw [hval, hpow]
  omega

/-- Target-row attainment: for every prime $p$ and every integer $a \ge 2$,
$v_p(G(p^{3a} + 1; p^a + 1)) = a + 1$. -/
theorem padicValNat_restrictedBinomGcd_pow_three_mul_add_one {p a : ℕ} (hp : p.Prime)
    (ha : 2 ≤ a) :
    padicValNat p (restrictedBinomGcd (p ^ (3 * a) + 1) (p ^ a + 1)) = a + 1 := by
  refine le_antisymm ?_ ?_
  · have hdlt : p ^ (2 * a - 1) < p ^ (2 * a) - p ^ a + 1 :=
      pow_two_mul_sub_one_lt_targetMultiplier hp ha
    have hk0 : 0 < (p ^ a + 1) * p ^ (2 * a - 1) :=
      Nat.mul_pos (Nat.succ_pos _) (pow_pos hp.pos _)
    have hkN : (p ^ a + 1) * p ^ (2 * a - 1) < p ^ (3 * a) + 1 := by
      rw [← pow_add_one_mul_targetMultiplier p a]
      exact Nat.mul_lt_mul_of_pos_left hdlt (Nat.succ_pos _)
    calc
      padicValNat p (restrictedBinomGcd (p ^ (3 * a) + 1) (p ^ a + 1))
          ≤ padicValNat p ((p ^ (3 * a) + 1).choose ((p ^ a + 1) * p ^ (2 * a - 1))) :=
            padicValNat_restrictedBinomGcd_le_of_dvd hp hk0 hkN (dvd_mul_right _ _)
      _ = a + 1 := padicValNat_choose_pow_three_mul_add_one_witness hp ha
  · have ha1 : 1 ≤ a := by omega
    rw [le_padicValNat_restrictedBinomGcd_iff hp (Nat.succ_pos _)
      (isAdmissibleRow_pow_three_mul_add_one hp ha1)]
    rintro k hk0 hkN ⟨d, rfl⟩
    have hd0 : 1 ≤ d := by
      rcases Nat.eq_zero_or_pos d with rfl | hpos
      · simp only [Nat.mul_zero, lt_self_iff_false] at hk0
      · exact hpos
    have hd : d < p ^ (2 * a) - p ^ a + 1 := by
      rw [← pow_add_one_mul_targetMultiplier p a] at hkN
      exact Nat.lt_of_mul_lt_mul_left hkN
    by_cases hpd : p ∣ d
    · exact (padicValNat_choose_pow_three_mul_add_one_of_dvd hp ha1 hd0 hd hpd).2
    · exact (padicValNat_choose_pow_three_mul_add_one_of_not_dvd hp ha1 hd0 hd hpd).2

end RestrictedBinomialGcd
