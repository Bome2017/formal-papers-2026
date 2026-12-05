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

public import Papers.arxiv_2610_01328.Attainment
public import Papers.arxiv_2610_01328.PowerPlusOneAttainment

/-!
# Restricted Binomial GCDs: Strict Minimality for $m = p^a + 1$

This module formalizes Section 7 of John Fairfax-Ball, *Sharp $p$-adic
Extrema and Least Extremal Rows for Restricted Binomial GCDs* (`arXiv:2610.01328`), proving strict
non-attainment below $p^{3a} + 1$ (`\eqref{eq:strictgoal}`, ) and deriving
the exact least extremal row formula $T_p(p^a + 1) = p^{3a} + 1$ together with its least
multiplier $q_0 = p^{2a} - p^a + 1 = \Phi_6(p^a)$ for every prime $p$ and
integer $a \ge 2$.

## Main declarations

* `RestrictedBinomialGcd.radixCarry_pow_add_one_mul_sub_one_eq_two`: exact carry count
  $\mathrm{radixCarry}\,p\,(p^a + 1)\,((p - 1)(p^a + 1)) = 2$ for $a \ge 1$.
* `RestrictedBinomialGcd.padicValNat_choose_pure_pow_witness`: pure-power witness valuation
  $v_p\binom{(p^a + 1) p^t}{(p^a + 1) p^{t-1}} = 2$ for $a \ge 1$ and $t \ge 1$.
* `RestrictedBinomialGcd.exists_strict_witness_pow_add_one`: for $2 \le q < p^{2a} - p^a + 1$ and
  $a \ge 2$, constructs a multiplier $1 \le d < q$ with
  $v_p\binom{(p^a + 1) q}{(p^a + 1) d} \le a$ (`\eqref{eq:strictgoal}`).
* `RestrictedBinomialGcd.padicValNat_restrictedBinomGcd_le_of_lt_pow_three_mul_add_one`: strict
  lower-row non-attainment $v_p(G(N; p^a + 1)) \le a$ for every admissible row $N < p^{3a} + 1$
  when $a \ge 2$.
* `RestrictedBinomialGcd.leastExtremalRow_pow_add_one`: least extremal row
  $T_p(p^a + 1) = p^{3a} + 1$ for every prime $p$ and $a \ge 2$.
* `RestrictedBinomialGcd.isLeast_multiplier_pow_add_one`: least extremal multiplier
  $q_0 = p^{2a} - p^a + 1$ attaining $v_p(G((p^a + 1) q; p^a + 1)) = a + 1$.

## Source correspondence

* `main.tex`:
  * Pure leading term: `radixCarry_pow_add_one_mul_sub_one_eq_two`,
    `padicValNat_choose_pure_pow_witness`.
  * Strict witness (`\eqref{eq:strictgoal}`, `\eqref{eq:exceptionalpattern}`, `\eqref{eq:mhwindow}`,
    `\eqref{eq:trange}`): `exists_strict_witness_pow_add_one`.
  * Proposition:
    `padicValNat_restrictedBinomGcd_le_of_lt_pow_three_mul_add_one`.
  * Theorem: `leastExtremalRow_pow_add_one`, `isLeast_multiplier_pow_add_one`.

## Formalization Notes

None.
-/

public section

namespace RestrictedBinomialGcd

open scoped Finset

/-! ### Pure Leading-Term Carries and Witnesses -/

private lemma add_lt_pow_succ_of_le_lt {p k x y : ℕ} (hp : 2 ≤ p) (hx : x ≤ p ^ k)
    (hy : y < p ^ k) : x + y < p ^ (k + 1) := by
  calc
    x + y < p ^ k + p ^ k := Nat.add_lt_add_of_le_of_lt hx hy
    _ = 2 * p ^ k := by ring
    _ ≤ p * p ^ k := Nat.mul_le_mul_right _ hp
    _ = p ^ (k + 1) := (pow_succ' p k).symm

/-- For a prime $p$ and $a \ge 1$, adding $p^a + 1$ and $(p - 1)(p^a + 1)$ in base $p$ produces
exactly two carries. -/
theorem radixCarry_pow_add_one_mul_sub_one_eq_two {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) :
    Nat.radixCarry p (p ^ a + 1) ((p - 1) * (p ^ a + 1)) = 2 := by
  set m := p ^ a + 1
  have hsum : m + (p - 1) * m = p * m := by
    calc m + (p - 1) * m = (1 + (p - 1)) * m := by ring
      _ = p * m := by rw [Nat.add_sub_of_le hp.pos]
  have hm_le : m ≤ p * m := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right m hp.pos
  have hsub : (p - 1) * m = p * m - m := by rw [← hsum, Nat.add_sub_cancel_left]
  have hpm_eq : p * m = p ^ (a + 1) + p := by
    calc p * m = p * p ^ a + p := by dsimp only [m]; ring
      _ = p ^ (a + 1) + p := by rw [← pow_succ']
  have hp_lt_pow : p < p ^ (a + 1) := by
    simpa only [pow_one] using Nat.pow_lt_pow_right hp.one_lt (by omega : 1 < a + 1)
  have hpm_lt : p * m < p ^ (a + 2) := by
    rw [hpm_eq]
    exact add_lt_pow_succ_of_le_lt hp.two_le le_rfl hp_lt_pow
  have hlog : Nat.log p (p * m) < a + 2 := Nat.log_lt_of_lt_pow' (Nat.succ_ne_zero _) hpm_lt
  have hset :
      {i ∈ Finset.Ico 1 (a + 2) | (p * m) % p ^ i < m % p ^ i} = {1, a + 1} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hi1, hi_lt⟩, hborrow⟩
      by_cases hi_eq1 : i = 1
      · exact Or.inl hi_eq1
      · have hi2 : 2 ≤ i := by omega
        by_cases hi_le_a : i ≤ a
        · have hpi_gt_p : p < p ^ i := by
            simpa only [pow_one] using Nat.pow_lt_pow_right hp.one_lt (by omega : 1 < i)
          have hpi_gt_1 : 1 < p ^ i := Nat.one_lt_pow (by omega) hp.one_lt
          have hpm_mod : (p * m) % p ^ i = p := by
            have hpow : p ^ (a + 1) = p ^ i * p ^ (a + 1 - i) := by
              rw [← pow_add, Nat.add_sub_of_le (by omega)]
            rw [hpm_eq, hpow, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hpi_gt_p]
          have hm_mod : m % p ^ i = 1 := by
            have hpow : p ^ a = p ^ i * p ^ (a - i) := by
              rw [← pow_add, Nat.add_sub_of_le hi_le_a]
            dsimp only [m]
            rw [hpow, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hpi_gt_1]
          rw [hpm_mod, hm_mod] at hborrow
          exact absurd hborrow (Nat.not_lt.mpr hp.pos)
        · exact Or.inr (by omega)
    · rintro (rfl | rfl)
      · refine ⟨⟨le_rfl, by omega⟩, ?_⟩
        have hpow : p ^ a = p * p ^ (a - 1) := by rw [← pow_succ', Nat.sub_add_cancel ha]
        have hm1 : m % p ^ 1 = 1 := by
          dsimp only [m]
          rw [pow_one, hpow, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hp.one_lt]
        rw [pow_one, Nat.mul_mod_right, ← pow_one p, hm1]
        exact Nat.zero_lt_one
      · refine ⟨⟨by omega, Nat.lt_succ_self _⟩, ?_⟩
        have hm_lt : m < p ^ (a + 1) := by
          rw [← minPowGt_pow_add_one hp ha]
          exact lt_pow_minPowGt hp.one_lt m
        have hp_le : p ≤ p ^ a := by
          simpa only [pow_one] using Nat.pow_le_pow_right hp.pos ha
        rw [hpm_eq, Nat.add_mod_left, Nat.mod_eq_of_lt hp_lt_pow, Nat.mod_eq_of_lt hm_lt]
        exact lt_of_le_of_lt hp_le (Nat.lt_succ_self _)
  rw [hsub, radixCarry_eq_card_mod_lt hp.two_le hm_le hlog, hset,
    Finset.card_pair (by omega : 1 ≠ a + 1)]

/-- Pure-power multiplier witness: for a prime $p$, $a \ge 1$, and $t \ge 1$, the binomial
coefficient $\binom{(p^a + 1) p^t}{(p^a + 1) p^{t - 1}}$ has exact $p$-adic valuation $2$. -/
theorem padicValNat_choose_pure_pow_witness {p a t : ℕ} (hp : p.Prime)
    (ha : 1 ≤ a) (ht : 1 ≤ t) :
    padicValNat p (((p ^ a + 1) * p ^ t).choose ((p ^ a + 1) * p ^ (t - 1))) = 2 := by
  set m := p ^ a + 1
  have hpt : p ^ t = p ^ (t - 1) * p := by
    rw [← pow_succ, Nat.sub_add_cancel ht]
  have hk_le : m * p ^ (t - 1) ≤ m * p ^ t :=
    Nat.mul_le_mul_left m (Nat.pow_le_pow_right hp.pos (Nat.sub_le t 1))
  have hsub : m * p ^ t - m * p ^ (t - 1) = p ^ (t - 1) * ((p - 1) * m) := by
    have hmul : m * p ^ t = p ^ (t - 1) * m + p ^ (t - 1) * ((p - 1) * m) := by
      calc
        m * p ^ t = m * (p ^ (t - 1) * p) := by rw [hpt]
        _ = p ^ (t - 1) * (p * m) := by ring
        _ = p ^ (t - 1) * ((1 + (p - 1)) * m) := by rw [Nat.add_sub_of_le hp.pos]
        _ = p ^ (t - 1) * m + p ^ (t - 1) * ((p - 1) * m) := by ring
    rw [hmul, Nat.mul_comm m (p ^ (t - 1)), Nat.add_sub_cancel_left]
  rw [padicValNat_choose_eq_radixCarry hp hk_le, hsub, Nat.mul_comm m (p ^ (t - 1)),
    radixCarry_mul_pow hp.two_le]
  exact radixCarry_pow_add_one_mul_sub_one_eq_two hp ha

private lemma mul_sub_one_pow_add_one_lt {p a : ℕ} (hp : p.Prime) (ha : 2 ≤ a) :
    (p - 1) * (p ^ a + 1) < p ^ (a + 1) := by
  have hp_lt_pa : p < p ^ a := by
    simpa only [pow_one] using Nat.pow_lt_pow_right hp.one_lt (by omega : 1 < a)
  calc
    (p - 1) * (p ^ a + 1) = (p - 1) * p ^ a + (p - 1) := by ring
    _ < (p - 1) * p ^ a + p ^ a := Nat.add_lt_add_left (by omega) _
    _ = (p - 1 + 1) * p ^ a := by ring
    _ = p * p ^ a := by rw [Nat.sub_add_cancel hp.pos]
    _ = p ^ (a + 1) := (pow_succ' p a).symm

private lemma strict_witness_pure_pow {p a q t lam : ℕ} (hp : p.Prime) (ha : 2 ≤ a)
    (hq2 : 2 ≤ q) (hlam_ge : 1 ≤ lam) (hlam_lt : lam < p) (hq : q = p ^ t * lam) :
    ∃ d, 1 ≤ d ∧ d < q ∧ padicValNat p (((p ^ a + 1) * q).choose ((p ^ a + 1) * d)) ≤ a := by
  set m := p ^ a + 1
  by_cases hlam2 : 2 ≤ lam
  · have hpt_pos : 0 < p ^ t := pow_pos hp.pos t
    have hd1 : 1 ≤ p ^ t := Nat.one_le_pow t p hp.pos
    have hdq : p ^ t < q := by
      rw [hq]
      simpa only [Nat.mul_one] using
        Nat.mul_lt_mul_of_pos_left (by omega : 1 < lam) hpt_pos
    refine ⟨p ^ t, hd1, hdq, ?_⟩
    have hk_le : m * p ^ t ≤ m * q := Nat.mul_le_mul_left m hdq.le
    have hsub : m * q - m * p ^ t = p ^ t * ((lam - 1) * m) := by
      have hmul : m * q = p ^ t * m + p ^ t * ((lam - 1) * m) := by
        calc
          m * q = p ^ t * (lam * m) := by rw [hq]; ring
          _ = p ^ t * ((1 + (lam - 1)) * m) := by rw [Nat.add_sub_of_le hlam_ge]
          _ = p ^ t * m + p ^ t * ((lam - 1) * m) := by ring
      rw [hmul, Nat.mul_comm m (p ^ t), Nat.add_sub_cancel_left]
    have hsum_lt : m + (lam - 1) * m < p ^ (a + 1) := by
      calc
        m + (lam - 1) * m = (1 + (lam - 1)) * m := by ring
        _ = lam * m := by rw [Nat.add_sub_of_le hlam_ge]
        _ ≤ (p - 1) * m := Nat.mul_le_mul_right m (Nat.le_sub_one_of_lt hlam_lt)
        _ < p ^ (a + 1) := mul_sub_one_pow_add_one_lt hp ha
    rw [padicValNat_choose_eq_radixCarry hp hk_le, hsub, Nat.mul_comm m (p ^ t),
      radixCarry_mul_pow hp.two_le]
    exact radixCarry_le_of_add_lt_pow hp.two_le hsum_lt
  · have hlam1 : lam = 1 := by omega
    have ht1 : 1 ≤ t := by
      by_contra! ht0
      have ht_eq : t = 0 := by omega
      rw [hq, ht_eq, pow_zero, hlam1, Nat.mul_one] at hq2
      exact absurd hq2 (by decide)
    have hq_pow : q = p ^ t := by rw [hq, hlam1, Nat.mul_one]
    have hdq : p ^ (t - 1) < q := by
      rw [hq_pow]
      exact Nat.pow_lt_pow_right hp.one_lt (by omega : t - 1 < t)
    refine ⟨p ^ (t - 1), Nat.one_le_pow (t - 1) p hp.pos, hdq, ?_⟩
    rw [hq_pow, padicValNat_choose_pure_pow_witness hp (by omega) ht1]
    exact ha

/-! ### Exceptional Pattern Analysis for Nonzero Suffix -/

private lemma radixCarry_exceptional_pattern {p a lam X : ℕ} (hp : p.Prime) (ha : 2 ≤ a)
    (hlam_lt : lam < p) (hX_le : X ≤ p ^ a)
    (hcarry : a + 1 ≤ Nat.radixCarry p X (lam * (p ^ a + 1))) :
    lam = p - 1 ∧ p ^ a - p + 1 ≤ X ∧ X ≤ p ^ a - 1 := by
  set m := p ^ a + 1
  have hm_lt : lam * m < p ^ (a + 1) :=
    (Nat.mul_le_mul_right m (Nat.le_sub_one_of_lt hlam_lt)).trans_lt
      (mul_sub_one_pow_add_one_lt hp ha)
  have hX_lt_pow : X < p ^ (a + 1) := by
    have hpa_lt : p ^ a < p ^ (a + 1) := Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self a)
    exact hX_le.trans_lt hpa_lt
  have hsum_lt : X + lam * m < p ^ (a + 2) :=
    add_lt_pow_succ_of_le_lt hp.two_le hX_lt_pow.le hm_lt
  rw [radixCarry_eq_card_Ico_of_add_lt_pow hp.two_le hsum_lt] at hcarry
  set S := (Finset.Ico 1 (a + 2)).filter (fun i ↦ p ^ i ≤ X % p ^ i + (lam * m) % p ^ i)
  have hS_eq : S = Finset.Ico 1 (a + 2) := by
    refine Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) ?_
    rw [Nat.card_Ico]
    omega
  have hall : ∀ i ∈ Finset.Ico 1 (a + 2), p ^ i ≤ X % p ^ i + (lam * m) % p ^ i := by
    intro i hi
    rw [← hS_eq] at hi
    exact (Finset.mem_filter.mp hi).2
  have ha1_carry : p ^ (a + 1) ≤ X + lam * m := by
    have h := hall (a + 1) (Finset.mem_Ico.mpr ⟨by omega, Nat.lt_succ_self _⟩)
    rwa [Nat.mod_eq_of_lt hX_lt_pow, Nat.mod_eq_of_lt hm_lt] at h
  have hlam_eq : lam = p - 1 := by
    by_contra! hne
    have hlam_le : lam ≤ p - 2 := by omega
    have hp_lt_pa : p < p ^ a := by
      simpa only [pow_one] using Nat.pow_lt_pow_right hp.one_lt (by omega : 1 < a)
    have hmul_le : lam * m ≤ (p - 2) * m := Nat.mul_le_mul_right m hlam_le
    have hbad : X + lam * m < p ^ (a + 1) := by
      calc
        X + lam * m ≤ p ^ a + (p - 2) * (p ^ a + 1) := Nat.add_le_add hX_le hmul_le
        _ = (1 + (p - 2)) * p ^ a + (p - 2) := by ring
        _ = (p - 1) * p ^ a + (p - 2) := by rw [show 1 + (p - 2) = p - 1 by omega]
        _ < (p - 1) * p ^ a + p ^ a := Nat.add_lt_add_left (by omega) _
        _ = (p - 1 + 1) * p ^ a := by ring
        _ = p * p ^ a := by rw [Nat.sub_add_cancel hp.pos]
        _ = p ^ (a + 1) := (pow_succ' p a).symm
    exact (ha1_carry.trans_lt hbad).false
  subst hlam_eq
  have hX_lo : p ^ a - p + 1 ≤ X := by
    have hpa_ge : p ≤ p ^ a := by
      simpa only [pow_one] using Nat.pow_le_pow_right hp.pos (by omega : 1 ≤ a)
    have hid : (p ^ a - p + 1) + (p - 1) * m = p ^ (a + 1) := by
      dsimp only [m]
      zify [hpa_ge, hp.pos]
      rw [pow_succ']
      ring
    omega
  have h1_carry : p ≤ X % p + ((p - 1) * m) % p := by
    simpa only [pow_one] using hall 1 (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
  have hmod_rhs : ((p - 1) * m) % p = p - 1 := by
    have hpow : p ^ a = p * p ^ (a - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ a)]
    have hsplit : (p - 1) * m = p * ((p - 1) * p ^ (a - 1)) + (p - 1) := by
      dsimp only [m]
      rw [hpow]
      ring
    rw [hsplit, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega : p - 1 < p)]
  rw [hmod_rhs] at h1_carry
  have hndvd_X : ¬ p ∣ X := fun hdvd ↦ by
    rw [Nat.dvd_iff_mod_eq_zero.mp hdvd, Nat.zero_add] at h1_carry
    omega
  have hX_ne : X ≠ p ^ a := fun heq ↦ hndvd_X (heq ▸ dvd_pow_self p (by omega))
  exact ⟨rfl, hX_lo, by omega⟩

private lemma exceptional_mh_window {p a q t b : ℕ} (hp : p.Prime) (ha : 2 ≤ a)
    (hb0 : 0 < b) (hb_lt : b < p ^ t) (hq_eq : q = p ^ t * (p - 1) + b)
    (hX_lo : p ^ a - p + 1 ≤ ((p ^ a + 1) * b) / p ^ t)
    (hX_hi : ((p ^ a + 1) * b) / p ^ t ≤ p ^ a - 1) :
    let h := p ^ t - b
    1 ≤ h ∧ h < p ^ t ∧ q = p ^ (t + 1) - h ∧
      p ^ t < (p ^ a + 1) * h ∧ (p ^ a + 1) * h < p ^ (t + 1) := by
  intro h
  set m := p ^ a + 1
  set X := (m * b) / p ^ t
  have hh1 : 1 ≤ h := Nat.sub_pos_of_lt hb_lt
  have hh_lt : h < p ^ t := Nat.sub_lt (pow_pos hp.pos t) hb0
  have hbh : b + h = p ^ t := Nat.add_sub_of_le hb_lt.le
  have hq_sub : q = p ^ (t + 1) - h := by
    have hsum : q + h = p ^ (t + 1) := by
      calc
        q + h = p ^ t * (p - 1) + (b + h) := by rw [hq_eq, Nat.add_assoc]
        _ = p ^ t * (p - 1 + 1) := by rw [hbh]; ring
        _ = p ^ (t + 1) := by rw [Nat.sub_add_cancel hp.pos, ← pow_succ]
    omega
  have hpt_pos : 0 < p ^ t := pow_pos hp.pos t
  have hmb_upper : m * b < p ^ a * p ^ t := by
    have hX1 : X + 1 ≤ p ^ a := by
      have hpa_pos : 1 ≤ p ^ a := Nat.one_le_pow a p hp.pos
      omega
    calc
      m * b = (m * b) % p ^ t + p ^ t * X := (Nat.mod_add_div (m * b) (p ^ t)).symm
      _ < (X + 1) * p ^ t := by
        have hlt := Nat.mod_lt (m * b) hpt_pos
        linarith
      _ ≤ p ^ a * p ^ t := Nat.mul_le_mul_right _ hX1
  have hmh_lo : p ^ t < m * h := by
    have hsum : m * b + m * h = p ^ a * p ^ t + p ^ t := by
      calc
        m * b + m * h = m * (b + h) := (Nat.mul_add m b h).symm
        _ = p ^ a * p ^ t + p ^ t := by rw [hbh]; dsimp only [m]; ring
    omega
  have hmh_le : m * h ≤ p ^ (t + 1) := by
    have hpa_ge : p ≤ p ^ a := by
      simpa only [pow_one] using Nat.pow_le_pow_right hp.pos (by omega : 1 ≤ a)
    have hmb_lower : (p ^ a - p + 1) * p ^ t ≤ m * b := by
      calc
        (p ^ a - p + 1) * p ^ t ≤ p ^ t * X := by
          rw [Nat.mul_comm]
          exact Nat.mul_le_mul_left _ hX_lo
        _ ≤ m * b := (Nat.le_add_left _ _).trans_eq (Nat.mod_add_div (m * b) (p ^ t))
    have hsum : m * b + m * h = (p ^ a - p + 1) * p ^ t + p ^ (t + 1) := by
      have hcoef : (p ^ a - p + 1) + p = p ^ a + 1 := by omega
      calc
        m * b + m * h = ((p ^ a - p + 1) + p) * p ^ t := by rw [← Nat.mul_add, hbh, hcoef]
        _ = (p ^ a - p + 1) * p ^ t + p ^ (t + 1) := by rw [Nat.add_mul, ← pow_succ']
    omega
  have hmh_lt : m * h < p ^ (t + 1) := by
    refine lt_of_le_of_ne hmh_le fun heq ↦ not_dvd_pow_add_one hp (by omega : 1 ≤ a) ?_
    have hdvd_pow : m ∣ p ^ (t + 1) := ⟨h, heq.symm⟩
    have hm_gt1 : 1 < m := by
      have hpa : 1 ≤ p ^ a := Nat.one_le_pow a p hp.pos
      omega
    obtain ⟨q_fac, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd hm_gt1.ne'
    have hqp : q_fac = p :=
      (hp.eq_one_or_self_of_dvd q_fac
        (hq_prime.dvd_of_dvd_pow (hq_dvd.trans hdvd_pow))).resolve_left hq_prime.ne_one
    rwa [hqp] at hq_dvd
  exact ⟨hh1, hh_lt, hq_sub, hmh_lo, hmh_lt⟩

private lemma exceptional_t_range {p a q t h : ℕ} (hp : p.Prime) (ha : 2 ≤ a)
    (hq_lt : q < p ^ (2 * a) - p ^ a + 1) (hh1 : 1 ≤ h) (hpt_le : p ^ t ≤ q)
    (hq_sub : q = p ^ (t + 1) - h) (hmh_hi : (p ^ a + 1) * h < p ^ (t + 1)) :
    a ≤ t ∧ t ≤ 2 * a - 2 ∧ h < p ^ (t + 1 - a) ∧ h < p ^ (a - 1) := by
  set m := p ^ a + 1
  have ht_ge : a ≤ t := by
    by_contra! ht_lt
    have hpow_le : p ^ (t + 1) ≤ p ^ a := Nat.pow_le_pow_right hp.pos (by omega : t + 1 ≤ a)
    have hmh_ge : p ^ a + 1 ≤ m * h := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left m hh1
    omega
  have hq_lt_pow : q < p ^ (2 * a) := by
    have hpa_pos : 1 ≤ p ^ a := Nat.one_le_pow a p hp.pos
    have hpa_le : p ^ a ≤ p ^ (2 * a) := Nat.pow_le_pow_right hp.pos (by omega : a ≤ 2 * a)
    omega
  have ht_lt_2a : t < 2 * a := by
    by_contra! hge
    have hbad : p ^ (2 * a) ≤ q := (Nat.pow_le_pow_right hp.pos hge).trans hpt_le
    exact (hq_lt_pow.trans_le hbad).false
  have ht_le : t ≤ 2 * a - 2 := by
    by_contra! hgt
    have ht_eq : t = 2 * a - 1 := by omega
    have ht1 : t + 1 = 2 * a := by omega
    rw [ht1] at hq_sub hmh_hi
    rw [hq_sub] at hq_lt
    have hpa_le : p ^ a ≤ p ^ (2 * a) := Nat.pow_le_pow_right hp.pos (by omega : a ≤ 2 * a)
    have hh_le_q : h ≤ p ^ (2 * a) := by
      by_contra! hgt_pow
      have hbad : m * h > p ^ (2 * a) := by
        have hlt_mh : h < m * h := by
          have hm1 : 1 < m := by
            have hpa : 1 ≤ p ^ a := Nat.one_le_pow a p hp.pos
            omega
          simpa only [Nat.one_mul] using Nat.mul_lt_mul_of_pos_right hm1 hh1
        exact hgt_pow.trans hlt_mh
      exact (hmh_hi.trans hbad).false
    have hh_ge : p ^ a ≤ h := by omega
    have hbad : p ^ (2 * a) < m * h := by
      calc
        p ^ (2 * a) = p ^ a * p ^ a := by rw [← pow_add, show a + a = 2 * a by ring]
        _ < (p ^ a + 1) * p ^ a :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (pow_pos hp.pos a)
        _ ≤ m * h := Nat.mul_le_mul_left m hh_ge
    exact (hmh_hi.trans hbad).false
  have hh_lt_s : h < p ^ (t + 1 - a) := by
    have hmul_lt : p ^ a * h < p ^ a * p ^ (t + 1 - a) := by
      calc
        p ^ a * h < (p ^ a + 1) * h := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hh1
        _ < p ^ (t + 1) := hmh_hi
        _ = p ^ (a + (t + 1 - a)) := by rw [Nat.add_sub_of_le (by omega : a ≤ t + 1)]
        _ = p ^ a * p ^ (t + 1 - a) := pow_add p a (t + 1 - a)
    exact Nat.lt_of_mul_lt_mul_left hmul_lt
  have hh_lt_pred : h < p ^ (a - 1) :=
    hh_lt_s.trans_le (Nat.pow_le_pow_right hp.pos (by omega : t + 1 - a ≤ a - 1))
  exact ⟨ht_ge, ht_le, hh_lt_s, hh_lt_pred⟩

/-! ### Fallback Witness Analysis -/

private lemma two_mul_pow_pred_le {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) :
    2 * p ^ (a - 1) ≤ p ^ a := by
  calc
    2 * p ^ (a - 1) ≤ p * p ^ (a - 1) := Nat.mul_le_mul_right _ hp.two_le
    _ = p ^ (a - 1 + 1) := (pow_succ' p (a - 1)).symm
    _ = p ^ a := by rw [Nat.sub_add_cancel ha]

private lemma fallback_mod_sub_mh_gt {p a t h i : ℕ} (hp : p.Prime) (ha : 2 ≤ a)
    (hai : a ≤ i) (hit : i ≤ t + 1) (hh1 : 1 ≤ h) (hh_lt : h < p ^ (a - 1))
    (hmh_hi : (p ^ a + 1) * h < p ^ (t + 1)) :
    p ^ (a - 1) < (p ^ (t + 1) - (p ^ a + 1) * h) % p ^ i := by
  set m := p ^ a + 1
  set P := p ^ (a - 1)
  set r_mh := h + p ^ a * (h % p ^ (i - a))
  have hpi_eq : p ^ i = p ^ a * p ^ (i - a) := by
    rw [← pow_add, Nat.add_sub_of_le hai]
  have hmh_split : m * h = p ^ i * (h / p ^ (i - a)) + r_mh := by
    calc
      m * h = h + p ^ a * h := by dsimp only [m]; ring
      _ = h + p ^ a * (p ^ (i - a) * (h / p ^ (i - a)) + h % p ^ (i - a)) := by
        rw [Nat.div_add_mod]
      _ = (p ^ a * p ^ (i - a)) * (h / p ^ (i - a)) + (h + p ^ a * (h % p ^ (i - a))) := by
        ring
      _ = p ^ i * (h / p ^ (i - a)) + r_mh := by rw [← hpi_eq]
  have hP2_le : 2 * P ≤ p ^ a := two_mul_pow_pred_le hp (by omega)
  have hmod_lt : h % p ^ (i - a) + 1 ≤ p ^ (i - a) := Nat.mod_lt h (pow_pos hp.pos (i - a))
  have hr_bound : r_mh + P + 1 ≤ p ^ i := by
    calc
      r_mh + P + 1 = (h + 1) + P + p ^ a * (h % p ^ (i - a)) := by dsimp only [r_mh]; ring
      _ ≤ 2 * P + p ^ a * (h % p ^ (i - a)) := by
        have h1 : h + 1 + P ≤ 2 * P := by omega
        exact Nat.add_le_add_right h1 _
      _ ≤ p ^ a + p ^ a * (h % p ^ (i - a)) := Nat.add_le_add_right hP2_le _
      _ = p ^ a * (h % p ^ (i - a) + 1) := by ring
      _ ≤ p ^ a * p ^ (i - a) := Nat.mul_le_mul_left _ hmod_lt
      _ = p ^ i := hpi_eq.symm
  have hr1 : 1 ≤ r_mh := Nat.le_trans hh1 (Nat.le_add_right _ _)
  have hP_pos : 0 < P := pow_pos hp.pos (a - 1)
  have hr_lt_pi : r_mh < p ^ i := by omega
  obtain ⟨C, hC⟩ := Nat.pow_dvd_pow p hit
  have hq_lt_C : h / p ^ (i - a) < C := by
    have hmul_lt : p ^ i * (h / p ^ (i - a)) < p ^ i * C := by
      calc
        p ^ i * (h / p ^ (i - a)) < p ^ i * (h / p ^ (i - a)) + r_mh :=
          Nat.lt_add_of_pos_right hr1
        _ = m * h := hmh_split.symm
        _ < p ^ (t + 1) := hmh_hi
        _ = p ^ i * C := hC
    exact Nat.lt_of_mul_lt_mul_left hmul_lt
  have hR_split : p ^ (t + 1) - m * h = p ^ i * (C - h / p ^ (i - a) - 1) + (p ^ i - r_mh) := by
    have hadd : p ^ i * (C - h / p ^ (i - a) - 1) + (p ^ i - r_mh) + m * h = p ^ (t + 1) := by
      rw [hmh_split]
      have h1 : p ^ i - r_mh + r_mh = p ^ i := Nat.sub_add_cancel hr_lt_pi.le
      have h2 : C - h / p ^ (i - a) - 1 + 1 + h / p ^ (i - a) = C := by omega
      calc
        p ^ i * (C - h / p ^ (i - a) - 1) + (p ^ i - r_mh) + (p ^ i * (h / p ^ (i - a)) + r_mh)
            = p ^ i * (C - h / p ^ (i - a) - 1) + p ^ i * (h / p ^ (i - a)) +
                ((p ^ i - r_mh) + r_mh) := by ring
        _ = p ^ i * C := by rw [h1]; linear_combination p ^ i * h2
        _ = p ^ (t + 1) := hC.symm
    omega
  have hrem_lt : p ^ i - r_mh < p ^ i := Nat.sub_lt (pow_pos hp.pos i) hr1
  rw [hR_split, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hrem_lt]
  omega

private lemma fallback_sub_mh_gt_of_gt {p a t h : ℕ} (hp : p.Prime) (ha : 2 ≤ a)
    (ht_lo : a ≤ t) (ht_hi : t ≤ 2 * a - 2) (hh_lt_s : h < p ^ (t + 1 - a))
    (hmh_hi : (p ^ a + 1) * h < p ^ (t + 1)) :
    p ^ (a - 1) < p ^ (t + 1) - (p ^ a + 1) * h := by
  set m := p ^ a + 1
  set P := p ^ (a - 1)
  set s := t + 1 - a
  have hps_le : p ^ s ≤ P := Nat.pow_le_pow_right hp.pos (by omega : s ≤ a - 1)
  have hR_add_ps : (p ^ (t + 1) - m * h) + p ^ s = m * (p ^ s - h) := by
    have hpow : p ^ a * p ^ s = p ^ (t + 1) := by
      rw [← pow_add, show a + s = t + 1 by omega]
    have hmul : m * p ^ s = p ^ (t + 1) + p ^ s := by
      calc
        m * p ^ s = p ^ a * p ^ s + p ^ s := by dsimp only [m]; ring
        _ = p ^ (t + 1) + p ^ s := by rw [hpow]
    calc
      (p ^ (t + 1) - m * h) + p ^ s = (p ^ (t + 1) + p ^ s) - m * h := by omega
      _ = m * p ^ s - m * h := by rw [hmul]
      _ = m * (p ^ s - h) := (Nat.mul_sub_left_distrib m (p ^ s) h).symm
  have hm_le : m ≤ m * (p ^ s - h) := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left m (by omega : 1 ≤ p ^ s - h)
  have hP2_le : 2 * P ≤ p ^ a := two_mul_pow_pred_le hp (by omega)
  omega

private lemma fallback_no_borrow_below {p a t h i : ℕ} (hp : p.Prime) (ha : 2 ≤ a)
    (ht_lo : a ≤ t) (ht_hi : t ≤ 2 * a - 2) (hh1 : 1 ≤ h) (hh_lt : h < p ^ (a - 1))
    (hh_lt_s : h < p ^ (t + 1 - a)) (hmh_hi : (p ^ a + 1) * h < p ^ (t + 1))
    (hi_le : i ≤ 2 * a - 1) :
    ¬ (p ^ (t + a + 1) + (p ^ (t + 1) - (p ^ a + 1) * h)) % p ^ i <
        ((p ^ a + 1) * p ^ (a - 1)) % p ^ i := by
  set m := p ^ a + 1
  set P := p ^ (a - 1)
  set K := m * P
  set R := p ^ (t + 1) - m * h
  set N := p ^ (t + a + 1) + R
  by_cases hi_pred : i ≤ a - 1
  · have hdvd_K : p ^ i ∣ K := dvd_mul_of_dvd_right (Nat.pow_dvd_pow p hi_pred) m
    rw [Nat.mod_eq_zero_of_dvd hdvd_K]
    exact Nat.not_lt_zero _
  · have hai : a ≤ i := by omega
    have hK_eq : K = p ^ (2 * a - 1) + P := by
      calc
        K = p ^ a * p ^ (a - 1) + P := by dsimp only [K, m, P]; ring
        _ = p ^ (a + (a - 1)) + P := by rw [← pow_add]
        _ = p ^ (2 * a - 1) + P := by rw [show a + (a - 1) = 2 * a - 1 by omega]
    have hP_lt_pi : P < p ^ i := Nat.pow_lt_pow_right hp.one_lt (by omega : a - 1 < i)
    have hK_mod : K % p ^ i = P := by
      obtain ⟨c, hc⟩ := Nat.pow_dvd_pow p hi_le
      rw [hK_eq, hc, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hP_lt_pi]
    have hN_mod : N % p ^ i = R % p ^ i := by
      obtain ⟨c, hc⟩ := Nat.pow_dvd_pow p (by omega : i ≤ t + a + 1)
      rw [show N = p ^ i * c + R by dsimp only [N]; rw [hc], Nat.mul_add_mod_self_left]
    rw [hK_mod, hN_mod, not_lt]
    by_cases hit : i ≤ t + 1
    · exact (fallback_mod_sub_mh_gt hp ha hai hit hh1 hh_lt hmh_hi).le
    · have hR_lt : R < p ^ i := by
        have hR_lt_pow : R < p ^ (t + 1) := by
          have hmh_pos : 0 < m * h := Nat.mul_pos (Nat.succ_pos _) hh1
          dsimp only [R]
          omega
        exact hR_lt_pow.trans (Nat.pow_lt_pow_right hp.one_lt (by omega : t + 1 < i))
      rw [Nat.mod_eq_of_lt hR_lt]
      exact (fallback_sub_mh_gt_of_gt hp ha ht_lo ht_hi hh_lt_s hmh_hi).le

private lemma strict_witness_fallback {p a q t h : ℕ} (hp : p.Prime) (ha : 2 ≤ a)
    (ht_lo : a ≤ t) (ht_hi : t ≤ 2 * a - 2) (hh1 : 1 ≤ h) (hh_lt : h < p ^ (a - 1))
    (hh_lt_s : h < p ^ (t + 1 - a)) (hq_sub : q = p ^ (t + 1) - h)
    (hmh_hi : (p ^ a + 1) * h < p ^ (t + 1)) :
    ∃ d, 1 ≤ d ∧ d < q ∧ padicValNat p (((p ^ a + 1) * q).choose ((p ^ a + 1) * d)) ≤ a := by
  set m := p ^ a + 1
  set P := p ^ (a - 1)
  set R := p ^ (t + 1) - m * h
  set L := t + a + 1
  have hP1 : 1 ≤ P := Nat.one_le_pow (a - 1) p hp.pos
  have hP_lt_pt : P < p ^ t := Nat.pow_lt_pow_right hp.one_lt (by omega : a - 1 < t)
  have hpt_lt_q : p ^ t < q := by
    have hpow_ge : 2 * p ^ t ≤ p ^ (t + 1) := by
      rw [pow_succ']
      exact Nat.mul_le_mul_right _ hp.two_le
    have hh_lt_pt : h < p ^ t := hh_lt.trans hP_lt_pt
    omega
  have hPq : P < q := hP_lt_pt.trans hpt_lt_q
  refine ⟨P, hP1, hPq, ?_⟩
  have hN_eq : m * q = p ^ L + R := by
    have hpow_m : m * p ^ (t + 1) = p ^ L + p ^ (t + 1) := by
      calc
        m * p ^ (t + 1) = p ^ a * p ^ (t + 1) + p ^ (t + 1) := by dsimp only [m]; ring
        _ = p ^ L + p ^ (t + 1) := by rw [← pow_add, show a + (t + 1) = L by ring]
    rw [hq_sub, Nat.mul_sub_left_distrib, hpow_m, Nat.add_sub_assoc hmh_hi.le]
  have hN_lt : m * q < p ^ (L + 1) := by
    have hR_lt_pow : R < p ^ (t + 1) := by
      have hmh_pos : 0 < m * h := Nat.mul_pos (Nat.succ_pos _) hh1
      dsimp only [R]
      omega
    have hpow_lt : p ^ (t + 1) < p ^ L := Nat.pow_lt_pow_right hp.one_lt (by omega : t + 1 < L)
    rw [hN_eq]
    exact add_lt_pow_succ_of_le_lt hp.two_le le_rfl (hR_lt_pow.trans hpow_lt)
  have hlog : Nat.log p (m * q) < L + 1 :=
    Nat.log_lt_of_lt_pow' (Nat.succ_ne_zero _) hN_lt
  have hk_le : m * P ≤ m * q := Nat.mul_le_mul_left m hPq.le
  rw [padicValNat_choose_eq_card_mod_lt hp hk_le hlog, hN_eq]
  have hsub :
      {i ∈ Finset.Ico 1 (L + 1) | (p ^ L + R) % p ^ i < (m * P) % p ^ i} ⊆
        Finset.Ico (2 * a) (L + 1) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_Ico] at hi ⊢
    refine ⟨?_, hi.1.2⟩
    by_contra! hi_lt
    exact fallback_no_borrow_below hp ha ht_lo ht_hi hh1 hh_lt hh_lt_s hmh_hi
      (by omega) hi.2
  calc
    #{i ∈ Finset.Ico 1 (L + 1) | (p ^ L + R) % p ^ i < (m * P) % p ^ i}
        ≤ #(Finset.Ico (2 * a) (L + 1)) := Finset.card_le_card hsub
    _ = L + 1 - 2 * a := Nat.card_Ico (2 * a) (L + 1)
    _ ≤ a := by dsimp only [L]; omega

private lemma strict_witness_nonzero_suffix {p a q t lam b : ℕ} (hp : p.Prime) (ha : 2 ≤ a)
    (hq_lt : q < p ^ (2 * a) - p ^ a + 1) (hpt_le : p ^ t ≤ q) (hlam_lt : lam < p)
    (hb0 : 0 < b) (hb_lt : b < p ^ t) (hq_eq : p ^ t * lam + b = q) :
    ∃ d, 1 ≤ d ∧ d < q ∧ padicValNat p (((p ^ a + 1) * q).choose ((p ^ a + 1) * d)) ≤ a := by
  set m := p ^ a + 1
  have hbq : b < q := hb_lt.trans_le hpt_le
  have hk_le : m * b ≤ m * q := Nat.mul_le_mul_left m hbq.le
  set u := (m * b) % p ^ t
  set X := (m * b) / p ^ t
  have hpt_pos : 0 < p ^ t := pow_pos hp.pos t
  have hu : u < p ^ t := Nat.mod_lt (m * b) hpt_pos
  have hmb_eq : m * b = u + p ^ t * X := (Nat.mod_add_div (m * b) (p ^ t)).symm
  have hsub : m * q - m * b = p ^ t * (lam * m) := by
    have hmq : m * q = m * b + p ^ t * (lam * m) := by
      rw [← hq_eq]
      ring
    rw [hmq, Nat.add_sub_cancel_left]
  have hval_b : padicValNat p ((m * q).choose (m * b)) = Nat.radixCarry p X (lam * m) := by
    rw [padicValNat_choose_eq_radixCarry hp hk_le, hsub, hmb_eq,
      radixCarry_add_mul_pow hp.two_le hu]
  by_cases hle : Nat.radixCarry p X (lam * m) ≤ a
  · exact ⟨b, hb0, hbq, hval_b ▸ hle⟩
  · have hcarry : a + 1 ≤ Nat.radixCarry p X (lam * m) := by omega
    have hX_le : X ≤ p ^ a := by
      have hmb_lt : m * b < p ^ t * m := by
        rw [Nat.mul_comm]
        exact Nat.mul_lt_mul_of_pos_right hb_lt (Nat.succ_pos _)
      exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul hmb_lt)
    obtain ⟨rfl, hX_lo, hX_hi⟩ := radixCarry_exceptional_pattern hp ha hlam_lt hX_le hcarry
    obtain ⟨hh1, _, hq_sub, _, hmh_hi⟩ :=
      exceptional_mh_window hp ha hb0 hb_lt hq_eq.symm hX_lo hX_hi
    obtain ⟨ht_lo, ht_hi, hh_lt_s, hh_lt_pred⟩ :=
      exceptional_t_range hp ha hq_lt hh1 hpt_le hq_sub hmh_hi
    exact strict_witness_fallback hp ha ht_lo ht_hi hh1 hh_lt_pred hh_lt_s hq_sub hmh_hi

/-! ### Strict Witness, Non-Attainment, and Least Extremal Row Theorem -/

/-- Strict witness below the target multiplier: for a prime $p$, $a \ge 2$, and
$2 \le q < p^{2a} - p^a + 1$, there exists a multiplier $1 \le d < q$ such that
$v_p\binom{(p^a + 1) q}{(p^a + 1) d} \le a$. -/
theorem exists_strict_witness_pow_add_one {p a q : ℕ} (hp : p.Prime) (ha : 2 ≤ a)
    (hq2 : 2 ≤ q) (hq_lt : q < p ^ (2 * a) - p ^ a + 1) :
    ∃ d, 1 ≤ d ∧ d < q ∧ padicValNat p (((p ^ a + 1) * q).choose ((p ^ a + 1) * d)) ≤ a := by
  have hq0 : q ≠ 0 := by omega
  set t := Nat.log p q
  set lam := q / p ^ t
  set b := q % p ^ t
  have hpt_pos : 0 < p ^ t := pow_pos hp.pos t
  have hpt_le : p ^ t ≤ q := Nat.pow_log_le_self p hq0
  have hq_lt_pow : q < p ^ (t + 1) := Nat.lt_pow_succ_log_self hp.one_lt q
  have hq_eq : p ^ t * lam + b = q := Nat.div_add_mod q (p ^ t)
  have hlam_ge : 1 ≤ lam := Nat.div_pos hpt_le hpt_pos
  have hlam_lt : lam < p := Nat.div_lt_of_lt_mul (by rwa [← pow_succ])
  have hb_lt : b < p ^ t := Nat.mod_lt q hpt_pos
  by_cases hb : 0 < b
  · exact strict_witness_nonzero_suffix hp ha hq_lt hpt_le hlam_lt hb hb_lt hq_eq
  · have hb0 : b = 0 := Nat.eq_zero_of_not_pos hb
    have hq_pure : q = p ^ t * lam := by rw [← hq_eq, hb0, Nat.add_zero]
    exact strict_witness_pure_pow hp ha hq2 hlam_ge hlam_lt hq_pure

/-- Strict lower-row non-attainment: for a prime $p$, $a \ge 2$, and any admissible row
$N < p^{3a} + 1$ for $p^a + 1$, one has $v_p(G(N; p^a + 1)) \le a$. -/
theorem padicValNat_restrictedBinomGcd_le_of_lt_pow_three_mul_add_one {p a N : ℕ}
    (hp : p.Prime) (ha : 2 ≤ a) (hN : IsAdmissibleRow (p ^ a + 1) N)
    (hNlt : N < p ^ (3 * a) + 1) :
    padicValNat p (restrictedBinomGcd N (p ^ a + 1)) ≤ a := by
  obtain ⟨q, hq2, rfl⟩ := (isAdmissibleRow_iff_exists_mul (Nat.succ_pos _)).mp hN
  have hq_lt : q < p ^ (2 * a) - p ^ a + 1 := by
    rw [← pow_add_one_mul_targetMultiplier p a] at hNlt
    exact Nat.lt_of_mul_lt_mul_left hNlt
  obtain ⟨d, hd1, hdq, hle⟩ := exists_strict_witness_pow_add_one hp ha hq2 hq_lt
  have hk0 : 0 < (p ^ a + 1) * d := Nat.mul_pos (Nat.succ_pos _) hd1
  have hkN : (p ^ a + 1) * d < (p ^ a + 1) * q :=
    Nat.mul_lt_mul_of_pos_left hdq (Nat.succ_pos _)
  exact (padicValNat_restrictedBinomGcd_le_of_dvd hp hk0 hkN (dvd_mul_right _ _)).trans hle

/-- Least extremal row for $p^a + 1$: for every prime $p$ and every integer $a \ge 2$,
$T_p(p^a + 1) = p^{3a} + 1$. -/
theorem leastExtremalRow_pow_add_one {p a : ℕ} (hp : p.Prime) (ha : 2 ≤ a) :
    leastExtremalRow p (p ^ a + 1) = p ^ (3 * a) + 1 := by
  have hm2 : 2 ≤ p ^ a + 1 := by
    have hpa : 1 ≤ p ^ a := Nat.one_le_pow a p hp.pos
    omega
  have hpm : ¬ p ∣ (p ^ a + 1) := not_dvd_pow_add_one hp (by omega)
  have hr : minPowGt p (p ^ a + 1) = a + 1 := minPowGt_pow_add_one hp (by omega)
  rw [leastExtremalRow_eq_iff hp hm2 hpm]
  refine ⟨mem_extremalRows.mpr ⟨isAdmissibleRow_pow_three_mul_add_one hp (by omega), ?_⟩, ?_⟩
  · rw [padicValNat_restrictedBinomGcd_pow_three_mul_add_one hp ha, hr]
  · intro K hK
    obtain ⟨hK_adm, hK_val⟩ := mem_extremalRows.mp hK
    by_contra! hlt
    have hle := padicValNat_restrictedBinomGcd_le_of_lt_pow_three_mul_add_one hp ha hK_adm hlt
    rw [hK_val, hr] at hle
    omega

/-- Least extremal multiplier for $p^a + 1$: for every prime $p$ and integer $a \ge 2$,
$p^{2a} - p^a + 1$ is the least $q \ge 2$ satisfying
$v_p(G((p^a + 1) q; p^a + 1)) = a + 1$. -/
theorem isLeast_multiplier_pow_add_one {p a : ℕ} (hp : p.Prime) (ha : 2 ≤ a) :
    IsLeast
      {q : ℕ | 2 ≤ q ∧ padicValNat p (restrictedBinomGcd ((p ^ a + 1) * q) (p ^ a + 1)) = a + 1}
      (p ^ (2 * a) - p ^ a + 1) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have hpa_lt : p ^ a < p ^ (2 * a) := Nat.pow_lt_pow_right hp.one_lt (by omega : a < 2 * a)
    omega
  · rw [pow_add_one_mul_targetMultiplier p a]
    exact padicValNat_restrictedBinomGcd_pow_three_mul_add_one hp ha
  · rintro q ⟨hq2, hval⟩
    have hN : IsAdmissibleRow (p ^ a + 1) ((p ^ a + 1) * q) :=
      IsAdmissibleRow.mul (Nat.succ_pos _) hq2
    by_contra! hlt
    have hNlt : (p ^ a + 1) * q < p ^ (3 * a) + 1 := by
      rw [← pow_add_one_mul_targetMultiplier p a]
      exact Nat.mul_lt_mul_of_pos_left hlt (Nat.succ_pos _)
    have hle := padicValNat_restrictedBinomGcd_le_of_lt_pow_three_mul_add_one hp ha hN hNlt
    omega

end RestrictedBinomialGcd
