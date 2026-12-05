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

public import Papers.arxiv_2610_01328.Basic

/-!
# Restricted Binomial GCDs: Sharp Universal Upper Bound

This module formalizes Section 3 of John Fairfax-Ball, *Sharp $p$-adic
Extrema and Least Extremal Rows for Restricted Binomial GCDs* (`arXiv:2610.01328`), proving the
universal upper bound via the three-branch leading-digit witness
construction on $q = N / m = \lambda p^t + b$.

Unlike the informal statement of , the proof never requires $p \nmid m$, so
the formalized theorems hold unconditionally for every prime $p$ and every $m \ge 2$.

## Main declarations

* `RestrictedBinomialGcd.exists_choose_padicValNat_le_of_lt_pow`: for any prime $p$, $m \ge 2$,
  exponent $r$ with $m < p^r$, and admissible row $N$ for $m$, exhibits a selected lower index
  $0 < k < N$ with $m \mid k$ and $v_p\binom{N}{k} \le r$.
* `RestrictedBinomialGcd.padicValNat_restrictedBinomGcd_le_of_lt_pow`: universal bound
  $v_p(G(N; m)) \le r$ whenever $m < p^r$ and $N$ is admissible for $m$.
* `RestrictedBinomialGcd.padicValNat_restrictedBinomGcd_le_minPowGt`: sharp universal upper
  bound $v_p(G(N; m)) \le \mathrm{minPowGt}\,p\,m$, generalized by
  dropping the unused hypothesis $p \nmid m$.

## Source correspondence

* `main.tex`:
  * Witness construction: `exists_choose_padicValNat_le_of_lt_pow`.
  * Proposition: `padicValNat_restrictedBinomGcd_le_of_lt_pow`,
    `padicValNat_restrictedBinomGcd_le_minPowGt` (generalized by dropping the unnecessary
    hypothesis $p \nmid m$).

## Formalization Notes

None.
-/

public section

namespace RestrictedBinomialGcd

private lemma padicValNat_choose_mul_pow_le {p m r c s : ℕ} (hp : p.Prime)
    (hc : 2 ≤ c) (hmc : m * c < p ^ (r + 1)) :
    padicValNat p ((m * (c * p ^ s)).choose (m * p ^ s)) ≤ r := by
  have hc1 : 1 ≤ c := Nat.le_trans (by decide : 1 ≤ 2) hc
  have hk_le : m * p ^ s ≤ m * (c * p ^ s) := by
    refine Nat.mul_le_mul_left m ?_
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right (p ^ s) hc1
  have hsub : m * (c * p ^ s) - m * p ^ s = p ^ s * (m * (c - 1)) := by
    have hmul : m * (c * p ^ s) = p ^ s * m + p ^ s * (m * (c - 1)) := by
      calc
        m * (c * p ^ s) = p ^ s * (m * c) := by ring
        _ = p ^ s * (m * (1 + (c - 1))) := by rw [Nat.add_sub_of_le hc1]
        _ = p ^ s * m + p ^ s * (m * (c - 1)) := by ring
    rw [hmul, Nat.mul_comm m (p ^ s), Nat.add_sub_cancel_left]
  have hsum_lt : m + m * (c - 1) < p ^ (r + 1) := by
    have hsum : m + m * (c - 1) = m * c := by
      calc
        m + m * (c - 1) = m * (1 + (c - 1)) := by ring
        _ = m * c := by rw [Nat.add_sub_of_le hc1]
    rwa [hsum]
  rw [padicValNat_choose_eq_radixCarry hp hk_le, hsub, Nat.mul_comm m (p ^ s),
    radixCarry_mul_pow hp.two_le]
  exact radixCarry_le_of_add_lt_pow hp.two_le hsum_lt

/-- Leading-digit witness construction: for a prime $p$, $m \ge 2$, exponent $r$ with $m < p^r$,
and an admissible row $N$ for $m$, there exists a selected index $0 < k < N$ with $m \mid k$
such that $v_p\binom{N}{k} \le r$. This holds without requiring $p \nmid m$. -/
theorem exists_choose_padicValNat_le_of_lt_pow {p m N r : ℕ} (hp : p.Prime)
    (hm : 2 ≤ m) (hr : m < p ^ r) (hN : IsAdmissibleRow m N) :
    ∃ k, 0 < k ∧ k < N ∧ m ∣ k ∧ padicValNat p (N.choose k) ≤ r := by
  have hm1 : 1 ≤ m := Nat.le_trans (by decide : 1 ≤ 2) hm
  have hm0 : 0 < m := Nat.lt_of_lt_of_le Nat.zero_lt_one hm1
  rcases (isAdmissibleRow_iff_exists_mul hm1).mp hN with ⟨q, hq, rfl⟩
  have hq0 : q ≠ 0 := by omega
  set t := Nat.log p q
  set lam := q / p ^ t
  set b := q % p ^ t
  have hpt_pos : 0 < p ^ t := pow_pos hp.pos t
  have hpt_le : p ^ t ≤ q := Nat.pow_log_le_self p hq0
  have hq_lt : q < p ^ (t + 1) := Nat.lt_pow_succ_log_self hp.one_lt q
  have hq_eq : p ^ t * lam + b = q := Nat.div_add_mod q (p ^ t)
  have hlam_ge : 1 ≤ lam := Nat.div_pos hpt_le hpt_pos
  have hlam_lt : lam < p := Nat.div_lt_of_lt_mul (by rwa [← pow_succ])
  have hb_lt : b < p ^ t := Nat.mod_lt q hpt_pos
  have hmp_lt : m * p < p ^ (r + 1) := by
    rw [pow_succ]
    exact Nat.mul_lt_mul_of_pos_right hr hp.pos
  by_cases hb : 0 < b
  · have hbq : b < q := hb_lt.trans_le hpt_le
    refine ⟨m * b, Nat.mul_pos hm0 hb, Nat.mul_lt_mul_of_pos_left hbq hm0,
      dvd_mul_right m b, ?_⟩
    have hk_le : m * b ≤ m * q := Nat.mul_le_mul_left m hbq.le
    set u := (m * b) % p ^ t
    set X := (m * b) / p ^ t
    have hu : u < p ^ t := Nat.mod_lt (m * b) hpt_pos
    have hmb_eq : m * b = u + p ^ t * X := (Nat.mod_add_div (m * b) (p ^ t)).symm
    have hsub : m * q - m * b = p ^ t * (m * lam) := by
      have hmq : m * q = m * b + p ^ t * (m * lam) := by
        rw [← hq_eq]
        ring
      rw [hmq, Nat.add_sub_cancel_left]
    have hX_lt : X < m := by
      refine Nat.div_lt_of_lt_mul ?_
      rw [Nat.mul_comm (p ^ t) m]
      exact Nat.mul_lt_mul_of_pos_left hb_lt hm0
    have hsum_lt : X + m * lam < p ^ (r + 1) := by
      calc
        X + m * lam < m + m * lam := Nat.add_lt_add_right hX_lt (m * lam)
        _ = m * (lam + 1) := by ring
        _ ≤ m * p := Nat.mul_le_mul_left m hlam_lt
        _ < p ^ (r + 1) := hmp_lt
    rw [padicValNat_choose_eq_radixCarry hp hk_le, hsub, hmb_eq,
      radixCarry_add_mul_pow hp.two_le hu]
    exact radixCarry_le_of_add_lt_pow hp.two_le hsum_lt
  · have hb0 : b = 0 := Nat.eq_zero_of_not_pos hb
    have hq_eq' : q = p ^ t * lam := by
      rw [← hq_eq, hb0, Nat.add_zero]
    by_cases hlam2 : 2 ≤ lam
    · have hlt : p ^ t < q := by
        rw [hq_eq']
        simpa only [Nat.mul_one] using
          Nat.mul_lt_mul_of_pos_left (by omega : 1 < lam) hpt_pos
      refine ⟨m * p ^ t, Nat.mul_pos hm0 hpt_pos, Nat.mul_lt_mul_of_pos_left hlt hm0,
        dvd_mul_right m (p ^ t), ?_⟩
      rw [hq_eq', Nat.mul_comm (p ^ t) lam]
      exact padicValNat_choose_mul_pow_le hp hlam2
        ((Nat.mul_lt_mul_of_pos_left hlam_lt hm0).trans hmp_lt)
    · have hlam1 : lam = 1 := by omega
      have ht1 : 1 ≤ t := by
        by_contra! ht0
        have ht_eq : t = 0 := by omega
        rw [hq_eq', ht_eq, pow_zero, hlam1, Nat.mul_one] at hq
        exact absurd hq (by decide)
      have hq_pow : q = p * p ^ (t - 1) := by
        rw [hq_eq', hlam1, Nat.mul_one, ← pow_succ', Nat.sub_add_cancel ht1]
      have hpt'_pos : 0 < p ^ (t - 1) := pow_pos hp.pos (t - 1)
      have hlt : p ^ (t - 1) < q := by
        rw [hq_pow]
        simpa only [Nat.one_mul] using Nat.mul_lt_mul_of_pos_right hp.one_lt hpt'_pos
      refine ⟨m * p ^ (t - 1), Nat.mul_pos hm0 hpt'_pos,
        Nat.mul_lt_mul_of_pos_left hlt hm0, dvd_mul_right m (p ^ (t - 1)), ?_⟩
      rw [hq_pow]
      exact padicValNat_choose_mul_pow_le hp hp.two_le hmp_lt

/-- For any prime $p$, $m \ge 2$, exponent $r$ with $m < p^r$, and admissible row $N$ for $m$,
one has $v_p(G(N; m)) \le r$. This holds without requiring $p \nmid m$. -/
theorem padicValNat_restrictedBinomGcd_le_of_lt_pow {p m N r : ℕ} (hp : p.Prime)
    (hm : 2 ≤ m) (hr : m < p ^ r) (hN : IsAdmissibleRow m N) :
    padicValNat p (restrictedBinomGcd N m) ≤ r := by
  obtain ⟨k, hk0, hkN, hmk, hle⟩ := exists_choose_padicValNat_le_of_lt_pow hp hm hr hN
  exact (padicValNat_restrictedBinomGcd_le_of_dvd hp hk0 hkN hmk).trans hle

/-- Universal upper bound: for any prime $p$, $m \ge 2$, and admissible row $N$ for $m$,
one has $v_p(G(N; m)) \le \mathrm{minPowGt}\,p\,m$. Unlike the informal source statement,
the bound holds unconditionally without assuming $p \nmid m$. -/
theorem padicValNat_restrictedBinomGcd_le_minPowGt {p m N : ℕ} (hp : p.Prime)
    (hm : 2 ≤ m) (hN : IsAdmissibleRow m N) :
    padicValNat p (restrictedBinomGcd N m) ≤ minPowGt p m :=
  padicValNat_restrictedBinomGcd_le_of_lt_pow hp hm (lt_pow_minPowGt hp.one_lt m) hN

end RestrictedBinomialGcd
