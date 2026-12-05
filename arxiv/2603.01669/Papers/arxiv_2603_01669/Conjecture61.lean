module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. P. Thejitha, S. N. Fathima, "Overcolored
   Partition Restricted by Parity of the Parts", arXiv:2603.01669 (v3),
   https://arxiv.org/abs/2603.01669. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_01669.Defs
public import Papers.arxiv_2603_01669.ThetaDissection

import Papers.arxiv_2603_01669.ModFourEight

/-!
# Unconditional Resolution of Conjecture 6.1

Proves all three congruences of Conjecture 6.1 (`\label{c6.1}`) of
`Paper_4.tex` (`arXiv:2603.01669v3`) unconditionally for all
`k, j, i, n : ℕ` (generalizing the paper's `k ≥ 1` hypothesis to include `k = 0`) under standard
Lean axioms:

- Modulo $2^{k+1}$: $\bar{A}_{2^{k+1}j + 2^k - 1,\, 2^k i + 1}(q) \equiv \phi(q) \pmod{2^{k+1}}$,
  whence $\bar{a}_{2^{k+1}j + 2^k - 1,\, 2^k i + 1}(3n + 2) \equiv 0 \pmod{2^{k+1}}$ since
  $3n + 2$ is never a square.
- Modulo $2^{k+2}$ for $k \ge 1$: $\bar{A}_{2^{k+1}j + 2^k - 1,\, 2^k i + 1}(q) \equiv
  1 + 2 S(q) + i \cdot 2^{k+1}(S(q) + S(q^2)) + (2j + i + 1) \cdot 2^{k+1}(S(q^2) + S(q^4))
  \pmod{2^{k+2}}$, where $S(q) = \sum_{n=1}^\infty q^{n^2}$ (`phiTail`), killing every
  coefficient $q^m$ with $3 \mid m$ and $9 \nmid m$.
- At $k = 0$, $2^{k+2} = 4$ and the modulo $4$ theorem (`overcoloredCount_mod4`) already yields
  $\bar{a}_{r, s}(m) \equiv 0 \pmod 4$ whenever $3 \mid m$ and $9 \nmid m$.

## Main declarations

- `Papers.«arxiv-2603.01669».overcoloredSeries_two_pow_sub_one_zmod`:
  $\bar{A}_{2^{k+1}j + 2^k - 1,\, 2^k i + 1}(q) = \phi(q)$ in $(\mathbb{Z}/2^{k+1}\mathbb{Z})⟦X⟧$.
- `Papers.«arxiv-2603.01669».overcoloredCount_conjecture61_three_mul_add_two`:
  unconditional proof of the $(3n + 2) \pmod{2^{k+1}}$ congruence.
- `Papers.«arxiv-2603.01669».overcoloredSeries_two_pow_sub_one_zmod_succ`:
  exact generating-series expansion in $(\mathbb{Z}/2^{k+2}\mathbb{Z})⟦X⟧$ for $1 \le k$.
- `Papers.«arxiv-2603.01669».overcoloredCount_conjecture61_of_three_dvd_not_nine_dvd`:
  vanishing modulo $2^{k+2}$ at every $m$ satisfying $3 \mid m$ and $9 \nmid m$.
- `Papers.«arxiv-2603.01669».overcoloredCount_conjecture61_nine_mul_add_three`,
  `Papers.«arxiv-2603.01669».overcoloredCount_conjecture61_nine_mul_add_six`,
  `Papers.«arxiv-2603.01669».overcoloredCount_conjecture61`: unconditional proofs of the
  $(9n + 3)$ and $(9n + 6)$ congruences modulo $2^{k+2}$ and bundled resolution of Conjecture 6.1.

## Source correspondence

Corresponds to Section 6 (`\label{c6.1}`, `L528–535`) of
`Paper_4.tex` (`arXiv:2603.01669v3`):
- `L531`: `overcoloredCount_conjecture61_three_mul_add_two`.
- `L532`: `overcoloredCount_conjecture61_nine_mul_add_three`.
- `L533`: `overcoloredCount_conjecture61_nine_mul_add_six`.
- `L528–535`: `overcoloredCount_conjecture61`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2603_01669

open PowerSeries

/-! ### Private Helpers -/

private lemma expand_congr_index {R : Type*} [CommRing R] {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a = b) (f : R⟦X⟧) : expand a ha f = expand b hb f := by
  subst hab
  rfl

private lemma add_two_pow_sub_one_mul_two_pow (k j i : ℕ) :
    ((2 ^ (k + 1) * j + 2 ^ k - 1 : ℕ) : ℤ) + (2 ^ k * i + 1 : ℕ) =
      ((2 * j + i + 1 : ℕ) : ℤ) * (2 ^ k : ℕ) := by
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hle : 1 ≤ 2 ^ (k + 1) * j + 2 ^ k := le_trans h1 (Nat.le_add_left _ _)
  have hnat : (2 ^ (k + 1) * j + 2 ^ k - 1) + (2 ^ k * i + 1) = (2 * j + i + 1) * 2 ^ k := by
    calc
      (2 ^ (k + 1) * j + 2 ^ k - 1) + (2 ^ k * i + 1)
          = (2 ^ (k + 1) * j + 2 ^ k - 1 + 1) + 2 ^ k * i := by ring
      _ = (2 ^ (k + 1) * j + 2 ^ k) + 2 ^ k * i := by rw [Nat.sub_add_cancel hle]
      _ = (2 * j + i + 1) * 2 ^ k := by rw [pow_succ']; ring
  exact_mod_cast hnat

private lemma not_isSquare_three_mul_add_two (n : ℕ) : ¬ IsSquare (3 * n + 2) := by
  rintro ⟨m, hm⟩
  have hmod : (3 * n + 2) % 3 = (m * m) % 3 := by rw [hm]
  have hrhs : (m * m) % 3 = ((m % 3) * (m % 3)) % 3 := Nat.mul_mod m m 3
  have hm3 : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
  rcases hm3 with h0 | h1 | h2
  · simp [h0] at hrhs; omega
  · simp [h1] at hrhs; omega
  · simp [h2] at hrhs; omega

private lemma not_exists_sq_of_three_dvd_not_nine_dvd {m : ℕ} (hm3 : 3 ∣ m) (hm9 : ¬ 9 ∣ m) :
    ¬ ∃ u : ℤ, (m : ℤ) = u ^ 2 := by
  rintro ⟨u, hu⟩
  have hnat : m = u.natAbs ^ 2 := by zify; simpa [sq_abs] using hu
  have h3u : 3 ∣ u.natAbs := Nat.Prime.dvd_of_dvd_pow Nat.prime_three (hnat ▸ hm3)
  obtain ⟨v, hv⟩ := h3u
  apply hm9
  refine ⟨v ^ 2, ?_⟩
  rw [hnat, hv]
  ring

private lemma not_exists_two_mul_sq_of_three_dvd_not_nine_dvd {m : ℕ} (hm3 : 3 ∣ m)
    (hm9 : ¬ 9 ∣ m) : ¬ ∃ u : ℤ, (m : ℤ) = 2 * u ^ 2 := by
  rintro ⟨u, hu⟩
  have hnat : m = 2 * u.natAbs ^ 2 := by zify; simpa [sq_abs] using hu
  have h3mul : 3 ∣ 2 * u.natAbs ^ 2 := hnat ▸ hm3
  have h3sq : 3 ∣ u.natAbs ^ 2 :=
    ((Nat.Prime.dvd_mul Nat.prime_three).mp h3mul).resolve_left (by decide)
  have h3u : 3 ∣ u.natAbs := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3sq
  obtain ⟨v, hv⟩ := h3u
  apply hm9
  refine ⟨2 * v ^ 2, ?_⟩
  rw [hnat, hv]
  ring

private lemma coeff_phiTail_eq_zero_of_three_dvd_not_nine_dvd (R : Type*) [Semiring R] {m : ℕ}
    (hm3 : 3 ∣ m) (hm9 : ¬ 9 ∣ m) : coeff m (phiTail R) = 0 := by
  have hm0 : m ≠ 0 := fun h ↦ hm9 (h ▸ dvd_zero 9)
  rw [coeff_phiTail, ite_eq_right_iff.mpr fun h ↦ absurd h hm0, ite_eq_right_iff]
  intro hsq
  have h3s : 3 ∣ Nat.sqrt m := Nat.Prime.dvd_of_dvd_pow Nat.prime_three (hsq.symm ▸ hm3)
  obtain ⟨v, hv⟩ := h3s
  exfalso
  apply hm9
  refine ⟨v ^ 2, ?_⟩
  rw [← hsq, hv]
  ring

private lemma coeff_expand_phiTail_eq_zero_of_three_dvd_not_nine_dvd (R : Type*) [CommRing R]
    {c m : ℕ} (hc : c ≠ 0) (hc3 : ¬ 3 ∣ c) (hm3 : 3 ∣ m) (hm9 : ¬ 9 ∣ m) :
    coeff m (expand c hc (phiTail R)) = 0 := by
  by_cases hdvd : c ∣ m
  · obtain ⟨q, rfl⟩ := hdvd
    rw [coeff_expand_mul]
    have hq3 : 3 ∣ q := ((Nat.Prime.dvd_mul Nat.prime_three).mp hm3).resolve_left hc3
    have hq9 : ¬ 9 ∣ q := fun hq ↦ hm9 (dvd_mul_of_dvd_right hq c)
    exact coeff_phiTail_eq_zero_of_three_dvd_not_nine_dvd R hq3 hq9
  · exact coeff_expand_of_not_dvd c hc (phiTail R) hdvd

/-! ### Part (1): Series Collapse and Congruence Modulo $2^{k+1}$ -/

section ModTwoPowSucc

/-- In $(\mathbb{Z}/2^{k+1}\mathbb{Z})⟦X⟧$, the overcolored generating series with parameters
$r = 2^{k+1} j + 2^k - 1$ and $s = 2^k i + 1$ collapses to $\phi(q)$. -/
theorem overcoloredSeries_two_pow_sub_one_zmod (k j i : ℕ) :
    overcoloredSeries (ZMod (2 ^ (k + 1))) (2 ^ (k + 1) * j + 2 ^ k - 1) (2 ^ k * i + 1) =
      ramanujanPhi (ZMod (2 ^ (k + 1))) := by
  set R := ZMod (2 ^ (k + 1))
  set r := 2 ^ (k + 1) * j + 2 ^ k - 1
  set s := 2 ^ k * i + 1
  ext m
  have hmlt : m < 2 ^ (m + 1) :=
    lt_trans (Nat.lt_succ_self m) (Nat.lt_pow_self Nat.one_lt_two)
  rw [coeff_overcoloredSeries_eq_coeff_partial_prod R r s (m + 1) m (by omega) hmlt]
  have hfront : ramanujanPhi R ^ s = ramanujanPhi R := by
    dsimp only [s]
    rw [pow_add, pow_one, pow_mul, ramanujanPhi_pow_two_pow_zmod k, one_pow, one_mul]
  have htail :
      (∏ t ∈ Finset.Ico 1 (m + 1),
        expand (2 ^ t) (pow_ne_zero t (NeZero.ne 2))
          (ramanujanPhiPow R (((r : ℤ) + s) * (2 ^ (t - 1) : ℕ)))) = 1 := by
    refine Finset.prod_eq_one fun t _ ↦ ?_
    dsimp only [r, s]
    rw [add_two_pow_sub_one_mul_two_pow k j i, mul_right_comm]
    exact expand_ramanujanPhiPow_mul_two_pow_zmod k (2 ^ t) (pow_ne_zero t (NeZero.ne 2)) _
  rw [hfront, htail, mul_one]

/-- Unconditional congruence $\bar{a}_{2^{k+1}j + 2^k - 1,\, 2^k i + 1}(3n + 2) \equiv 0
\pmod{2^{k+1}}$ for all $k, j, i, n \in \mathbb{N}$. -/
theorem overcoloredCount_conjecture61_three_mul_add_two (k j i n : ℕ) :
    (overcoloredCount (2 ^ (k + 1) * j + 2 ^ k - 1) (2 ^ k * i + 1) (3 * n + 2) : ℤ) ≡
      0 [ZMOD (2 ^ (k + 1) : ℕ)] := by
  have hcoeff := congrArg (coeff (3 * n + 2)) (overcoloredSeries_two_pow_sub_one_zmod k j i)
  rw [coeff_overcoloredSeries,
    coeff_ramanujanPhi_eq_zero (ZMod (2 ^ (k + 1))) (not_isSquare_three_mul_add_two n)] at hcoeff
  rw [← ZMod.intCast_eq_intCast_iff]
  simpa using hcoeff

end ModTwoPowSucc

/-! ### Parts (2)–(3): Next-Level Series Expansion and Congruences Modulo $2^{k+2}$ -/

section ModTwoPowSuccSucc

/-- For $1 \le k$, exact generating-series expansion in $(\mathbb{Z}/2^{k+2}\mathbb{Z})⟦X⟧$ with
parameters $r = 2^{k+1} j + 2^k - 1$ and $s = 2^k i + 1$, expressed in terms of
$S(q) = \sum_{n=1}^\infty q^{n^2}$. -/
theorem overcoloredSeries_two_pow_sub_one_zmod_succ {k : ℕ} (hk : 1 ≤ k) (j i : ℕ) :
    let R := ZMod (2 ^ (k + 2))
    let S := phiTail R
    let S2 := expand 2 (NeZero.ne 2) S
    let S4 := expand 4 (NeZero.ne 4) S
    overcoloredSeries R (2 ^ (k + 1) * j + 2 ^ k - 1) (2 ^ k * i + 1) =
      1 + C (2 : R) * S +
        C (((i * 2 ^ (k + 1) : ℕ) : R)) * (S + S2) +
        C ((((2 * j + i + 1) * 2 ^ (k + 1) : ℕ) : R)) * (S2 + S4) := by
  dsimp only
  set R := ZMod (2 ^ (k + 2))
  set r := 2 ^ (k + 1) * j + 2 ^ k - 1
  set s := 2 ^ k * i + 1
  set M := 2 * j + i + 1
  set S := phiTail R
  set S2 := expand 2 (NeZero.ne 2) S
  set S4 := expand 4 (NeZero.ne 4) S
  ext m
  have hmlt : m < 2 ^ (m + 2) :=
    lt_trans (Nat.lt_succ_self m)
      (lt_trans (Nat.lt_pow_self Nat.one_lt_two)
        (Nat.pow_lt_pow_right Nat.one_lt_two (by omega)))
  rw [coeff_overcoloredSeries_eq_coeff_partial_prod R r s (m + 2) m (by omega) hmlt]
  have htail :
      (∏ t ∈ Finset.Ico 1 (m + 2),
        expand (2 ^ t) (pow_ne_zero t (NeZero.ne 2))
          (ramanujanPhiPow R (((r : ℤ) + s) * (2 ^ (t - 1) : ℕ)))) =
        1 + C (((M * 2 ^ (k + 1) : ℕ) : R)) * (S2 + S4) := by
    rw [Finset.prod_eq_prod_Ico_succ_bot (by omega : 1 < m + 2)]
    have hrest :
        (∏ t ∈ Finset.Ico 2 (m + 2),
          expand (2 ^ t) (pow_ne_zero t (NeZero.ne 2))
            (ramanujanPhiPow R (((r : ℤ) + s) * (2 ^ (t - 1) : ℕ)))) = 1 := by
      refine Finset.prod_eq_one fun t ht ↦ ?_
      rw [Finset.mem_Ico] at ht
      have hpow : (2 ^ (t - 1) : ℕ) = 2 ^ (t - 2) * 2 := by
        rw [← pow_succ, show t - 2 + 1 = t - 1 by omega]
      have hexp : ((r : ℤ) + s) * (2 ^ (t - 1) : ℕ) =
          ((M : ℤ) * (2 ^ (t - 2) : ℕ)) * (2 ^ (k + 1) : ℕ) := by
        dsimp only [r, s, M]
        rw [add_two_pow_sub_one_mul_two_pow k j i, hpow, Nat.cast_mul, pow_succ]
        push_cast
        ring
      rw [hexp]
      exact expand_ramanujanPhiPow_mul_two_pow_zmod (k + 1) (2 ^ t)
        (pow_ne_zero t (NeZero.ne 2)) _
    rw [hrest, mul_one, expand_congr_index _ (NeZero.ne 2) (pow_one 2),
      Nat.sub_self, pow_zero, Nat.cast_one, mul_one]
    have hM : ((r : ℤ) + s) = (M : ℤ) * (2 ^ k : ℕ) := by
      dsimp only [r, s, M]
      exact add_two_pow_sub_one_mul_two_pow k j i
    rw [hM, ramanujanPhiPow_mul_two_pow_zmod_succ hk (M : ℤ),
      map_add, map_one, map_mul, expand_C, map_add]
    have hS24 : expand 2 (NeZero.ne 2) S2 = S4 := by
      dsimp only [S2, S4, S]
      rw [← expand_mul]
    rw [hS24]
    congr 2
    push_cast
    rfl
  have hfront : ramanujanPhi R ^ s =
      (1 + C (2 : R) * S) * (1 + C (((i * 2 ^ (k + 1) : ℕ) : R)) * (S + S2)) := by
    dsimp only [s]
    rw [pow_add, pow_one, mul_comm (ramanujanPhi R ^ (2 ^ k * i)),
      ← ramanujanPhiPow_natCast, mul_comm (2 ^ k) i, Nat.cast_mul,
      ramanujanPhi_eq_one_add_two_mul_phiTail,
      ramanujanPhiPow_mul_two_pow_zmod_succ hk (i : ℤ)]
    congr 2
    push_cast
    rfl
  have hc2a : C (2 : R) * C (((i * 2 ^ (k + 1) : ℕ) : R)) = 0 := by
    have hz : ((2 : ℕ) : R) * ((i * 2 ^ (k + 1) : ℕ) : R) = 0 := by
      rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
      exact ⟨i, by rw [pow_succ']; ring⟩
    simpa [← map_mul] using congrArg C hz
  have hc2b : C (2 : R) * C (((M * 2 ^ (k + 1) : ℕ) : R)) = 0 := by
    have hz : ((2 : ℕ) : R) * ((M * 2 ^ (k + 1) : ℕ) : R) = 0 := by
      rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
      exact ⟨M, by rw [pow_succ']; ring⟩
    simpa [← map_mul] using congrArg C hz
  have hcab : C (((i * 2 ^ (k + 1) : ℕ) : R)) * C (((M * 2 ^ (k + 1) : ℕ) : R)) = 0 := by
    have hz : ((i * 2 ^ (k + 1) : ℕ) : R) * ((M * 2 ^ (k + 1) : ℕ) : R) = 0 := by
      rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
      have hd : 2 ^ (k + 2) ∣ 2 ^ (k + 1) * 2 ^ (k + 1) := by
        rw [← pow_add]
        exact Nat.pow_dvd_pow 2 (by omega)
      obtain ⟨q, hq⟩ := hd
      refine ⟨i * M * q, ?_⟩
      calc
        i * 2 ^ (k + 1) * (M * 2 ^ (k + 1))
            = i * M * (2 ^ (k + 1) * 2 ^ (k + 1)) := by ring
        _ = 2 ^ (k + 2) * (i * M * q) := by rw [hq]; ring
    rw [← map_mul, hz, map_zero]
  have hprod :
      (1 + C (2 : R) * S) * (1 + C (((i * 2 ^ (k + 1) : ℕ) : R)) * (S + S2)) *
          (1 + C (((M * 2 ^ (k + 1) : ℕ) : R)) * (S2 + S4)) =
        1 + C (2 : R) * S +
          C (((i * 2 ^ (k + 1) : ℕ) : R)) * (S + S2) +
          C (((M * 2 ^ (k + 1) : ℕ) : R)) * (S2 + S4) := by
    linear_combination
      (S * (S + S2) * (1 + C (((M * 2 ^ (k + 1) : ℕ) : R)) * (S2 + S4))) * hc2a +
      (S * (S2 + S4)) * hc2b +
      ((S + S2) * (S2 + S4)) * hcab
  rw [hfront, htail, hprod]

/-- Unconditional vanishing $\bar{a}_{2^{k+1}j + 2^k - 1,\, 2^k i + 1}(m) \equiv 0
\pmod{2^{k+2}}$ for all $k, j, i, m \in \mathbb{N}$ with $3 \mid m$ and $9 \nmid m$. -/
theorem overcoloredCount_conjecture61_of_three_dvd_not_nine_dvd (k j i m : ℕ)
    (hm3 : 3 ∣ m) (hm9 : ¬ 9 ∣ m) :
    (overcoloredCount (2 ^ (k + 1) * j + 2 ^ k - 1) (2 ^ k * i + 1) m : ℤ) ≡
      0 [ZMOD (2 ^ (k + 2) : ℕ)] := by
  cases k with
  | zero =>
    have hm1 : 1 ≤ m := Nat.pos_of_ne_zero fun hm0 ↦ hm9 (hm0 ▸ dvd_zero 9)
    have hmod4 := (overcoloredCount_mod4 (r := 2 ^ (0 + 1) * j + 2 ^ 0 - 1)
      (s := 2 ^ 0 * i + 1) hm1).2.2
      (not_exists_sq_of_three_dvd_not_nine_dvd hm3 hm9)
      (not_exists_two_mul_sq_of_three_dvd_not_nine_dvd hm3 hm9)
    simpa only [zero_add, pow_two, show (4 : ℤ) = ((2 ^ 2 : ℕ) : ℤ) from rfl] using hmod4
  | succ k =>
    have hk : 1 ≤ k + 1 := by omega
    have hm0 : m ≠ 0 := fun h ↦ hm9 (h ▸ dvd_zero 9)
    have hcoeff := congrArg (coeff m) (overcoloredSeries_two_pow_sub_one_zmod_succ hk j i)
    rw [coeff_overcoloredSeries, map_add, map_add, map_add, coeff_one,
      ite_eq_right_iff.mpr fun h ↦ absurd h hm0, zero_add, coeff_C_mul, coeff_C_mul, coeff_C_mul,
      map_add, map_add,
      coeff_phiTail_eq_zero_of_three_dvd_not_nine_dvd _ hm3 hm9,
      coeff_expand_phiTail_eq_zero_of_three_dvd_not_nine_dvd _ (NeZero.ne 2) (by decide) hm3 hm9,
      coeff_expand_phiTail_eq_zero_of_three_dvd_not_nine_dvd _ (NeZero.ne 4) (by decide) hm3 hm9]
      at hcoeff
    simp only [add_zero, mul_zero] at hcoeff
    rw [← ZMod.intCast_eq_intCast_iff]
    simpa using hcoeff

/-- Unconditional congruence $\bar{a}_{2^{k+1}j + 2^k - 1,\, 2^k i + 1}(9n + 3) \equiv 0
\pmod{2^{k+2}}$ for all $k, j, i, n \in \mathbb{N}$. -/
theorem overcoloredCount_conjecture61_nine_mul_add_three (k j i n : ℕ) :
    (overcoloredCount (2 ^ (k + 1) * j + 2 ^ k - 1) (2 ^ k * i + 1) (9 * n + 3) : ℤ) ≡
      0 [ZMOD (2 ^ (k + 2) : ℕ)] :=
  overcoloredCount_conjecture61_of_three_dvd_not_nine_dvd k j i (9 * n + 3)
    ⟨3 * n + 1, by ring⟩ (by omega)

/-- Unconditional congruence $\bar{a}_{2^{k+1}j + 2^k - 1,\, 2^k i + 1}(9n + 6) \equiv 0
\pmod{2^{k+2}}$ for all $k, j, i, n \in \mathbb{N}$. -/
theorem overcoloredCount_conjecture61_nine_mul_add_six (k j i n : ℕ) :
    (overcoloredCount (2 ^ (k + 1) * j + 2 ^ k - 1) (2 ^ k * i + 1) (9 * n + 6) : ℤ) ≡
      0 [ZMOD (2 ^ (k + 2) : ℕ)] :=
  overcoloredCount_conjecture61_of_three_dvd_not_nine_dvd k j i (9 * n + 6)
    ⟨3 * n + 2, by ring⟩ (by omega)

/-- Bundled unconditional resolution of all three arithmetic congruences in the concluding
conjecture for $\bar{a}_{2^{k+1}j + 2^k - 1,\, 2^k i + 1}$ across all $k, j, i, n \in \mathbb{N}$.
-/
theorem overcoloredCount_conjecture61 (k j i n : ℕ) :
    ((overcoloredCount (2 ^ (k + 1) * j + 2 ^ k - 1) (2 ^ k * i + 1) (3 * n + 2) : ℤ) ≡
        0 [ZMOD (2 ^ (k + 1) : ℕ)]) ∧
      ((overcoloredCount (2 ^ (k + 1) * j + 2 ^ k - 1) (2 ^ k * i + 1) (9 * n + 3) : ℤ) ≡
        0 [ZMOD (2 ^ (k + 2) : ℕ)]) ∧
      ((overcoloredCount (2 ^ (k + 1) * j + 2 ^ k - 1) (2 ^ k * i + 1) (9 * n + 6) : ℤ) ≡
        0 [ZMOD (2 ^ (k + 2) : ℕ)]) :=
  ⟨overcoloredCount_conjecture61_three_mul_add_two k j i n,
    overcoloredCount_conjecture61_nine_mul_add_three k j i n,
    overcoloredCount_conjecture61_nine_mul_add_six k j i n⟩

end ModTwoPowSuccSucc

end Papers.arxiv_2603_01669
