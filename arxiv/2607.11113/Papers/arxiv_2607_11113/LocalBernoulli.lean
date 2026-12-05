module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenming Tang and Hao Zhong,
   "Higher-Order Congruence for Reciprocal Power Sums and Generalized Lehmer-Type Products",
   arXiv:2607.11113 (dated 2026-07-13), https://arxiv.org/abs/2607.11113.
   Original paper copyright (c) 2026 Zhenming Tang and Hao Zhong, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.NumberTheory.BernoulliPolynomial.EulerPolynomial
public import PaperLib.NumberTheory.BernoulliPolynomial.ToddDenominator
public import Papers.arxiv_2607_11113.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Prime-Power Bernoulli Polynomial Congruences

This module develops the prime-power local Bernoulli-polynomial expansions and reciprocal-sum
reductions of Section 2.1 of Zhenming Tang and Hao Zhong, *Higher-Order Congruence for Reciprocal
Power Sums and Generalized Lehmer-Type Products* (`arXiv:2607.11113`, dated `2026-07-13`).

## Main declarations

- `Papers.arxiv_2607_11113.leastPosRes`: least positive residue $s \in \{1, \dots, t\}$ of
  $a$ modulo $t$.
- `Papers.arxiv_2607_11113.isModIntegral_prime_mul_bernoulli`,
  `isModIntegral_prime_mul_eval_bernoulli`, `isModIntegral_eval_bernoulli_intCast_of_odd`,
  `qModEq_prime_pow_div_mul_zero`: $p$-adic denominator bounds for Bernoulli numbers and
  polynomials, and vanishing of $\frac{p^{l r}}{r} B$ modulo $p^{3l - 1}$ for $p \ge 5$,
  $l \ge 1$, $r \ge 3$.
- `Papers.arxiv_2607_11113.recipPowerSum_prime_pow_modEq_sum_sub`: prime-power polynomial
  reduction of $S_m(p^l)$ (`\label{eq:8}`–`\label{eq:14}`).
- `Papers.arxiv_2607_11113.sum_Icc_pow_eq_bernoulli_sub`,
  `sum_Icc_pow_eq_bernoulli_shift_sub`, `sum_Icc_prime_pow_sub_mul_pow_modEq_terms`:
  Faulhaber-Bernoulli polynomial expansions (`\label{eq:15}`–`\label{eq:22}`). Note that Eqs.
  (16)–(18) hold identically for $j \ge 1$ and agree with the full $j \ge 0$ expansion modulo
  $p^{3l-1}$ when $M \ge 3$.
- `Papers.arxiv_2607_11113.sum_Icc_prime_pow_sub_mul_pow_even_modEq_cube_sub_one`,
  `sum_Icc_prime_pow_sub_mul_pow_odd_modEq_cube_sub_one`,
  `sum_Icc_prime_pow_sub_mul_pow_even_cai_modEq`: Lemma 2.1
  and Cai et al.'s even-exponent congruence (`lines 143–146`).
- `Papers.arxiv_2607_11113.sum_Icc_prime_pow_sub_mul_pow_even_modEq_pow`,
  `sum_Icc_prime_pow_sub_mul_pow_odd_modEq_pow_two_mul`: repaired Theorem 2.1 (`\label{eq:25}`
  with `¬ (p - 1 ∣ M)` plus unconditional modulo-$p^{l-1}$ form, and `\label{eq:26}` with
  `¬ (p - 1 ∣ M - 1) ∨ p ∣ M` plus unconditional modulo-$p^{2l-1}$ and modulo-$p^l$ forms).
- `Papers.arxiv_2607_11113.recipPowerSum_prime_pow_modEq_bernoulli_diff`,
  `recipPowerSum_prime_pow_odd_modEq_bernoulli_diff`: prime-power reciprocal sum reductions.

## Source correspondence

- Section 2.1 (`lines 143–146`): `sum_Icc_prime_pow_sub_mul_pow_even_cai_modEq`.
- Section 2.1 (`\label{eq:8}`–`\label{eq:14}`): `inv_pow_modEq_prime_pow_sub`,
  `recipPowerSum_prime_pow_modEq_sum_sub`.
- Section 2.1 (`\label{eq:15}`–`\label{eq:22}`): `sum_Icc_prime_pow_sub_mul_pow_binom`,
  `sum_Icc_pow_eq_bernoulli_sub`, `sum_Icc_pow_eq_bernoulli_shift_sub`,
  `sum_Icc_prime_pow_sub_mul_pow_modEq_terms`.
- Section 2.1 (`\label{eq:23}`, Lemma 2.1):
  `sum_Icc_prime_pow_sub_mul_pow_even_modEq_cube_sub_one`,
  `sum_Icc_prime_pow_sub_mul_pow_odd_modEq_cube_sub_one`.
- Section 2.1 (`\label{eq:25}`, Theorem 2.1):
  `sum_Icc_prime_pow_sub_mul_pow_even_modEq_pow`,
  `sum_Icc_prime_pow_sub_mul_pow_even_modEq_pow_sub_one`,
  `sum_Icc_prime_pow_sub_mul_pow_odd_modEq_pow_two_mul`,
  `sum_Icc_prime_pow_sub_mul_pow_odd_modEq_pow_two_mul_sub_one`,
  `sum_Icc_prime_pow_sub_mul_pow_odd_modEq_pow`.
- Section 2.1:
  `recipPowerSum_prime_pow_modEq_bernoulli_diff`,
  `recipPowerSum_prime_pow_odd_modEq_bernoulli_diff`.

## Formalization Notes

See `README.md#formalization-notes` (Items 2 and 4) for the missing divisibility guards in
Theorem 2.1 (`eq:25`, `eq:26`) and the $j = 0$ boundary difference in Eqs. (16)–(18).
-/

@[expose] public section

namespace Papers.arxiv_2607_11113

open Finset

/-! ### 1. Least Positive Residue and $p$-adic Denominator Bounds -/

/-- Least positive residue of $a$ modulo $t$: equals $t$ when $t \mid a$, and $a \bmod t$
otherwise. -/
def leastPosRes (a t : ℕ) : ℕ :=
  if a % t = 0 then t else a % t

/-- Definitional unfolding of `leastPosRes`. -/
theorem leastPosRes_def (a t : ℕ) :
    leastPosRes a t = if a % t = 0 then t else a % t :=
  rfl

/-- For $t \ge 1$, `leastPosRes a t` is at least $1$. -/
theorem one_le_leastPosRes (a : ℕ) {t : ℕ} (ht : 1 ≤ t) : 1 ≤ leastPosRes a t := by
  rw [leastPosRes_def]
  split_ifs with h
  · exact ht
  · exact Nat.pos_of_ne_zero h

/-- For $t \ge 1$, `leastPosRes a t` is at most $t$. -/
theorem leastPosRes_le (a : ℕ) {t : ℕ} (ht : 1 ≤ t) : leastPosRes a t ≤ t := by
  rw [leastPosRes_def]
  split_ifs with h
  · exact le_rfl
  · exact (Nat.mod_lt a ht).le

/-- For $a \ge 1$, `leastPosRes a t ≤ a`. -/
theorem leastPosRes_le_self {a : ℕ} (ha : 1 ≤ a) (t : ℕ) : leastPosRes a t ≤ a := by
  rw [leastPosRes_def]
  split_ifs with h
  · exact Nat.le_of_dvd ha (Nat.dvd_of_mod_eq_zero h)
  · exact Nat.mod_le a t

/-- Congruence `leastPosRes a t ≡ a [MOD t]`. -/
theorem leastPosRes_modEq (a t : ℕ) : leastPosRes a t ≡ a [MOD t] := by
  rw [leastPosRes_def, Nat.ModEq]
  split_ifs with h
  · rw [Nat.mod_self, h]
  · rw [Nat.mod_mod]

/-- Divisibility $t \mid a - \mathrm{leastPosRes}(a, t)$ for $a \ge 1$. -/
theorem dvd_sub_leastPosRes {a : ℕ} (ha : 1 ≤ a) (t : ℕ) :
    t ∣ a - leastPosRes a t :=
  (Nat.modEq_iff_dvd' (leastPosRes_le_self ha t)).mp (leastPosRes_modEq a t)

/-- For prime $p$, $t \ge 2$, and $p \nmid t$, we have $t \nmid p^l$. -/
theorem not_dvd_prime_pow_of_not_dvd {p l t : ℕ} (hp : p.Prime) (ht2 : 2 ≤ t)
    (hpt : ¬ p ∣ t) : ¬ t ∣ p ^ l := by
  intro hd
  have hmin_prime : t.minFac.Prime := Nat.minFac_prime (by omega)
  have hmin_dvd : t.minFac ∣ p ^ l := (Nat.minFac_dvd t).trans hd
  have hmin_eq : t.minFac = p := (Nat.prime_dvd_prime_iff_eq hmin_prime hp).mp
    (hmin_prime.dvd_of_dvd_pow hmin_dvd)
  exact hpt (hmin_eq ▸ Nat.minFac_dvd t)

/-- For prime $p$, $t \ge 2$, and $p \nmid t$, $(p^l - \mathrm{leastPosRes}(p^l, t)) / t =
\lfloor p^l / t \rfloor$. -/
theorem div_sub_leastPosRes_eq_div {p l t : ℕ} (hp : p.Prime) (ht2 : 2 ≤ t) (hpt : ¬ p ∣ t) :
    (p ^ l - leastPosRes (p ^ l) t) / t = p ^ l / t := by
  have hndvd : ¬ t ∣ p ^ l := not_dvd_prime_pow_of_not_dvd hp ht2 hpt
  have hmod0 : p ^ l % t ≠ 0 := fun h ↦ hndvd (Nat.dvd_of_mod_eq_zero h)
  rw [leastPosRes_def, ite_eq_right hmod0]
  have hdm : t * (p ^ l / t) + p ^ l % t = p ^ l := Nat.div_add_mod (p ^ l) t
  rw [show p ^ l - p ^ l % t = t * (p ^ l / t) by omega, Nat.mul_div_right _ (by omega)]

private lemma pow_factor_prime {p r : ℕ} (hp : p.Prime) (hr : r ≠ 0) :
    ∃ v u : ℕ, u ≠ 0 ∧ ¬ p ∣ u ∧ r = p ^ v * u := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    by_cases hpr : p ∣ r
    · have hrp : r / p < r := Nat.div_lt_self (Nat.pos_of_ne_zero hr) hp.one_lt
      have hrp0 : r / p ≠ 0 :=
        (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hr) hpr) hp.pos).ne'
      obtain ⟨v, u, hu0, hpu, hEq⟩ := ih (r / p) hrp hrp0
      refine ⟨v + 1, u, hu0, hpu, ?_⟩
      calc r = p * (r / p) := (Nat.mul_div_cancel' hpr).symm
        _ = p * (p ^ v * u) := by rw [hEq]
        _ = p ^ (v + 1) * u := by rw [pow_succ']; ring
    · exact ⟨0, r, hr, hpr, by rw [pow_zero, one_mul]⟩

private lemma five_pow_ge_add_three {v : ℕ} (hv : 1 ≤ v) : v + 3 ≤ 5 ^ v := by
  induction v with
  | zero => omega
  | succ v ih =>
    rcases eq_or_ne v 0 with rfl | hv0
    · norm_num
    · have ih' := ih (by omega)
      calc v + 1 + 3 ≤ 5 * (v + 3) := by omega
        _ ≤ 5 * 5 ^ v := Nat.mul_le_mul_left 5 ih'
        _ = 5 ^ (v + 1) := by rw [pow_succ']

/-- For any prime $p$ and any $n \in \mathbb{N}$, $p B_n$ is $p$-integral. -/
theorem isModIntegral_prime_mul_bernoulli {p : ℕ} (hp : p.Prime) (n : ℕ) :
    Rat.IsModIntegral p ((p : ℚ) * bernoulli n) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  rcases eq_or_ne n 1 with rfl | hn1
  · rw [bernoulli_one]
    by_cases hp2 : p = 2
    · subst hp2
      norm_num [Rat.isModIntegral_intCast]
    · have h2p : (2 : ℕ).Coprime p :=
        (hp.coprime_iff_not_dvd.mpr fun hd ↦ by
          have := (Nat.dvd_prime Nat.prime_two).mp hd
          rcases this with h | h <;> simp_all [hp.ne_one]).symm
      exact (Rat.isModIntegral_natCast p p).mul
        ((Rat.isModIntegral_div_two_pow (k := 1) (-1) h2p).congr (by norm_num))
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | hodd
  · have hnk : n = 2 * k := by omega
    subst hnk
    by_cases hpdvd : p ∣ (bernoulli (2 * k)).den
    · set D := (bernoulli (2 * k)).den
      set d := D / p
      have hsq : Squarefree D := Bernoulli.squarefree_den_bernoulli_two_mul k
      have hD_eq : D = p * d := (Nat.mul_div_cancel' hpdvd).symm
      have hd0 : d ≠ 0 := by
        intro hd
        have hD0 : D = 0 := by rw [hD_eq, hd, mul_zero]
        exact (bernoulli (2 * k)).den_nz hD0
      have hndvd_d : ¬ p ∣ d := by
        intro hd
        have hpp : p * p ∣ D := by
          rw [hD_eq]
          exact mul_dvd_mul_left p hd
        exact absurd (hsq p hpp) hp.not_isUnit
      have hdcop : d.Coprime p := (hp.coprime_iff_not_dvd.mpr hndvd_d).symm
      have hEq : (p : ℚ) * bernoulli (2 * k) = ((bernoulli (2 * k)).num : ℚ) / (d : ℚ) := by
        conv_lhs => rw [← Rat.num_div_den (bernoulli (2 * k))]
        have hDQ : (D : ℚ) = (p : ℚ) * (d : ℚ) := by exact_mod_cast hD_eq
        have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
        have hdQ : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd0
        change (p : ℚ) * ((bernoulli (2 * k)).num / (D : ℚ)) = _
        rw [hDQ]
        field_simp [hpQ, hdQ]
      exact (Rat.isModIntegral_and_dvd_num_of_eq_div hd0 hdcop hEq).1
    · have hcop : (bernoulli (2 * k)).den.Coprime p :=
        (hp.coprime_iff_not_dvd.mpr hpdvd).symm
      exact (Rat.isModIntegral_natCast p p).mul hcop
  · rw [bernoulli_eq_zero_of_odd hodd (by rcases hodd with ⟨m, rfl⟩; omega), mul_zero]
    exact Rat.isModIntegral_zero p

/-- For any prime $p$, any $p$-integral rational $x$, and any $n \in \mathbb{N}$,
$p B_n(x)$ is $p$-integral. -/
theorem isModIntegral_prime_mul_eval_bernoulli {p : ℕ} (hp : p.Prime) {x : ℚ}
    (hx : Rat.IsModIntegral p x) (n : ℕ) :
    Rat.IsModIntegral p ((p : ℚ) * (Polynomial.bernoulli n).eval x) := by
  rw [Polynomial.bernoulli_def, Polynomial.eval_finsetSum, Finset.mul_sum]
  refine Rat.isModIntegral_sum _ _ fun i _ ↦ ?_
  rw [Polynomial.eval_monomial]
  have hterm : (p : ℚ) * (bernoulli (n - i) * (n.choose i : ℚ) * x ^ i) =
      (n.choose i : ℚ) * ((p : ℚ) * bernoulli (n - i)) * x ^ i := by ring
  rw [hterm]
  exact ((Rat.isModIntegral_natCast p (n.choose i)).mul
    (isModIntegral_prime_mul_bernoulli hp (n - i))).mul (hx.pow i)

/-- For any odd prime $p > 2$, any odd index $n \in \mathbb{N}$, and any integer $a \in \mathbb{Z}$,
$B_n(a)$ is $p$-integral. -/
theorem isModIntegral_eval_bernoulli_intCast_of_odd {p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    {n : ℕ} (hn : Odd n) (a : ℤ) :
    Rat.IsModIntegral p ((Polynomial.bernoulli n).eval (a : ℚ)) := by
  rcases eq_or_ne n 1 with rfl | hn1
  · rw [Polynomial.bernoulli_one, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    have h2p : (2 : ℕ).Coprime p :=
      (hp.coprime_iff_not_dvd.mpr fun hd ↦ by
        have := Nat.le_of_dvd (by decide) hd; omega).symm
    exact (Rat.isModIntegral_intCast p a).sub
      ((Rat.isModIntegral_div_two_pow (k := 1) 1 h2p).congr (by norm_num))
  · have hnat : ∀ k : ℕ, Rat.IsModIntegral p ((Polynomial.bernoulli n).eval (k : ℚ)) := by
      intro k
      have hn3 : 3 ≤ n := by rcases hn with ⟨m, rfl⟩; omega
      have hB0 : bernoulli n = 0 := bernoulli_eq_zero_of_odd hn (by omega)
      have hf := Polynomial.sum_range_add_pow_eq_bernoulli_sub (R := ℚ) k (n - 1) 0
      simp only [Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id,
        add_zero, zero_add] at hf
      have hn1_eq : ((n - 1 : ℕ) : ℚ) + 1 = (n : ℚ) := by exact_mod_cast (by omega : n - 1 + 1 = n)
      rw [show n - 1 + 1 = n by omega, hn1_eq, Polynomial.bernoulli_eval_zero, hB0, sub_zero] at hf
      rw [← hf]
      exact (Rat.isModIntegral_natCast p n).mul
        (Rat.isModIntegral_sum _ _ fun r _ ↦ (Rat.isModIntegral_natCast p r).pow (n - 1))
    cases a with
    | ofNat k => exact hnat k
    | negSucc k =>
      have hrefl := Polynomial.bernoulli_eval_one_sub n (-((k + 1 : ℕ) : ℚ))
      rw [sub_neg_eq_add, show (1 : ℚ) + ((k + 1 : ℕ) : ℚ) = ((k + 2 : ℕ) : ℚ) by
        push_cast; ring] at hrefl
      have heq : (Polynomial.bernoulli n).eval (Int.negSucc k : ℚ) =
          (-1 : ℚ) ^ n * (Polynomial.bernoulli n).eval ((k + 2 : ℕ) : ℚ) := by
        have hneg : (Int.negSucc k : ℚ) = -((k + 1 : ℕ) : ℚ) := by push_cast; ring
        calc (Polynomial.bernoulli n).eval (Int.negSucc k : ℚ)
            = (-1 : ℚ) ^ n * ((-1 : ℚ) ^ n *
                (Polynomial.bernoulli n).eval (-((k + 1 : ℕ) : ℚ))) := by
                rw [hneg, ← mul_assoc, ← mul_pow]; norm_num
          _ = (-1 : ℚ) ^ n * (Polynomial.bernoulli n).eval ((k + 2 : ℕ) : ℚ) := by
                rw [← hrefl]
      rw [heq]
      exact ((Rat.isModIntegral_intCast p (-1)).pow n).mul (hnat (k + 2))

/-- For any prime $p \ge 5$, $l \ge 1$, $r \ge 3$, and any rational $B$ with $p B$ being
$p$-integral, $\frac{(p^l)^r}{r} B \equiv 0 \pmod{p^{3l - 1}}$. -/
theorem qModEq_prime_pow_div_mul_zero {p l r : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hl : 1 ≤ l)
    (hr : 3 ≤ r) {B : ℚ} (hB : Rat.IsModIntegral p ((p : ℚ) * B)) :
    Rat.QModEq (p ^ (3 * l - 1)) (((p : ℚ) ^ l) ^ r / (r : ℚ) * B) 0 := by
  obtain ⟨v, u, hu0, hpu, hru⟩ := pow_factor_prime hp (by omega : r ≠ 0)
  have hucop : u.Coprime p := (hp.coprime_iff_not_dvd.mpr hpu).symm
  have hv_le : v ≤ (r - 3) * l := by
    rcases eq_or_ne v 0 with rfl | hv0
    · exact Nat.zero_le _
    · have h5 : v + 3 ≤ 5 ^ v := five_pow_ge_add_three (by omega)
      have hpv : 5 ^ v ≤ p ^ v := Nat.pow_le_pow_left hp5 v
      have hpu_le : p ^ v ≤ r := by
        rw [hru]
        exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hu0)
      have hvr : v ≤ r - 3 := by omega
      exact hvr.trans (Nat.le_mul_of_pos_right (r - 3) hl)
  have hpow_ge : 3 * l - 1 ≤ r * l - v - 1 := by
    have h1 : 3 * l + v ≤ r * l := by
      calc 3 * l + v ≤ 3 * l + (r - 3) * l := Nat.add_le_add_left hv_le (3 * l)
        _ = (3 + (r - 3)) * l := by ring
        _ = r * l := by rw [show 3 + (r - 3) = r by omega]
    omega
  have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hpvQ : (p : ℚ) ^ v ≠ 0 := pow_ne_zero v hpQ
  have hrQ : (r : ℚ) = (p : ℚ) ^ v * (u : ℚ) := by exact_mod_cast hru
  have hEq : ((p : ℚ) ^ l) ^ r / (r : ℚ) * B =
      (p : ℚ) ^ (r * l - v - 1) * (((p : ℚ) * B) / (u : ℚ)) := by
    have hsplit : r * l = (r * l - v - 1) + (v + 1) := by omega
    conv_lhs => rw [← pow_mul, mul_comm l r, hsplit, pow_add, pow_succ, hrQ]
    calc ((p : ℚ) ^ (r * l - v - 1) * ((p : ℚ) ^ v * (p : ℚ))) / ((p : ℚ) ^ v * (u : ℚ)) * B
        = ((p : ℚ) ^ v * ((p : ℚ) ^ (r * l - v - 1) * (p : ℚ))) /
            ((p : ℚ) ^ v * (u : ℚ)) * B := by ring
      _ = (((p : ℚ) ^ (r * l - v - 1) * (p : ℚ)) / (u : ℚ)) * B := by
          rw [mul_div_mul_left _ _ hpvQ]
      _ = (p : ℚ) ^ (r * l - v - 1) * (((p : ℚ) * B) / (u : ℚ)) := by ring
  rw [hEq]
  exact Rat.qModEq_mul_prime_pow_zero (hB.div_natCast hu0 hucop) hpow_ge

/-! ### 2. Prime-Power Polynomial Reduction for $S_m(p^l)$ (`eq:8`–`eq:14`) -/

/-- Elementwise reciprocal congruence modulo $p^l$:
$r^{-m} \equiv (-1)^m t^m (p^l - t r)^M \pmod{p^l}$ whenever $p \nmid r$, $p \nmid t$, and
$M + m = h \varphi(p^l)$. -/
theorem inv_pow_modEq_prime_pow_sub {p l t r m M h : ℕ} (hp : p.Prime)
    (hpr : ¬ p ∣ r) (hpt : ¬ p ∣ t) (hM : M + m = h * (p ^ l).totient) :
    Rat.QModEq (p ^ l) (((r : ℚ) ^ (m : ℤ))⁻¹)
      ((-1 : ℚ) ^ m * (t : ℚ) ^ m * ((p ^ l : ℚ) - (t : ℚ) * (r : ℚ)) ^ M) := by
  have hr0 : r ≠ 0 := fun hr ↦ hpr (hr ▸ dvd_zero p)
  have hr_cop : r.Coprime (p ^ l) := (hp.coprime_iff_not_dvd.mpr hpr).symm.pow_right l
  have ht_cop : t.Coprime (p ^ l) := (hp.coprime_iff_not_dvd.mpr hpt).symm.pow_right l
  have htr_cop : (t * r).Coprime (p ^ l) := ht_cop.mul_left hr_cop
  have hL_int : Rat.IsModIntegral (p ^ l) (((r : ℚ) ^ (m : ℤ))⁻¹) := by
    rw [zpow_natCast]
    have hEq : (((r : ℚ) ^ m)⁻¹) = (1 : ℚ) / (((r ^ m : ℕ) : ℚ)) := by
      push_cast; rw [one_div]
    rw [hEq]
    exact (Rat.isModIntegral_one (p ^ l)).div_natCast (pow_ne_zero m hr0) (hr_cop.pow_left m)
  have hR_int : Rat.IsModIntegral (p ^ l)
      ((-1 : ℚ) ^ m * (t : ℚ) ^ m * ((p ^ l : ℚ) - (t : ℚ) * (r : ℚ)) ^ M) :=
    (((Rat.isModIntegral_intCast (p ^ l) (-1)).pow m).mul
      ((Rat.isModIntegral_natCast (p ^ l) t).pow m)).mul
      ((((Rat.isModIntegral_natCast (p ^ l) p).pow l).sub
        ((Rat.isModIntegral_natCast (p ^ l) t).mul (Rat.isModIntegral_natCast (p ^ l) r))).pow M)
  rw [Rat.qModEq_iff_zmodOf_eq hL_int hR_int]
  have hzL : Rat.zmodOf (p ^ l) (((r : ℚ) ^ (m : ℤ))⁻¹) = ((r : ZMod (p ^ l)) ^ m)⁻¹ := by
    rw [zpow_natCast]
    have hEq : (((r : ℚ) ^ m)⁻¹) = (((r ^ m : ℕ) : ℚ))⁻¹ := by push_cast; rfl
    rw [hEq, Rat.zmodOf_natCast_inv (pow_ne_zero m hr0) (hr_cop.pow_left m), Nat.cast_pow]
  have hzR : Rat.zmodOf (p ^ l)
      ((-1 : ℚ) ^ m * (t : ℚ) ^ m * ((p ^ l : ℚ) - (t : ℚ) * (r : ℚ)) ^ M) =
      (-1 : ZMod (p ^ l)) ^ m * (t : ZMod (p ^ l)) ^ m *
        (-(t : ZMod (p ^ l)) * (r : ZMod (p ^ l))) ^ M := by
    have hEqZ : (-1 : ℚ) ^ m * (t : ℚ) ^ m * ((p ^ l : ℚ) - (t : ℚ) * (r : ℚ)) ^ M =
        ((((-1 : ℤ) ^ m * (t : ℤ) ^ m *
          ((p ^ l : ℤ) - (t : ℤ) * (r : ℤ)) ^ M : ℤ)) : ℚ) := by
      push_cast; rfl
    rw [hEqZ, Rat.zmodOf_intCast]
    push_cast
    rw [← Nat.cast_pow p l, ZMod.natCast_self, zero_sub, neg_mul]
  rw [hzL, hzR]
  have : NeZero (p ^ l) := ⟨(pow_pos hp.pos l).ne'⟩
  let ur : (ZMod (p ^ l))ˣ := ZMod.unitOfCoprime r hr_cop
  let utr : (ZMod (p ^ l))ˣ := -(ZMod.unitOfCoprime (t * r) htr_cop)
  have hur : (ur : ZMod (p ^ l)) = (r : ZMod (p ^ l)) := ZMod.coe_unitOfCoprime r hr_cop
  have hutr : (utr : ZMod (p ^ l)) = -(t : ZMod (p ^ l)) * (r : ZMod (p ^ l)) := by
    simp only [utr, Units.val_neg, ZMod.coe_unitOfCoprime, Nat.cast_mul, neg_mul]
  have hutr_pow : (-(t : ZMod (p ^ l)) * (r : ZMod (p ^ l))) ^ (M + m) = 1 := by
    rw [← hutr, hM, mul_comm h _, pow_mul, ← Units.val_pow_eq_pow_val, ZMod.pow_totient,
      Units.val_one, one_pow]
  have hmul : ((-1 : ZMod (p ^ l)) ^ m * (t : ZMod (p ^ l)) ^ m *
      (-(t : ZMod (p ^ l)) * (r : ZMod (p ^ l))) ^ M) * (r : ZMod (p ^ l)) ^ m = 1 := by
    calc ((-1 : ZMod (p ^ l)) ^ m * (t : ZMod (p ^ l)) ^ m *
          (-(t : ZMod (p ^ l)) * (r : ZMod (p ^ l))) ^ M) * (r : ZMod (p ^ l)) ^ m
        = (-(t : ZMod (p ^ l)) * (r : ZMod (p ^ l))) ^ M *
          (-(t : ZMod (p ^ l)) * (r : ZMod (p ^ l))) ^ m := by ring
      _ = (-(t : ZMod (p ^ l)) * (r : ZMod (p ^ l))) ^ (M + m) := (pow_add _ M m).symm
      _ = 1 := hutr_pow
  have hrm_unit : IsUnit ((r : ZMod (p ^ l)) ^ m) := ⟨ur ^ m, by
    rw [Units.val_pow_eq_pow_val, hur]⟩
  calc ((r : ZMod (p ^ l)) ^ m)⁻¹
      = 1 * ((r : ZMod (p ^ l)) ^ m)⁻¹ := (one_mul _).symm
    _ = (((-1 : ZMod (p ^ l)) ^ m * (t : ZMod (p ^ l)) ^ m *
          (-(t : ZMod (p ^ l)) * (r : ZMod (p ^ l))) ^ M) * (r : ZMod (p ^ l)) ^ m) *
          ((r : ZMod (p ^ l)) ^ m)⁻¹ := by rw [hmul]
    _ = (-1 : ZMod (p ^ l)) ^ m * (t : ZMod (p ^ l)) ^ m *
          (-(t : ZMod (p ^ l)) * (r : ZMod (p ^ l))) ^ M := by
        rw [mul_assoc, ZMod.mul_inv_of_unit _ hrm_unit, mul_one]

/-- Prime-power polynomial reduction for $S_m(p^l)$: for prime $p$, $l \ge 1$, $p \nmid t$, and
$M \ge l$ satisfying $M + m = h \varphi(p^l)$,
$$S_m(p^l) \equiv (-1)^m t^m \sum_{r=1}^{\lfloor p^l / t \rfloor} (p^l - t r)^M \pmod{p^l}.$$ -/
theorem recipPowerSum_prime_pow_modEq_sum_sub {p l t m M h : ℕ} (hp : p.Prime) (hl : 1 ≤ l)
    (hpt : ¬ p ∣ t) (hMl : l ≤ M) (hM : M + m = h * (p ^ l).totient) :
    Rat.QModEq (p ^ l) (recipPowerSum t m (p ^ l))
      ((-1 : ℚ) ^ m * (t : ℚ) ^ m *
        ∑ r ∈ Finset.Icc 1 (p ^ l / t), ((p ^ l : ℚ) - (t : ℚ) * (r : ℚ)) ^ M) := by
  rw [recipPowerSum_prime_pow_eq t m hp hl]
  have h1 : Rat.QModEq (p ^ l)
      (∑ r ∈ (Finset.Icc 1 (p ^ l / t)).filter (fun r ↦ ¬ p ∣ r), ((r : ℚ) ^ (m : ℤ))⁻¹)
      (∑ r ∈ (Finset.Icc 1 (p ^ l / t)).filter (fun r ↦ ¬ p ∣ r),
        ((-1 : ℚ) ^ m * (t : ℚ) ^ m * ((p ^ l : ℚ) - (t : ℚ) * (r : ℚ)) ^ M)) := by
    refine Rat.QModEq.sum _ fun r hr ↦ ?_
    exact inv_pow_modEq_prime_pow_sub hp (Finset.mem_filter.mp hr).2 hpt hM
  have hsplit : ∑ r ∈ Finset.Icc 1 (p ^ l / t),
      ((-1 : ℚ) ^ m * (t : ℚ) ^ m * ((p ^ l : ℚ) - (t : ℚ) * (r : ℚ)) ^ M) =
      (∑ r ∈ (Finset.Icc 1 (p ^ l / t)).filter (fun r ↦ ¬ p ∣ r),
        ((-1 : ℚ) ^ m * (t : ℚ) ^ m * ((p ^ l : ℚ) - (t : ℚ) * (r : ℚ)) ^ M)) +
      ∑ r ∈ (Finset.Icc 1 (p ^ l / t)).filter (fun r ↦ p ∣ r),
        ((-1 : ℚ) ^ m * (t : ℚ) ^ m * ((p ^ l : ℚ) - (t : ℚ) * (r : ℚ)) ^ M) := by
    rw [add_comm]
    exact (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (p ^ l / t)) (fun r ↦ p ∣ r) _).symm
  have hdiv0 : Rat.QModEq (p ^ l)
      (∑ r ∈ (Finset.Icc 1 (p ^ l / t)).filter (fun r ↦ p ∣ r),
        ((-1 : ℚ) ^ m * (t : ℚ) ^ m * ((p ^ l : ℚ) - (t : ℚ) * (r : ℚ)) ^ M)) 0 := by
    rw [← Finset.sum_const_zero]
    refine Rat.QModEq.sum _ fun r hr ↦ ?_
    have hpr : p ∣ r := (Finset.mem_filter.mp hr).2
    have hpdvd : (p : ℤ) ∣ (p ^ l : ℤ) - (t : ℤ) * (r : ℤ) := by
      refine dvd_sub (Int.natCast_dvd_natCast.mpr (dvd_pow_self p (by omega))) ?_
      exact dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hpr) (t : ℤ)
    obtain ⟨u, hu⟩ := hpdvd
    have hpow_eq : (-1 : ℚ) ^ m * (t : ℚ) ^ m * ((p ^ l : ℚ) - (t : ℚ) * (r : ℚ)) ^ M =
        (p : ℚ) ^ M * ((-1 : ℚ) ^ m * (t : ℚ) ^ m * (u : ℚ) ^ M) := by
      have huQ : (p ^ l : ℚ) - (t : ℚ) * (r : ℚ) = (p : ℚ) * (u : ℚ) := by exact_mod_cast hu
      rw [huQ, mul_pow]
      ring
    rw [hpow_eq]
    have hInt : Rat.IsModIntegral p ((-1 : ℚ) ^ m * (t : ℚ) ^ m * (u : ℚ) ^ M) :=
      (((Rat.isModIntegral_intCast p (-1)).pow m).mul
        ((Rat.isModIntegral_natCast p t).pow m)).mul ((Rat.isModIntegral_intCast p u).pow M)
    exact Rat.qModEq_mul_prime_pow_zero hInt hMl
  rw [Finset.mul_sum]
  exact h1.trans (((Rat.QModEq.refl _ _).add hdiv0.symm).congr (add_zero _) hsplit.symm)

/-! ### 3. Faulhaber–Bernoulli Expansions and Lemma 2.1 (`eq:15`–`eq:24`) -/

/-- Binomial expansion of $\sum_{r=1}^N (a - t r)^M$. -/
theorem sum_Icc_prime_pow_sub_mul_pow_binom (a t M N : ℕ) :
    (∑ r ∈ Finset.Icc 1 N, ((a : ℚ) - (t : ℚ) * (r : ℚ)) ^ M) =
      ∑ j ∈ Finset.range (M + 1),
        (M.choose j : ℚ) * (a : ℚ) ^ (M - j) * (-(t : ℚ)) ^ j *
          ∑ r ∈ Finset.Icc 1 N, (r : ℚ) ^ j := by
  have hterm : ∀ r ∈ Finset.Icc 1 N,
      ((a : ℚ) - (t : ℚ) * (r : ℚ)) ^ M =
        ∑ j ∈ Finset.range (M + 1),
          (M.choose j : ℚ) * (a : ℚ) ^ (M - j) * (-(t : ℚ)) ^ j * (r : ℚ) ^ j := by
    intro r _
    rw [sub_eq_add_neg, add_comm (a : ℚ), add_pow]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← neg_mul, mul_pow]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.mul_sum]

/-- Faulhaber power-sum identity for $1 \le j$:
$\sum_{r=1}^N r^j = \frac{B_{j+1}(N + 1) - B_{j+1}}{j + 1}$. -/
theorem sum_Icc_pow_eq_bernoulli_sub (N : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    (∑ r ∈ Finset.Icc 1 N, (r : ℚ) ^ j) =
      ((Polynomial.bernoulli (j + 1)).eval ((N + 1 : ℕ) : ℚ) - bernoulli (j + 1)) /
        ((j + 1 : ℕ) : ℚ) := by
  have hrange :
      (∑ r ∈ Finset.Icc 1 N, (r : ℚ) ^ j) = ∑ r ∈ Finset.range (N + 1), (r : ℚ) ^ j := by
    have hsplit : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
      ext r
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hsplit, Finset.sum_insert (by simp), Nat.cast_zero, zero_pow (by omega), zero_add]
  rw [hrange]
  have hf := Polynomial.sum_range_add_pow (R := ℚ) (N + 1) j 0
  simp only [zero_add, add_zero, Polynomial.aeval_def, Algebra.algebraMap_self,
    Polynomial.eval₂_id, Polynomial.bernoulli_eval_zero, RingHom.id_apply] at hf
  have hj1 : ((j + 1 : ℕ) : ℚ) = (j : ℚ) + 1 := by push_cast; rfl
  rw [hf, hj1]
  ring

/-- Shifted Bernoulli expansion of $\sum_{r=1}^N r^j$ for $1 \le j$, with
$s = \mathrm{leastPosRes}(a, t)$, $N = (a - s) / t$, and $\delta = (t - s)/t$. -/
theorem sum_Icc_pow_eq_bernoulli_shift_sub {a t j : ℕ} (ha : 1 ≤ a) (ht : 1 ≤ t) (hj : 1 ≤ j) :
    (∑ r ∈ Finset.Icc 1 ((a - leastPosRes a t) / t), (r : ℚ) ^ j) =
      (1 / ((j + 1 : ℕ) : ℚ)) *
        ((∑ i ∈ Finset.Icc 1 (j + 1),
          (((j + 1).choose i : ℕ) : ℚ) *
            (Polynomial.bernoulli (j + 1 - i)).eval
              (((t - leastPosRes a t : ℕ) : ℚ) / (t : ℚ)) *
            ((a : ℚ) / (t : ℚ)) ^ i) +
          ((Polynomial.bernoulli (j + 1)).eval (((t - leastPosRes a t : ℕ) : ℚ) / (t : ℚ)) -
            bernoulli (j + 1))) := by
  set s := leastPosRes a t
  set N := (a - s) / t
  set δ : ℚ := ((t - s : ℕ) : ℚ) / (t : ℚ)
  have hs_le_t : s ≤ t := leastPosRes_le a ht
  have hs_le_a : s ≤ a := leastPosRes_le_self ha t
  have hdvd : t ∣ a - s := dvd_sub_leastPosRes ha t
  have htQ : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN1 : ((N + 1 : ℕ) : ℚ) = (a : ℚ) / (t : ℚ) + δ := by
    have hmul : N * t = a - s := Nat.div_mul_cancel hdvd
    have hnat : (N + 1) * t + s = a + t := by
      calc (N + 1) * t + s = N * t + t + s := by ring
        _ = (a - s) + t + s := by rw [hmul]
        _ = a + t := by omega
    have hQ : ((N + 1 : ℕ) : ℚ) * (t : ℚ) + (s : ℚ) = (a : ℚ) + (t : ℚ) := by exact_mod_cast hnat
    have hsQ : ((t - s : ℕ) : ℚ) = (t : ℚ) - (s : ℚ) := by
      have hsub : (t - s) + s = t := Nat.sub_add_cancel hs_le_t
      have hsubQ : ((t - s : ℕ) : ℚ) + (s : ℚ) = (t : ℚ) := by exact_mod_cast hsub
      linarith
    dsimp only [δ]
    rw [hsQ]
    field_simp [htQ]
    linarith
  rw [sum_Icc_pow_eq_bernoulli_sub N hj, hN1]
  have hadd := Polynomial.aeval_bernoulli_add (R := ℚ) (j + 1) δ ((a : ℚ) / (t : ℚ))
  simp only [Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id] at hadd
  rw [add_comm ((a : ℚ) / (t : ℚ)) δ, hadd, Finset.sum_range_succ, Nat.choose_self,
    Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one, ← Finset.Ico_add_one_right_eq_Icc]
  have hsum_refl :
      (∑ x ∈ Finset.range (j + 1),
        ((j + 1).choose x : ℚ) * (Polynomial.bernoulli x).eval δ *
          ((a : ℚ) / (t : ℚ)) ^ (j + 1 - x)) =
      ∑ i ∈ Finset.Ico 1 (j + 1 + 1),
        (((j + 1).choose i : ℕ) : ℚ) * (Polynomial.bernoulli (j + 1 - i)).eval δ *
          ((a : ℚ) / (t : ℚ)) ^ i := by
    refine (Finset.sum_bij (fun x _ ↦ j + 1 - x) ?_ ?_ ?_ ?_)
    · intro x hx
      rw [Finset.mem_range] at hx
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    · intro x₁ hx₁ x₂ hx₂ h
      rw [Finset.mem_range] at hx₁ hx₂
      omega
    · intro i hi
      rw [Finset.mem_Ico] at hi
      exact ⟨j + 1 - i, Finset.mem_range.mpr (by omega), by omega⟩
    · intro x hx
      rw [Finset.mem_range] at hx
      rw [show j + 1 - (j + 1 - x) = x by omega, Nat.choose_symm (by omega : x ≤ j + 1)]
  rw [hsum_refl]
  ring

private lemma prod_choose_succ_eq_choose_mul_choose_div (M j i : ℕ) (hjM : j ≤ M) (hi1 : 1 ≤ i)
    (hij : i ≤ j + 1) :
    (M.choose j : ℚ) / ((j + 1 : ℕ) : ℚ) * ((j + 1).choose i : ℚ) =
      (M.choose (j + 1 - i) : ℚ) * ((M - j + i).choose i : ℚ) / ((M - j + i : ℕ) : ℚ) := by
  set k := M - j + i
  have hj1 : ((j + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnat : M.choose j * (j + 1).choose i * k =
      M.choose (j + 1 - i) * k.choose i * (j + 1) := by
    have hL1 := Nat.choose_mul_factorial_mul_factorial hjM
    have hL2 := Nat.choose_mul_factorial_mul_factorial hij
    have hR1 := Nat.choose_mul_factorial_mul_factorial (show j + 1 - i ≤ M by omega)
    have hR2 := Nat.choose_mul_factorial_mul_factorial (show i ≤ k by omega)
    have hsub1 : M - (j + 1 - i) = k - 1 := by omega
    have hsub2 : k - i = M - j := by omega
    have hfac_j : (j + 1).factorial = (j + 1) * j.factorial := Nat.factorial_succ j
    have hfac_k : k.factorial = k * (k - 1).factorial := (Nat.mul_factorial_pred (by omega)).symm
    have hm_pos : 0 < (M - j).factorial * i.factorial * (j + 1 - i).factorial *
        j.factorial * (k - 1).factorial := by positivity
    apply Nat.eq_of_mul_eq_mul_right hm_pos
    calc M.choose j * (j + 1).choose i * k *
          ((M - j).factorial * i.factorial * (j + 1 - i).factorial * j.factorial *
            (k - 1).factorial)
        = (M.choose j * j.factorial * (M - j).factorial) *
            ((j + 1).choose i * i.factorial * (j + 1 - i).factorial) *
            (k * (k - 1).factorial) := by ring
      _ = M.factorial * (j + 1).factorial * k.factorial := by
          rw [hL1, hL2, hfac_k]
      _ = (M.choose (j + 1 - i) * (j + 1 - i).factorial * (M - (j + 1 - i)).factorial) *
            (k.choose i * i.factorial * (k - i).factorial) * ((j + 1) * j.factorial) := by
          rw [hR1, hR2, hfac_j]; ring
      _ = M.choose (j + 1 - i) * k.choose i * (j + 1) *
            ((M - j).factorial * i.factorial * (j + 1 - i).factorial * j.factorial *
              (k - 1).factorial) := by
          rw [hsub1, hsub2]; ring
  have hQ : (M.choose j : ℚ) * ((j + 1).choose i : ℚ) * (k : ℚ) =
      (M.choose (j + 1 - i) : ℚ) * (k.choose i : ℚ) * ((j + 1 : ℕ) : ℚ) := by
    exact_mod_cast hnat
  field_simp [hj1, hk0]
  linarith

private lemma prod_choose_succ_eq_choose_mul_choose_div_zero (M j k : ℕ) (hjM : j < M)
    (hkj : k ≤ j) :
    (M.choose j : ℚ) / ((j + 1 : ℕ) : ℚ) * ((j + 1).choose k : ℚ) =
      (M.choose k : ℚ) * ((j + 1 - k + (M - j) - 1).choose (j + 1 - k) : ℚ) /
        ((M - j : ℕ) : ℚ) := by
  set d := M - j
  set m := j + 1 - k
  have hj1 : ((j + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnat : M.choose j * (j + 1).choose k * d =
      M.choose k * (m + d - 1).choose m * (j + 1) := by
    have hL1 := Nat.choose_mul_factorial_mul_factorial (show j ≤ M by omega)
    have hL2 := Nat.choose_mul_factorial_mul_factorial (show k ≤ j + 1 by omega)
    have hR1 := Nat.choose_mul_factorial_mul_factorial (show k ≤ M by omega)
    have hR2 := Nat.choose_mul_factorial_mul_factorial (show m ≤ m + d - 1 by omega)
    have hsub1 : j + 1 - k = m := rfl
    have hsub2 : M - k = m + d - 1 := by omega
    have hsub3 : m + d - 1 - m = d - 1 := by omega
    have hfac_j : (j + 1).factorial = (j + 1) * j.factorial := Nat.factorial_succ j
    have hfac_d : d.factorial = d * (d - 1).factorial := (Nat.mul_factorial_pred (by omega)).symm
    have hm_pos : 0 < d.factorial * k.factorial * m.factorial * j.factorial *
        (m + d - 1).factorial := by positivity
    apply Nat.eq_of_mul_eq_mul_right hm_pos
    calc M.choose j * (j + 1).choose k * d *
          (d.factorial * k.factorial * m.factorial * j.factorial * (m + d - 1).factorial)
        = (M.choose j * j.factorial * (M - j).factorial) *
            ((j + 1).choose k * k.factorial * (j + 1 - k).factorial) *
            (d * (m + d - 1).factorial) := by rw [hsub1]; ring
      _ = M.factorial * (j + 1).factorial * (d * (m + d - 1).factorial) := by
          rw [hL1, hL2]
      _ = (M.choose k * k.factorial * (M - k).factorial) *
            ((m + d - 1).choose m * m.factorial * (m + d - 1 - m).factorial) *
            ((j + 1) * j.factorial) * d := by
          rw [hR1, hR2, hfac_j]
          ring_nf
      _ = M.choose k * (m + d - 1).choose m * (j + 1) *
            (d.factorial * k.factorial * m.factorial * j.factorial * (m + d - 1).factorial) := by
          rw [hsub2, hsub3, hfac_d]; ring
  have hQ : (M.choose j : ℚ) * ((j + 1).choose k : ℚ) * (d : ℚ) =
      (M.choose k : ℚ) * ((m + d - 1).choose m : ℚ) * ((j + 1 : ℕ) : ℚ) := by
    exact_mod_cast hnat
  field_simp [hj1, hd0]
  linarith

private lemma qModEq_i_sum_zero {p l t M k i₀ : ℕ} {δ : ℚ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hl : 1 ≤ l) (ht : 1 ≤ t) (hpt : ¬ p ∣ t) (hkM : k ≤ M) (hi₀ : 1 ≤ i₀)
    (hr3 : 3 ≤ M - k + i₀) (hδ : Rat.IsModIntegral p δ) :
    Rat.QModEq (p ^ (3 * l - 1))
      ((M.choose k : ℚ) * ((p : ℚ) ^ l) ^ (M - k) * (-(t : ℚ)) ^ k * (1 / ((k + 1 : ℕ) : ℚ)) *
        ∑ i ∈ Finset.Icc i₀ (k + 1),
          (((k + 1).choose i : ℕ) : ℚ) * (Polynomial.bernoulli (k + 1 - i)).eval δ *
            (((p : ℚ) ^ l) / (t : ℚ)) ^ i)
      0 := by
  have ht_cop : t.Coprime p := (hp.coprime_iff_not_dvd.mpr hpt).symm
  have htQ : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Finset.mul_sum, ← Finset.sum_const_zero]
  refine Rat.QModEq.sum _ fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi
  set r := M - k + i
  have hr_ge : 3 ≤ r := by omega
  have hch := prod_choose_succ_eq_choose_mul_choose_div M k i hkM (by omega) hi.2
  have hpow_p : ((p : ℚ) ^ l) ^ (M - k) * (((p : ℚ) ^ l) / (t : ℚ)) ^ i =
      ((p : ℚ) ^ l) ^ r / (t : ℚ) ^ i := by
    rw [div_pow, mul_div_assoc', ← pow_add]
  have hrew : (M.choose k : ℚ) * ((p : ℚ) ^ l) ^ (M - k) * (-(t : ℚ)) ^ k *
      (1 / ((k + 1 : ℕ) : ℚ)) * ((((k + 1).choose i : ℕ) : ℚ) *
        (Polynomial.bernoulli (k + 1 - i)).eval δ * (((p : ℚ) ^ l) / (t : ℚ)) ^ i) =
      ((-(t : ℚ)) ^ k / (t : ℚ) ^ i *
        (M.choose (k + 1 - i) : ℚ) * (r.choose i : ℚ)) *
        (((p : ℚ) ^ l) ^ r / (r : ℚ) * (Polynomial.bernoulli (k + 1 - i)).eval δ) := by
    calc (M.choose k : ℚ) * ((p : ℚ) ^ l) ^ (M - k) * (-(t : ℚ)) ^ k *
          (1 / ((k + 1 : ℕ) : ℚ)) * ((((k + 1).choose i : ℕ) : ℚ) *
            (Polynomial.bernoulli (k + 1 - i)).eval δ * (((p : ℚ) ^ l) / (t : ℚ)) ^ i)
        = ((M.choose k : ℚ) / ((k + 1 : ℕ) : ℚ) * ((k + 1).choose i : ℚ)) *
            (((p : ℚ) ^ l) ^ (M - k) * (((p : ℚ) ^ l) / (t : ℚ)) ^ i) *
            (-(t : ℚ)) ^ k * (Polynomial.bernoulli (k + 1 - i)).eval δ := by ring
      _ = ((M.choose (k + 1 - i) : ℚ) * (r.choose i : ℚ) / (r : ℚ)) *
            (((p : ℚ) ^ l) ^ r / (t : ℚ) ^ i) *
            (-(t : ℚ)) ^ k * (Polynomial.bernoulli (k + 1 - i)).eval δ := by
          rw [hch, hpow_p]
      _ = ((-(t : ℚ)) ^ k / (t : ℚ) ^ i *
            (M.choose (k + 1 - i) : ℚ) * (r.choose i : ℚ)) *
            (((p : ℚ) ^ l) ^ r / (r : ℚ) * (Polynomial.bernoulli (k + 1 - i)).eval δ) := by ring
  have ht_int : Rat.IsModIntegral (p ^ (3 * l - 1))
      ((-(t : ℚ)) ^ k / (t : ℚ) ^ i * (M.choose (k + 1 - i) : ℚ) * (r.choose i : ℚ)) := by
    have hfac_t : Rat.IsModIntegral p ((-(t : ℚ)) ^ k / (t : ℚ) ^ i) := by
      rcases le_or_gt i k with hik | hki
      · have hEq : (-(t : ℚ)) ^ k / (t : ℚ) ^ i = (-1 : ℚ) ^ k * (t : ℚ) ^ (k - i) := by
          have hpow_t : (t : ℚ) ^ k = (t : ℚ) ^ i * (t : ℚ) ^ (k - i) := by
            rw [← pow_add, Nat.add_sub_of_le hik]
          rw [neg_eq_neg_one_mul, mul_pow, hpow_t]
          have hti : (t : ℚ) ^ i ≠ 0 := pow_ne_zero i htQ
          field_simp [hti]
        rw [hEq]
        exact ((Rat.isModIntegral_intCast p (-1)).pow k).mul
          ((Rat.isModIntegral_natCast p t).pow (k - i))
      · have hik1 : i = k + 1 := by omega
        subst hik1
        have hEq : (-(t : ℚ)) ^ k / (t : ℚ) ^ (k + 1) = (-1 : ℚ) ^ k / (t : ℚ) := by
          rw [neg_eq_neg_one_mul, mul_pow, pow_succ]
          have htk : (t : ℚ) ^ k ≠ 0 := pow_ne_zero k htQ
          field_simp [htk, htQ]
        rw [hEq]
        exact ((Rat.isModIntegral_intCast p (-1)).pow k).div_natCast (by omega) ht_cop
    exact Nat.Coprime.pow_right (3 * l - 1)
      ((hfac_t.mul (Rat.isModIntegral_natCast p _)).mul (Rat.isModIntegral_natCast p _))
  rw [hrew]
  have hzero := qModEq_prime_pow_div_mul_zero hp hp5 hl hr_ge
    (isModIntegral_prime_mul_eval_bernoulli hp hδ (k + 1 - i))
  exact (hzero.mul_left ht_int).congr rfl (mul_zero _)

private lemma qModEq_i_zero_term_zero {p l t M k : ℕ} {δ : ℚ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hl : 1 ≤ l) (hkM : 3 ≤ M - k) (hδ : Rat.IsModIntegral p δ) :
    Rat.QModEq (p ^ (3 * l - 1))
      ((M.choose k : ℚ) * ((p : ℚ) ^ l) ^ (M - k) * (-(t : ℚ)) ^ k * (1 / ((k + 1 : ℕ) : ℚ)) *
        ((Polynomial.bernoulli (k + 1)).eval δ - bernoulli (k + 1)))
      0 := by
  have hpoly : (Polynomial.bernoulli (k + 1)).eval δ - bernoulli (k + 1) =
      ∑ m ∈ Finset.range (k + 1),
        (((k + 1).choose m : ℕ) : ℚ) * bernoulli m * δ ^ (k + 1 - m) := by
    have hadd := Polynomial.aeval_bernoulli_add (R := ℚ) (k + 1) 0 δ
    simp only [Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id, zero_add,
      Polynomial.bernoulli_eval_zero] at hadd
    rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self,
      pow_zero, mul_one] at hadd
    rw [hadd, add_sub_cancel_right]
  rw [hpoly, Finset.mul_sum, ← Finset.sum_const_zero]
  refine Rat.QModEq.sum _ fun m hm ↦ ?_
  rw [Finset.mem_range] at hm
  set d := M - k
  have hd3 : 3 ≤ d := hkM
  have hch := prod_choose_succ_eq_choose_mul_choose_div_zero M k m (by omega) (by omega)
  have hrew : (M.choose k : ℚ) * ((p : ℚ) ^ l) ^ d * (-(t : ℚ)) ^ k * (1 / ((k + 1 : ℕ) : ℚ)) *
      ((((k + 1).choose m : ℕ) : ℚ) * bernoulli m * δ ^ (k + 1 - m)) =
      ((-(t : ℚ)) ^ k * δ ^ (k + 1 - m) * (M.choose m : ℚ) *
        ((k + 1 - m + d - 1).choose (k + 1 - m) : ℚ)) *
        (((p : ℚ) ^ l) ^ d / (d : ℚ) * bernoulli m) := by
    calc (M.choose k : ℚ) * ((p : ℚ) ^ l) ^ d * (-(t : ℚ)) ^ k * (1 / ((k + 1 : ℕ) : ℚ)) *
          ((((k + 1).choose m : ℕ) : ℚ) * bernoulli m * δ ^ (k + 1 - m))
        = ((M.choose k : ℚ) / ((k + 1 : ℕ) : ℚ) * ((k + 1).choose m : ℚ)) *
            ((p : ℚ) ^ l) ^ d * (-(t : ℚ)) ^ k * δ ^ (k + 1 - m) * bernoulli m := by ring
      _ = ((M.choose m : ℚ) * ((k + 1 - m + d - 1).choose (k + 1 - m) : ℚ) / (d : ℚ)) *
            ((p : ℚ) ^ l) ^ d * (-(t : ℚ)) ^ k * δ ^ (k + 1 - m) * bernoulli m := by
          rw [hch]
      _ = ((-(t : ℚ)) ^ k * δ ^ (k + 1 - m) * (M.choose m : ℚ) *
            ((k + 1 - m + d - 1).choose (k + 1 - m) : ℚ)) *
            (((p : ℚ) ^ l) ^ d / (d : ℚ) * bernoulli m) := by ring
  have hpref_int : Rat.IsModIntegral (p ^ (3 * l - 1))
      ((-(t : ℚ)) ^ k * δ ^ (k + 1 - m) * (M.choose m : ℚ) *
        ((k + 1 - m + d - 1).choose (k + 1 - m) : ℚ)) :=
    Nat.Coprime.pow_right (3 * l - 1)
      (((((Rat.isModIntegral_natCast p t).neg.pow k).mul (hδ.pow _)).mul
        (Rat.isModIntegral_natCast p _)).mul (Rat.isModIntegral_natCast p _))
  rw [hrew]
  exact ((qModEq_prime_pow_div_mul_zero hp hp5 hl hd3
    (isModIntegral_prime_mul_bernoulli hp m)).mul_left hpref_int).congr rfl (mul_zero _)

private noncomputable def bernoulliTermsAux (p l t M k : ℕ) (δ : ℚ) : ℚ :=
  (M.choose k : ℚ) * ((p : ℚ) ^ l) ^ (M - k) * (-(t : ℚ)) ^ k *
    ((1 / ((k + 1 : ℕ) : ℚ)) *
      ((∑ i ∈ Finset.Icc 1 (k + 1),
        (((k + 1).choose i : ℕ) : ℚ) * (Polynomial.bernoulli (k + 1 - i)).eval δ *
          (((p : ℚ) ^ l) / (t : ℚ)) ^ i) +
        ((Polynomial.bernoulli (k + 1)).eval δ - bernoulli (k + 1))))

private lemma qModEq_term_M_sub_two {p l t M : ℕ} {δ : ℚ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hl : 1 ≤ l) (ht : 1 ≤ t) (hpt : ¬ p ∣ t) (hM : 3 ≤ M) (hδ : Rat.IsModIntegral p δ) :
    Rat.QModEq (p ^ (3 * l - 1)) (bernoulliTermsAux p l t M (M - 2) δ)
      ((-(t : ℚ)) ^ (M - 2) * ((M : ℚ) / 2) * ((p : ℚ) ^ l) ^ 2 *
        ((Polynomial.bernoulli (M - 1)).eval δ - bernoulli (M - 1))) := by
  have hsplit : bernoulliTermsAux p l t M (M - 2) δ =
      ((M.choose (M - 2) : ℚ) * ((p : ℚ) ^ l) ^ (M - (M - 2)) * (-(t : ℚ)) ^ (M - 2) *
        (1 / ((M - 2 + 1 : ℕ) : ℚ)) *
        ∑ i ∈ Finset.Icc 1 (M - 2 + 1),
          (((M - 2 + 1).choose i : ℕ) : ℚ) * (Polynomial.bernoulli (M - 2 + 1 - i)).eval δ *
            (((p : ℚ) ^ l) / (t : ℚ)) ^ i) +
      ((M.choose (M - 2) : ℚ) * ((p : ℚ) ^ l) ^ (M - (M - 2)) * (-(t : ℚ)) ^ (M - 2) *
        (1 / ((M - 2 + 1 : ℕ) : ℚ)) *
        ((Polynomial.bernoulli (M - 2 + 1)).eval δ - bernoulli (M - 2 + 1))) := by
    dsimp only [bernoulliTermsAux]; ring
  rw [hsplit]
  have h1 := qModEq_i_sum_zero (M := M) (k := M - 2) (i₀ := 1) hp hp5 hl ht hpt (by omega)
    (le_refl 1) (by omega) hδ
  have hT3_eq : (M.choose (M - 2) : ℚ) * ((p : ℚ) ^ l) ^ (M - (M - 2)) *
      (-(t : ℚ)) ^ (M - 2) * (1 / ((M - 2 + 1 : ℕ) : ℚ)) *
      ((Polynomial.bernoulli (M - 2 + 1)).eval δ - bernoulli (M - 2 + 1)) =
      (-(t : ℚ)) ^ (M - 2) * ((M : ℚ) / 2) * ((p : ℚ) ^ l) ^ 2 *
        ((Polynomial.bernoulli (M - 1)).eval δ - bernoulli (M - 1)) := by
    rw [show M - 2 + 1 = M - 1 by omega, show M - (M - 2) = 2 by omega,
      Nat.choose_symm (by omega : 2 ≤ M), Nat.choose_two_right]
    have hM1 : ((M - 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hdiv2 : ((M * (M - 1) / 2 : ℕ) : ℚ) = (M : ℚ) * ((M - 1 : ℕ) : ℚ) / 2 := by
      have hdvd2 : 2 ∣ M * (M - 1) := Nat.even_mul_pred_self M |>.two_dvd
      rw [Nat.cast_div hdvd2 (by norm_num), Nat.cast_mul, Nat.cast_ofNat]
    rw [hdiv2]
    field_simp [hM1]
  exact (h1.add (Rat.QModEq.refl _ _)).congr rfl (by rw [zero_add, hT3_eq])

private lemma qModEq_term_M_sub_one {p l t M : ℕ} {δ : ℚ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hl : 1 ≤ l) (ht : 1 ≤ t) (hpt : ¬ p ∣ t) (hM : 3 ≤ M) (hδ : Rat.IsModIntegral p δ) :
    Rat.QModEq (p ^ (3 * l - 1)) (bernoulliTermsAux p l t M (M - 1) δ)
      ((-(t : ℚ)) ^ (M - 1) *
        (-bernoulli M * (p : ℚ) ^ l + (Polynomial.bernoulli M).eval δ * (p : ℚ) ^ l +
          (M : ℚ) * (Polynomial.bernoulli (M - 1)).eval δ * (((p : ℚ) ^ l) ^ 2 / (t : ℚ)))) := by
  have hIcc_split1 : Finset.Icc 1 (M - 1 + 1) = insert 1 (Finset.Icc 2 (M - 1 + 1)) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hsplit : bernoulliTermsAux p l t M (M - 1) δ =
      ((M.choose (M - 1) : ℚ) * ((p : ℚ) ^ l) ^ (M - (M - 1)) * (-(t : ℚ)) ^ (M - 1) *
        (1 / ((M - 1 + 1 : ℕ) : ℚ)) *
        ∑ i ∈ Finset.Icc 2 (M - 1 + 1),
          (((M - 1 + 1).choose i : ℕ) : ℚ) * (Polynomial.bernoulli (M - 1 + 1 - i)).eval δ *
            (((p : ℚ) ^ l) / (t : ℚ)) ^ i) +
      ((M.choose (M - 1) : ℚ) * ((p : ℚ) ^ l) ^ (M - (M - 1)) * (-(t : ℚ)) ^ (M - 1) *
        (1 / ((M - 1 + 1 : ℕ) : ℚ)) *
        ((((M - 1 + 1).choose 1 : ℕ) : ℚ) * (Polynomial.bernoulli (M - 1 + 1 - 1)).eval δ *
          (((p : ℚ) ^ l) / (t : ℚ)) ^ 1 +
        ((Polynomial.bernoulli (M - 1 + 1)).eval δ - bernoulli (M - 1 + 1)))) := by
    dsimp only [bernoulliTermsAux]
    rw [hIcc_split1, Finset.sum_insert (by simp)]
    ring
  rw [hsplit]
  have h1 := qModEq_i_sum_zero (M := M) (k := M - 1) (i₀ := 2) hp hp5 hl ht hpt (by omega)
    (by decide) (by omega) hδ
  have hT2_eq : (M.choose (M - 1) : ℚ) * ((p : ℚ) ^ l) ^ (M - (M - 1)) *
      (-(t : ℚ)) ^ (M - 1) * (1 / ((M - 1 + 1 : ℕ) : ℚ)) *
      ((((M - 1 + 1).choose 1 : ℕ) : ℚ) * (Polynomial.bernoulli (M - 1 + 1 - 1)).eval δ *
        (((p : ℚ) ^ l) / (t : ℚ)) ^ 1 +
      ((Polynomial.bernoulli (M - 1 + 1)).eval δ - bernoulli (M - 1 + 1))) =
      (-(t : ℚ)) ^ (M - 1) *
        (-bernoulli M * (p : ℚ) ^ l + (Polynomial.bernoulli M).eval δ * (p : ℚ) ^ l +
          (M : ℚ) * (Polynomial.bernoulli (M - 1)).eval δ *
            (((p : ℚ) ^ l) ^ 2 / (t : ℚ))) := by
    rw [show M - 1 + 1 = M by omega, show M - (M - 1) = 1 by omega,
      Nat.choose_symm (by omega : 1 ≤ M), Nat.choose_one_right, pow_one, pow_one]
    have hM0 : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hM0]
    ring
  exact (h1.add (Rat.QModEq.refl _ _)).congr rfl (by rw [zero_add, hT2_eq])

private lemma qModEq_term_M {p l t M : ℕ} {δ : ℚ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hl : 1 ≤ l) (ht : 1 ≤ t) (hpt : ¬ p ∣ t) (hM : 3 ≤ M) (hδ : Rat.IsModIntegral p δ) :
    Rat.QModEq (p ^ (3 * l - 1)) (bernoulliTermsAux p l t M M δ)
      ((-(t : ℚ)) ^ M *
        (((Polynomial.bernoulli (M + 1)).eval δ - bernoulli (M + 1)) / ((M + 1 : ℕ) : ℚ) +
          (Polynomial.bernoulli M).eval δ * (((p : ℚ) ^ l) / (t : ℚ)) +
          (M : ℚ) / 2 * (Polynomial.bernoulli (M - 1)).eval δ *
            (((p : ℚ) ^ l) ^ 2 / (t : ℚ) ^ 2))) := by
  have hIcc_splitM : Finset.Icc 1 (M + 1) = insert 1 (insert 2 (Finset.Icc 3 (M + 1))) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hsplit : bernoulliTermsAux p l t M M δ =
      ((M.choose M : ℚ) * ((p : ℚ) ^ l) ^ (M - M) * (-(t : ℚ)) ^ M *
        (1 / ((M + 1 : ℕ) : ℚ)) *
        ∑ i ∈ Finset.Icc 3 (M + 1),
          (((M + 1).choose i : ℕ) : ℚ) * (Polynomial.bernoulli (M + 1 - i)).eval δ *
            (((p : ℚ) ^ l) / (t : ℚ)) ^ i) +
      ((M.choose M : ℚ) * ((p : ℚ) ^ l) ^ (M - M) * (-(t : ℚ)) ^ M *
        (1 / ((M + 1 : ℕ) : ℚ)) *
        ((((M + 1).choose 1 : ℕ) : ℚ) * (Polynomial.bernoulli (M + 1 - 1)).eval δ *
          (((p : ℚ) ^ l) / (t : ℚ)) ^ 1 +
        (((M + 1).choose 2 : ℕ) : ℚ) * (Polynomial.bernoulli (M + 1 - 2)).eval δ *
          (((p : ℚ) ^ l) / (t : ℚ)) ^ 2 +
        ((Polynomial.bernoulli (M + 1)).eval δ - bernoulli (M + 1)))) := by
    dsimp only [bernoulliTermsAux]
    rw [hIcc_splitM, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    ring
  rw [hsplit]
  have h1 := qModEq_i_sum_zero (M := M) (k := M) (i₀ := 3) hp hp5 hl ht hpt le_rfl
    (by decide) (by omega) hδ
  have hT1_eq : (M.choose M : ℚ) * ((p : ℚ) ^ l) ^ (M - M) *
      (-(t : ℚ)) ^ M * (1 / ((M + 1 : ℕ) : ℚ)) *
      ((((M + 1).choose 1 : ℕ) : ℚ) * (Polynomial.bernoulli (M + 1 - 1)).eval δ *
        (((p : ℚ) ^ l) / (t : ℚ)) ^ 1 +
      (((M + 1).choose 2 : ℕ) : ℚ) * (Polynomial.bernoulli (M + 1 - 2)).eval δ *
        (((p : ℚ) ^ l) / (t : ℚ)) ^ 2 +
      ((Polynomial.bernoulli (M + 1)).eval δ - bernoulli (M + 1))) =
      (-(t : ℚ)) ^ M *
        (((Polynomial.bernoulli (M + 1)).eval δ - bernoulli (M + 1)) / ((M + 1 : ℕ) : ℚ) +
          (Polynomial.bernoulli M).eval δ * (((p : ℚ) ^ l) / (t : ℚ)) +
          (M : ℚ) / 2 * (Polynomial.bernoulli (M - 1)).eval δ *
            (((p : ℚ) ^ l) ^ 2 / (t : ℚ) ^ 2)) := by
    rw [Nat.choose_self, Nat.sub_self, pow_zero, Nat.cast_one, one_mul, one_mul,
      Nat.choose_one_right, Nat.add_sub_cancel, show M + 1 - 2 = M - 1 by omega, pow_one,
      Nat.choose_two_right, Nat.add_sub_cancel]
    have hdvd2 : 2 ∣ (M + 1) * M := by
      rw [mul_comm]
      exact (Nat.even_mul_succ_self M).two_dvd
    rw [Nat.cast_div hdvd2 (by norm_num), Nat.cast_mul, Nat.cast_ofNat]
    have hM1 : ((M + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [div_pow]
    field_simp [hM1]
    ring
  exact (h1.add (Rat.QModEq.refl _ _)).congr rfl (by rw [zero_add, hT1_eq])

/-- Explicit decomposition into $T_1, T_2, T_3$ modulo $p^{3l - 1}$: for prime $p \ge 5$,
$M \ge 3$, $l \ge 1$, $t \ge 1$ with $p \nmid t$, letting $s = \mathrm{leastPosRes}(p^l, t)$ and
$\delta = \frac{t - s}{t}$, $\sum_{r=1}^{\lfloor p^l / t \rfloor} (p^l - t r)^M \equiv T_1 + T_2 +
T_3 \pmod{p^{3l - 1}}$. -/
theorem sum_Icc_prime_pow_sub_mul_pow_modEq_terms {p l t M : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hl : 1 ≤ l) (ht : 1 ≤ t) (hpt : ¬ p ∣ t) (hM : 3 ≤ M) :
    let s := leastPosRes (p ^ l) t
    let δ : ℚ := ((t - s : ℕ) : ℚ) / (t : ℚ)
    let T₁ : ℚ := (-(t : ℚ)) ^ M *
      (((Polynomial.bernoulli (M + 1)).eval δ - bernoulli (M + 1)) / ((M + 1 : ℕ) : ℚ) +
        (Polynomial.bernoulli M).eval δ * ((p ^ l : ℚ) / (t : ℚ)) +
        (M : ℚ) / 2 * (Polynomial.bernoulli (M - 1)).eval δ * ((p ^ l : ℚ) ^ 2 / (t : ℚ) ^ 2))
    let T₂ : ℚ := (-(t : ℚ)) ^ (M - 1) *
      (-bernoulli M * (p ^ l : ℚ) + (Polynomial.bernoulli M).eval δ * (p ^ l : ℚ) +
        (M : ℚ) * (Polynomial.bernoulli (M - 1)).eval δ * ((p ^ l : ℚ) ^ 2 / (t : ℚ)))
    let T₃ : ℚ := (-(t : ℚ)) ^ (M - 2) * ((M : ℚ) / 2) * (p ^ l : ℚ) ^ 2 *
      ((Polynomial.bernoulli (M - 1)).eval δ - bernoulli (M - 1))
    Rat.QModEq (p ^ (3 * l - 1))
      (∑ r ∈ Finset.Icc 1 (p ^ l / t), ((p ^ l : ℚ) - (t : ℚ) * (r : ℚ)) ^ M)
      (T₁ + T₂ + T₃) := by
  dsimp only
  set s := leastPosRes (p ^ l) t
  set N := (p ^ l - s) / t
  set δ : ℚ := ((t - s : ℕ) : ℚ) / (t : ℚ)
  have hpl1 : 1 ≤ p ^ l := pow_pos hp.pos l
  have ht_cop : t.Coprime p := (hp.coprime_iff_not_dvd.mpr hpt).symm
  have hδ_int : Rat.IsModIntegral p δ :=
    (Rat.isModIntegral_natCast p (t - s)).div_natCast (by omega) ht_cop
  have hsum_eq_N : (∑ r ∈ Finset.Icc 1 (p ^ l / t), ((p ^ l : ℚ) - (t : ℚ) * (r : ℚ)) ^ M) =
      ∑ r ∈ Finset.Icc 1 N, ((p ^ l : ℚ) - (t : ℚ) * (r : ℚ)) ^ M := by
    by_cases ht1 : t = 1
    · subst ht1
      have hs1 : s = 1 := by dsimp only [s]; rw [leastPosRes_def, Nat.mod_one, ite_eq_left rfl]
      have hN_eq : N = p ^ l - 1 := by simp [N, hs1]
      rw [Nat.div_one, hN_eq, show Finset.Icc 1 (p ^ l) = insert (p ^ l) (Finset.Icc 1 (p ^ l - 1))
        from by ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
      rw [Finset.sum_insert (by simp; omega)]
      simp only [Nat.cast_pow, Nat.cast_one, one_mul, sub_self]
      rw [zero_pow (by omega), zero_add]
    · have hdiv := div_sub_leastPosRes_eq_div hp (by omega : 2 ≤ t) hpt (l := l)
      rw [show N = p ^ l / t from hdiv]
  have hbin := sum_Icc_prime_pow_sub_mul_pow_binom (p ^ l) t M N
  push_cast at hbin
  rw [hsum_eq_N, hbin, Finset.sum_range_succ' _ M, Nat.sub_zero, Nat.choose_zero_right,
    Nat.cast_one, pow_zero, mul_one, one_mul]
  have h0_mod : Rat.QModEq (p ^ (3 * l - 1))
      (((p : ℚ) ^ l) ^ M * ∑ r ∈ Finset.Icc 1 N, (r : ℚ) ^ 0) 0 := by
    simp only [pow_zero, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
      mul_one]
    have hpow_Eq : ((p : ℚ) ^ l) ^ M * (N : ℚ) = (p : ℚ) ^ (M * l) * (N : ℚ) := by
      rw [← pow_mul, mul_comm l M]
    rw [hpow_Eq]
    exact Rat.qModEq_mul_prime_pow_zero (Rat.isModIntegral_natCast p N)
      ((Nat.sub_le (3 * l) 1).trans (Nat.mul_le_mul_right l hM))
  have hrange_eq_Icc : (∑ j ∈ Finset.range M,
      (M.choose (j + 1) : ℚ) * ((p : ℚ) ^ l) ^ (M - (j + 1)) * (-(t : ℚ)) ^ (j + 1) *
        ∑ r ∈ Finset.Icc 1 N, (r : ℚ) ^ (j + 1)) =
      ∑ k ∈ Finset.Icc 1 M, bernoulliTermsAux p l t M k δ := by
    refine (Finset.sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_)
    · intro j hj
      rw [Finset.mem_range] at hj
      exact Finset.mem_Icc.mpr ⟨by omega, hj⟩
    · intro a _ b _ h
      exact Nat.succ.inj h
    · intro k hk
      rw [Finset.mem_Icc] at hk
      exact ⟨k - 1, Finset.mem_range.mpr (by omega), Nat.sub_add_cancel hk.1⟩
    · intro j _
      have hsh := sum_Icc_pow_eq_bernoulli_shift_sub hpl1 ht (by omega : 1 ≤ j + 1)
      dsimp only [bernoulliTermsAux, N, δ]
      rw [hsh]
      push_cast
      rfl
  rw [hrange_eq_Icc]
  have hIcc_split : ∑ k ∈ Finset.Icc 1 M, bernoulliTermsAux p l t M k δ =
      (∑ k ∈ Finset.Ico 1 (M - 2), bernoulliTermsAux p l t M k δ) +
        bernoulliTermsAux p l t M (M - 2) δ + bernoulliTermsAux p l t M (M - 1) δ +
        bernoulliTermsAux p l t M M δ := by
    rw [← Finset.Ico_add_one_right_eq_Icc,
      ← Finset.sum_Ico_consecutive (fun k ↦ bernoulliTermsAux p l t M k δ)
        (show 1 ≤ M - 2 by omega) (show M - 2 ≤ M + 1 by omega),
      show M + 1 = (M - 2) + 1 + 1 + 1 by omega]
    rw [Finset.sum_Ico_succ_top (by omega), Finset.sum_Ico_succ_top (by omega),
      Finset.sum_Ico_succ_top (by omega), Finset.Ico_self, Finset.sum_empty, zero_add]
    simp only [show M - 2 + 1 = M - 1 by omega, show M - 2 + 1 + 1 = M by omega]
    ring
  rw [hIcc_split]
  have htail_Ico : Rat.QModEq (p ^ (3 * l - 1))
      (∑ k ∈ Finset.Ico 1 (M - 2), bernoulliTermsAux p l t M k δ) 0 := by
    rw [← Finset.sum_const_zero]
    refine Rat.QModEq.sum _ fun k hk ↦ ?_
    rw [Finset.mem_Ico] at hk
    have hsplitF : bernoulliTermsAux p l t M k δ =
        ((M.choose k : ℚ) * ((p : ℚ) ^ l) ^ (M - k) * (-(t : ℚ)) ^ k *
          (1 / ((k + 1 : ℕ) : ℚ)) * ∑ i ∈ Finset.Icc 1 (k + 1),
            (((k + 1).choose i : ℕ) : ℚ) * (Polynomial.bernoulli (k + 1 - i)).eval δ *
              (((p : ℚ) ^ l) / (t : ℚ)) ^ i) +
        ((M.choose k : ℚ) * ((p : ℚ) ^ l) ^ (M - k) * (-(t : ℚ)) ^ k *
          (1 / ((k + 1 : ℕ) : ℚ)) *
            ((Polynomial.bernoulli (k + 1)).eval δ - bernoulli (k + 1))) := by
      dsimp only [bernoulliTermsAux]; ring
    rw [hsplitF]
    have h1 := qModEq_i_sum_zero (M := M) (k := k) hp hp5 hl ht hpt (by omega) (le_refl 1)
      (by omega) hδ_int
    have h2 := qModEq_i_zero_term_zero hp hp5 hl (by omega : 3 ≤ M - k) hδ_int (t := t)
    exact (h1.add h2).congr rfl (add_zero _)
  have hFM2 := qModEq_term_M_sub_two hp hp5 hl ht hpt hM hδ_int
  have hFM1 := qModEq_term_M_sub_one hp hp5 hl ht hpt hM hδ_int
  have hFM := qModEq_term_M hp hp5 hl ht hpt hM hδ_int
  exact (((h0_mod.add ((htail_Ico.add hFM2).add hFM1)).add hFM)).congr (by ring) (by ring)

private lemma eval_bernoulli_delta_eq {a t M : ℕ} (ht : 1 ≤ t) :
    (Polynomial.bernoulli (M + 1)).eval (((t - leastPosRes a t : ℕ) : ℚ) / (t : ℚ)) =
      (-1 : ℚ) ^ (M + 1) *
        (Polynomial.bernoulli (M + 1)).eval ((leastPosRes a t : ℚ) / (t : ℚ)) := by
  set s := leastPosRes a t
  have hs_le : s ≤ t := leastPosRes_le a ht
  have htQ : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1_sub : 1 - (s : ℚ) / (t : ℚ) = ((t - s : ℕ) : ℚ) / (t : ℚ) := by
    have hsub : (t - s) + s = t := Nat.sub_add_cancel hs_le
    have hsubQ : ((t - s : ℕ) : ℚ) + (s : ℚ) = (t : ℚ) := by exact_mod_cast hsub
    field_simp [htQ]
    linarith
  rw [← h1_sub, Polynomial.bernoulli_eval_one_sub]

/-- Even-exponent prime-power Bernoulli polynomial congruence (`eq:23`): for prime $p \ge 5$,
even $M \ge 3$, $l \ge 1$, $t \ge 1$ with $p \nmid t$, and $s = \mathrm{leastPosRes}(p^l, t)$,
$$\sum_{r=1}^{\lfloor p^l / t \rfloor} (p^l - t r)^M \equiv
t^{M-1} p^l B_M - \frac{t^M}{M + 1} B_{M+1}\!\left(\frac{s}{t}\right) \pmod{p^{3l - 1}}.$$ -/
theorem sum_Icc_prime_pow_sub_mul_pow_even_modEq_cube_sub_one {p l t M : ℕ} (hp : p.Prime)
    (hp5 : 5 ≤ p) (hl : 1 ≤ l) (ht : 1 ≤ t) (hpt : ¬ p ∣ t) (hM : 3 ≤ M) (hMeven : Even M) :
    let s := leastPosRes (p ^ l) t
    Rat.QModEq (p ^ (3 * l - 1))
      (∑ r ∈ Finset.Icc 1 (p ^ l / t), ((p ^ l : ℚ) - (t : ℚ) * (r : ℚ)) ^ M)
      ((t : ℚ) ^ (M - 1) * (p ^ l : ℚ) * bernoulli M -
        (t : ℚ) ^ M / ((M + 1 : ℕ) : ℚ) *
          (Polynomial.bernoulli (M + 1)).eval ((s : ℚ) / (t : ℚ))) := by
  dsimp only
  have hterms := sum_Icc_prime_pow_sub_mul_pow_modEq_terms hp hp5 hl ht hpt hM
  refine hterms.trans (Rat.QModEq.congr (Rat.QModEq.refl _ _) rfl ?_)
  set s := leastPosRes (p ^ l) t
  have hdelta := eval_bernoulli_delta_eq (a := p ^ l) (M := M) ht
  have hM1_odd : Odd (M + 1) := hMeven.add_one
  have hMsub1_odd : Odd (M - 1) := by
    rcases hMeven with ⟨k, rfl⟩
    exact ⟨k - 1, by omega⟩
  have hB_M1 : bernoulli (M + 1) = 0 := bernoulli_eq_zero_of_odd hM1_odd (by omega)
  have hB_Msub1 : bernoulli (M - 1) = 0 := bernoulli_eq_zero_of_odd hMsub1_odd (by omega)
  have htQ : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hneg_M : (-(t : ℚ)) ^ M = (t : ℚ) ^ M := by
    rw [neg_eq_neg_one_mul, mul_pow, hMeven.neg_one_pow, one_mul]
  have hneg_M1 : (-(t : ℚ)) ^ (M - 1) = -(t : ℚ) ^ (M - 1) := by
    rw [neg_eq_neg_one_mul, mul_pow, hMsub1_odd.neg_one_pow, neg_one_mul]
  have hneg_M2 : (-(t : ℚ)) ^ (M - 2) = (t : ℚ) ^ (M - 2) := by
    have hM2_even : Even (M - 2) := by
      rcases hMeven with ⟨k, rfl⟩
      exact ⟨k - 1, by omega⟩
    rw [neg_eq_neg_one_mul, mul_pow, hM2_even.neg_one_pow, one_mul]
  have hpow1 : (t : ℚ) ^ M * ((p ^ l : ℚ) / (t : ℚ)) = (t : ℚ) ^ (M - 1) * (p ^ l : ℚ) := by
    have hM1 : M = (M - 1) + 1 := by omega
    conv_lhs => rw [hM1, pow_succ]
    field_simp [htQ]
  have hpow2 : (t : ℚ) ^ M * ((p ^ l : ℚ) ^ 2 / (t : ℚ) ^ 2) =
      (t : ℚ) ^ (M - 2) * (p ^ l : ℚ) ^ 2 := by
    have hM2 : M = (M - 2) + 2 := by omega
    conv_lhs => rw [hM2, pow_add]
    field_simp [htQ]
  have hpow3 : (t : ℚ) ^ (M - 1) * ((p ^ l : ℚ) ^ 2 / (t : ℚ)) =
      (t : ℚ) ^ (M - 2) * (p ^ l : ℚ) ^ 2 := by
    have hM12 : M - 1 = (M - 2) + 1 := by omega
    conv_lhs => rw [hM12, pow_succ]
    field_simp [htQ]
  rw [hdelta, hM1_odd.neg_one_pow, hB_M1, hB_Msub1, hneg_M, hneg_M1, hneg_M2]
  have hT_simp :
      (t : ℚ) ^ M *
          (((-1 : ℚ) * (Polynomial.bernoulli (M + 1)).eval ((s : ℚ) / (t : ℚ)) - 0) /
            ((M + 1 : ℕ) : ℚ) +
            (Polynomial.bernoulli M).eval (((t - s : ℕ) : ℚ) / (t : ℚ)) *
              ((p ^ l : ℚ) / (t : ℚ)) +
            (M : ℚ) / 2 * (Polynomial.bernoulli (M - 1)).eval (((t - s : ℕ) : ℚ) / (t : ℚ)) *
              ((p ^ l : ℚ) ^ 2 / (t : ℚ) ^ 2)) +
        -(t : ℚ) ^ (M - 1) *
          (-bernoulli M * (p ^ l : ℚ) +
            (Polynomial.bernoulli M).eval (((t - s : ℕ) : ℚ) / (t : ℚ)) * (p ^ l : ℚ) +
            (M : ℚ) * (Polynomial.bernoulli (M - 1)).eval (((t - s : ℕ) : ℚ) / (t : ℚ)) *
              ((p ^ l : ℚ) ^ 2 / (t : ℚ))) +
        (t : ℚ) ^ (M - 2) * ((M : ℚ) / 2) * (p ^ l : ℚ) ^ 2 *
          ((Polynomial.bernoulli (M - 1)).eval (((t - s : ℕ) : ℚ) / (t : ℚ)) - 0) =
      (t : ℚ) ^ (M - 1) * (p ^ l : ℚ) * bernoulli M -
        (t : ℚ) ^ M / ((M + 1 : ℕ) : ℚ) *
          (Polynomial.bernoulli (M + 1)).eval ((s : ℚ) / (t : ℚ)) := by
    calc _ = -(t : ℚ) ^ M / ((M + 1 : ℕ) : ℚ) *
              (Polynomial.bernoulli (M + 1)).eval ((s : ℚ) / (t : ℚ)) +
            (Polynomial.bernoulli M).eval (((t - s : ℕ) : ℚ) / (t : ℚ)) *
              ((t : ℚ) ^ M * ((p ^ l : ℚ) / (t : ℚ))) +
            (M : ℚ) / 2 * (Polynomial.bernoulli (M - 1)).eval (((t - s : ℕ) : ℚ) / (t : ℚ)) *
              ((t : ℚ) ^ M * ((p ^ l : ℚ) ^ 2 / (t : ℚ) ^ 2)) +
            (t : ℚ) ^ (M - 1) * (p ^ l : ℚ) * bernoulli M -
            (Polynomial.bernoulli M).eval (((t - s : ℕ) : ℚ) / (t : ℚ)) *
              ((t : ℚ) ^ (M - 1) * (p ^ l : ℚ)) -
            (M : ℚ) * (Polynomial.bernoulli (M - 1)).eval (((t - s : ℕ) : ℚ) / (t : ℚ)) *
              ((t : ℚ) ^ (M - 1) * ((p ^ l : ℚ) ^ 2 / (t : ℚ))) +
            (M : ℚ) / 2 * (Polynomial.bernoulli (M - 1)).eval (((t - s : ℕ) : ℚ) / (t : ℚ)) *
              ((t : ℚ) ^ (M - 2) * (p ^ l : ℚ) ^ 2) := by ring
      _ = _ := by rw [hpow1, hpow2, hpow3]; ring
  exact hT_simp

/-- Odd-exponent prime-power Bernoulli polynomial congruence (`eq:24`): for prime $p \ge 5$,
odd $M \ge 3$, $l \ge 1$, $t \ge 1$ with $p \nmid t$, and $s = \mathrm{leastPosRes}(p^l, t)$,
$$\sum_{r=1}^{\lfloor p^l / t \rfloor} (p^l - t r)^M \equiv
\frac{M}{2} B_{M-1} t^{M-2} p^{2l} + \frac{t^M}{M + 1} \left(B_{M+1} - B_{M+1}\!\left(\frac{s}{t}
\right)\right) \pmod{p^{3l - 1}}.$$ -/
theorem sum_Icc_prime_pow_sub_mul_pow_odd_modEq_cube_sub_one {p l t M : ℕ} (hp : p.Prime)
    (hp5 : 5 ≤ p) (hl : 1 ≤ l) (ht : 1 ≤ t) (hpt : ¬ p ∣ t) (hM : 3 ≤ M) (hModd : Odd M) :
    let s := leastPosRes (p ^ l) t
    Rat.QModEq (p ^ (3 * l - 1))
      (∑ r ∈ Finset.Icc 1 (p ^ l / t), ((p ^ l : ℚ) - (t : ℚ) * (r : ℚ)) ^ M)
      ((M : ℚ) / 2 * bernoulli (M - 1) * (t : ℚ) ^ (M - 2) * (p ^ l : ℚ) ^ 2 +
        (t : ℚ) ^ M / ((M + 1 : ℕ) : ℚ) *
          (bernoulli (M + 1) - (Polynomial.bernoulli (M + 1)).eval ((s : ℚ) / (t : ℚ)))) := by
  dsimp only
  have hterms := sum_Icc_prime_pow_sub_mul_pow_modEq_terms hp hp5 hl ht hpt hM
  refine hterms.trans (Rat.QModEq.congr (Rat.QModEq.refl _ _) rfl ?_)
  set s := leastPosRes (p ^ l) t
  have hdelta := eval_bernoulli_delta_eq (a := p ^ l) (M := M) ht
  have hM1_even : Even (M + 1) := hModd.add_one
  have hMsub1_even : Even (M - 1) := by
    rcases hModd with ⟨k, rfl⟩
    exact ⟨k, by omega⟩
  have hB_M : bernoulli M = 0 := bernoulli_eq_zero_of_odd hModd (by omega)
  have htQ : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hneg_M : (-(t : ℚ)) ^ M = -(t : ℚ) ^ M := by
    rw [neg_eq_neg_one_mul, mul_pow, hModd.neg_one_pow, neg_one_mul]
  have hneg_M1 : (-(t : ℚ)) ^ (M - 1) = (t : ℚ) ^ (M - 1) := by
    rw [neg_eq_neg_one_mul, mul_pow, hMsub1_even.neg_one_pow, one_mul]
  have hneg_M2 : (-(t : ℚ)) ^ (M - 2) = -(t : ℚ) ^ (M - 2) := by
    have hM2_odd : Odd (M - 2) := by
      rcases hModd with ⟨k, rfl⟩
      exact ⟨k - 1, by omega⟩
    rw [neg_eq_neg_one_mul, mul_pow, hM2_odd.neg_one_pow, neg_one_mul]
  have hpow1 : (t : ℚ) ^ M * ((p ^ l : ℚ) / (t : ℚ)) = (t : ℚ) ^ (M - 1) * (p ^ l : ℚ) := by
    have hM1 : M = (M - 1) + 1 := by omega
    conv_lhs => rw [hM1, pow_succ]
    field_simp [htQ]
  have hpow2 : (t : ℚ) ^ M * ((p ^ l : ℚ) ^ 2 / (t : ℚ) ^ 2) =
      (t : ℚ) ^ (M - 2) * (p ^ l : ℚ) ^ 2 := by
    have hM2 : M = (M - 2) + 2 := by omega
    conv_lhs => rw [hM2, pow_add]
    field_simp [htQ]
  have hpow3 : (t : ℚ) ^ (M - 1) * ((p ^ l : ℚ) ^ 2 / (t : ℚ)) =
      (t : ℚ) ^ (M - 2) * (p ^ l : ℚ) ^ 2 := by
    have hM12 : M - 1 = (M - 2) + 1 := by omega
    conv_lhs => rw [hM12, pow_succ]
    field_simp [htQ]
  rw [hdelta, hM1_even.neg_one_pow, one_mul, hB_M, hneg_M, hneg_M1, hneg_M2]
  calc -(t : ℚ) ^ M *
          (((Polynomial.bernoulli (M + 1)).eval ((s : ℚ) / (t : ℚ)) - bernoulli (M + 1)) /
            ((M + 1 : ℕ) : ℚ) +
            (Polynomial.bernoulli M).eval (((t - s : ℕ) : ℚ) / (t : ℚ)) *
              ((p ^ l : ℚ) / (t : ℚ)) +
            (M : ℚ) / 2 * (Polynomial.bernoulli (M - 1)).eval (((t - s : ℕ) : ℚ) / (t : ℚ)) *
              ((p ^ l : ℚ) ^ 2 / (t : ℚ) ^ 2)) +
        (t : ℚ) ^ (M - 1) *
          (-0 * (p ^ l : ℚ) +
            (Polynomial.bernoulli M).eval (((t - s : ℕ) : ℚ) / (t : ℚ)) * (p ^ l : ℚ) +
            (M : ℚ) * (Polynomial.bernoulli (M - 1)).eval (((t - s : ℕ) : ℚ) / (t : ℚ)) *
              ((p ^ l : ℚ) ^ 2 / (t : ℚ))) +
        -(t : ℚ) ^ (M - 2) * ((M : ℚ) / 2) * (p ^ l : ℚ) ^ 2 *
          ((Polynomial.bernoulli (M - 1)).eval (((t - s : ℕ) : ℚ) / (t : ℚ)) - bernoulli (M - 1))
      = (M : ℚ) / 2 * bernoulli (M - 1) * (t : ℚ) ^ (M - 2) * (p ^ l : ℚ) ^ 2 +
          (t : ℚ) ^ M / ((M + 1 : ℕ) : ℚ) *
            (bernoulli (M + 1) - (Polynomial.bernoulli (M + 1)).eval ((s : ℚ) / (t : ℚ))) -
          (Polynomial.bernoulli M).eval (((t - s : ℕ) : ℚ) / (t : ℚ)) *
            ((t : ℚ) ^ M * ((p ^ l : ℚ) / (t : ℚ))) +
          (Polynomial.bernoulli M).eval (((t - s : ℕ) : ℚ) / (t : ℚ)) *
            ((t : ℚ) ^ (M - 1) * (p ^ l : ℚ)) -
          (M : ℚ) / 2 * (Polynomial.bernoulli (M - 1)).eval (((t - s : ℕ) : ℚ) / (t : ℚ)) *
            ((t : ℚ) ^ M * ((p ^ l : ℚ) ^ 2 / (t : ℚ) ^ 2)) +
          (M : ℚ) * (Polynomial.bernoulli (M - 1)).eval (((t - s : ℕ) : ℚ) / (t : ℚ)) *
            ((t : ℚ) ^ (M - 1) * ((p ^ l : ℚ) ^ 2 / (t : ℚ))) -
          (M : ℚ) / 2 * (Polynomial.bernoulli (M - 1)).eval (((t - s : ℕ) : ℚ) / (t : ℚ)) *
            ((t : ℚ) ^ (M - 2) * (p ^ l : ℚ) ^ 2) := by ring
    _ = (M : ℚ) / 2 * bernoulli (M - 1) * (t : ℚ) ^ (M - 2) * (p ^ l : ℚ) ^ 2 +
          (t : ℚ) ^ M / ((M + 1 : ℕ) : ℚ) *
            (bernoulli (M + 1) - (Polynomial.bernoulli (M + 1)).eval ((s : ℚ) / (t : ℚ))) := by
        rw [hpow1, hpow2, hpow3]; ring

/-- Cai–Fu–Zhou's prime-power congruence for even exponents $2k$ ($k \ge 2$):
$$\sum_{r=1}^{\lfloor p^l / t \rfloor} (p^l - t r)^{2k} \equiv
\frac{t^{2k}}{2k + 1}\left(\frac{2k + 1}{t} p^l B_{2k} - B_{2k + 1}\!\left(\frac{s}{t}\right)
\right) \pmod{p^{3l - 1}}.$$ -/
theorem sum_Icc_prime_pow_sub_mul_pow_even_cai_modEq {p l t k : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hl : 1 ≤ l) (ht : 1 ≤ t) (hpt : ¬ p ∣ t) (hk : 2 ≤ k) :
    let s := leastPosRes (p ^ l) t
    Rat.QModEq (p ^ (3 * l - 1))
      (∑ r ∈ Finset.Icc 1 (p ^ l / t), ((p ^ l : ℚ) - (t : ℚ) * (r : ℚ)) ^ (2 * k))
      ((t : ℚ) ^ (2 * k) / ((2 * k + 1 : ℕ) : ℚ) *
        (((2 * k + 1 : ℕ) : ℚ) / (t : ℚ) * (p ^ l : ℚ) * bernoulli (2 * k) -
          (Polynomial.bernoulli (2 * k + 1)).eval ((s : ℚ) / (t : ℚ)))) := by
  dsimp only
  have h := sum_Icc_prime_pow_sub_mul_pow_even_modEq_cube_sub_one hp hp5 hl ht hpt
    (by omega : 3 ≤ 2 * k) ⟨k, by omega⟩
  refine h.trans (Rat.QModEq.congr (Rat.QModEq.refl _ _) rfl ?_)
  have htQ : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hkQ : ((2 * k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow : (t : ℚ) ^ (2 * k) = (t : ℚ) ^ (2 * k - 1) * (t : ℚ) := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  rw [hpow]
  field_simp [htQ, hkQ]

/-! ### 4. Repaired Theorem 2.1 (`eq:25`, `eq:26`) and Prime-Power Reduction (`eq:27`, `eq:29`) -/

/-- Unconditional modulo-$p^{l - 1}$ reduction for even exponents $M \ge 3$. -/
theorem sum_Icc_prime_pow_sub_mul_pow_even_modEq_pow_sub_one {p l t M : ℕ} (hp : p.Prime)
    (hp5 : 5 ≤ p) (hl : 1 ≤ l) (ht : 1 ≤ t) (hpt : ¬ p ∣ t) (hM : 3 ≤ M) (hMeven : Even M) :
    let s := leastPosRes (p ^ l) t
    Rat.QModEq (p ^ (l - 1))
      (∑ r ∈ Finset.Icc 1 (p ^ l / t), ((p ^ l : ℚ) - (t : ℚ) * (r : ℚ)) ^ M)
      (-((t : ℚ) ^ M / ((M + 1 : ℕ) : ℚ) *
        (Polynomial.bernoulli (M + 1)).eval ((s : ℚ) / (t : ℚ)))) := by
  dsimp only
  have hdvd : p ^ (l - 1) ∣ p ^ (3 * l - 1) := Nat.pow_dvd_pow p (by omega)
  have h1 := (sum_Icc_prime_pow_sub_mul_pow_even_modEq_cube_sub_one hp hp5 hl ht hpt
    hM hMeven).of_dvd hdvd
  have hdrop : Rat.QModEq (p ^ (l - 1)) ((t : ℚ) ^ (M - 1) * (p ^ l : ℚ) * bernoulli M) 0 := by
    have hEq : (t : ℚ) ^ (M - 1) * (p ^ l : ℚ) * bernoulli M =
        (p : ℚ) ^ (l - 1) * ((t : ℚ) ^ (M - 1) * ((p : ℚ) * bernoulli M)) := by
      have hl_eq : l = (l - 1) + 1 := by omega
      conv_lhs => rw [hl_eq, pow_add, pow_one]
      ring
    rw [hEq]
    have hInt : Rat.IsModIntegral p ((t : ℚ) ^ (M - 1) * ((p : ℚ) * bernoulli M)) :=
      ((Rat.isModIntegral_natCast p t).pow (M - 1)).mul (isModIntegral_prime_mul_bernoulli hp M)
    exact Rat.qModEq_mul_prime_pow_zero hInt le_rfl
  exact h1.trans (((hdrop.sub (Rat.QModEq.refl _ _))).congr rfl (by ring))

/-- Repaired even-exponent prime-power congruence (`eq:25`), requiring $(p - 1) \nmid M$:
$$\sum_{r=1}^{\lfloor p^l / t \rfloor} (p^l - t r)^M \equiv
-\frac{t^M}{M + 1} B_{M+1}\!\left(\frac{s}{t}\right) \pmod{p^l}.$$ -/
theorem sum_Icc_prime_pow_sub_mul_pow_even_modEq_pow {p l t M : ℕ} (hp : p.Prime)
    (hp5 : 5 ≤ p) (hl : 1 ≤ l) (ht : 1 ≤ t) (hpt : ¬ p ∣ t) (hM : 3 ≤ M) (hMeven : Even M)
    (hdiv : ¬ p - 1 ∣ M) :
    let s := leastPosRes (p ^ l) t
    Rat.QModEq (p ^ l)
      (∑ r ∈ Finset.Icc 1 (p ^ l / t), ((p ^ l : ℚ) - (t : ℚ) * (r : ℚ)) ^ M)
      (-((t : ℚ) ^ M / ((M + 1 : ℕ) : ℚ) *
        (Polynomial.bernoulli (M + 1)).eval ((s : ℚ) / (t : ℚ)))) := by
  dsimp only
  have hdvd : p ^ l ∣ p ^ (3 * l - 1) := Nat.pow_dvd_pow p (by omega)
  have h1 := (sum_Icc_prime_pow_sub_mul_pow_even_modEq_cube_sub_one hp hp5 hl ht hpt
    hM hMeven).of_dvd hdvd
  rcases hMeven with ⟨k, rfl⟩
  have hk1 : 1 ≤ k := by omega
  have hnk : k + k = 2 * k := by omega
  rw [hnk] at hdiv h1 ⊢
  have hnotdvd : ¬ p ∣ (bernoulli (2 * k)).den :=
    mt (Bernoulli.prime_dvd_den_bernoulli_two_mul_iff hp hk1).mp hdiv
  have hB_int : Rat.IsModIntegral p (bernoulli (2 * k)) :=
    (hp.coprime_iff_not_dvd.mpr hnotdvd).symm
  have hdrop : Rat.QModEq (p ^ l) ((t : ℚ) ^ (2 * k - 1) * (p ^ l : ℚ) * bernoulli (2 * k)) 0 := by
    have hEq : (t : ℚ) ^ (2 * k - 1) * (p ^ l : ℚ) * bernoulli (2 * k) =
        (p : ℚ) ^ l * ((t : ℚ) ^ (2 * k - 1) * bernoulli (2 * k)) := by ring
    rw [hEq]
    exact Rat.qModEq_mul_prime_pow_zero
      (((Rat.isModIntegral_natCast p t).pow (2 * k - 1)).mul hB_int) le_rfl
  exact h1.trans (((hdrop.sub (Rat.QModEq.refl _ _))).congr rfl (by ring))

/-- Unconditional modulo-$p^{2l - 1}$ reduction for odd exponents $M \ge 3$. -/
theorem sum_Icc_prime_pow_sub_mul_pow_odd_modEq_pow_two_mul_sub_one {p l t M : ℕ} (hp : p.Prime)
    (hp5 : 5 ≤ p) (hl : 1 ≤ l) (ht : 1 ≤ t) (hpt : ¬ p ∣ t) (hM : 3 ≤ M) (hModd : Odd M) :
    let s := leastPosRes (p ^ l) t
    Rat.QModEq (p ^ (2 * l - 1))
      (∑ r ∈ Finset.Icc 1 (p ^ l / t), ((p ^ l : ℚ) - (t : ℚ) * (r : ℚ)) ^ M)
      ((t : ℚ) ^ M / ((M + 1 : ℕ) : ℚ) *
        (bernoulli (M + 1) - (Polynomial.bernoulli (M + 1)).eval ((s : ℚ) / (t : ℚ)))) := by
  dsimp only
  have hdvd : p ^ (2 * l - 1) ∣ p ^ (3 * l - 1) := Nat.pow_dvd_pow p (by omega)
  have h1 := (sum_Icc_prime_pow_sub_mul_pow_odd_modEq_cube_sub_one hp hp5 hl ht hpt
    hM hModd).of_dvd hdvd
  have h2p : (2 : ℕ).Coprime p :=
    (hp.coprime_iff_not_dvd.mpr fun hd ↦ by have := Nat.le_of_dvd (by decide) hd; omega).symm
  have hdrop : Rat.QModEq (p ^ (2 * l - 1))
      ((M : ℚ) / 2 * bernoulli (M - 1) * (t : ℚ) ^ (M - 2) * (p ^ l : ℚ) ^ 2) 0 := by
    have hEq : (M : ℚ) / 2 * bernoulli (M - 1) * (t : ℚ) ^ (M - 2) * (p ^ l : ℚ) ^ 2 =
        (p : ℚ) ^ (2 * l - 1) *
          ((M : ℚ) / 2 * ((p : ℚ) * bernoulli (M - 1)) * (t : ℚ) ^ (M - 2)) := by
      have h2l : 2 * l = (2 * l - 1) + 1 := by omega
      conv_lhs => rw [← pow_mul, mul_comm l 2, h2l, pow_add, pow_one]
      ring
    rw [hEq]
    have hInt : Rat.IsModIntegral p
        ((M : ℚ) / 2 * ((p : ℚ) * bernoulli (M - 1)) * (t : ℚ) ^ (M - 2)) :=
      (((Rat.isModIntegral_natCast p M).div_natCast (by decide) h2p).mul
        (isModIntegral_prime_mul_bernoulli hp (M - 1))).mul
        ((Rat.isModIntegral_natCast p t).pow (M - 2))
    exact Rat.qModEq_mul_prime_pow_zero hInt le_rfl
  exact h1.trans (((hdrop.add (Rat.QModEq.refl _ _))).congr rfl (by ring))

/-- Unconditional modulo-$p^l$ reduction for odd exponents $M \ge 3$ (a weakening of the
modulo-$p^{2l - 1}$ congruence since $l \le 2l - 1$). -/
theorem sum_Icc_prime_pow_sub_mul_pow_odd_modEq_pow {p l t M : ℕ} (hp : p.Prime)
    (hp5 : 5 ≤ p) (hl : 1 ≤ l) (ht : 1 ≤ t) (hpt : ¬ p ∣ t) (hM : 3 ≤ M) (hModd : Odd M) :
    let s := leastPosRes (p ^ l) t
    Rat.QModEq (p ^ l)
      (∑ r ∈ Finset.Icc 1 (p ^ l / t), ((p ^ l : ℚ) - (t : ℚ) * (r : ℚ)) ^ M)
      ((t : ℚ) ^ M / ((M + 1 : ℕ) : ℚ) *
        (bernoulli (M + 1) - (Polynomial.bernoulli (M + 1)).eval ((s : ℚ) / (t : ℚ)))) :=
  (sum_Icc_prime_pow_sub_mul_pow_odd_modEq_pow_two_mul_sub_one hp hp5 hl ht hpt hM hModd).of_dvd
    (Nat.pow_dvd_pow p (by omega))

/-- Repaired odd-exponent prime-power congruence (`eq:26`), requiring $(p - 1) \nmid (M - 1)$ or
$p \mid M$:
$$\sum_{r=1}^{\lfloor p^l / t \rfloor} (p^l - t r)^M \equiv
\frac{t^M}{M + 1}\left(B_{M+1} - B_{M+1}\!\left(\frac{s}{t}\right)\right) \pmod{p^{2l}}.$$ -/
theorem sum_Icc_prime_pow_sub_mul_pow_odd_modEq_pow_two_mul {p l t M : ℕ} (hp : p.Prime)
    (hp5 : 5 ≤ p) (hl : 1 ≤ l) (ht : 1 ≤ t) (hpt : ¬ p ∣ t) (hM : 3 ≤ M) (hModd : Odd M)
    (hguard : ¬ p - 1 ∣ M - 1 ∨ p ∣ M) :
    let s := leastPosRes (p ^ l) t
    Rat.QModEq (p ^ (2 * l))
      (∑ r ∈ Finset.Icc 1 (p ^ l / t), ((p ^ l : ℚ) - (t : ℚ) * (r : ℚ)) ^ M)
      ((t : ℚ) ^ M / ((M + 1 : ℕ) : ℚ) *
        (bernoulli (M + 1) - (Polynomial.bernoulli (M + 1)).eval ((s : ℚ) / (t : ℚ)))) := by
  dsimp only
  have hdvd : p ^ (2 * l) ∣ p ^ (3 * l - 1) := Nat.pow_dvd_pow p (by omega)
  have h1 := (sum_Icc_prime_pow_sub_mul_pow_odd_modEq_cube_sub_one hp hp5 hl ht hpt
    hM hModd).of_dvd hdvd
  have h2p : (2 : ℕ).Coprime p :=
    (hp.coprime_iff_not_dvd.mpr fun hd ↦ by have := Nat.le_of_dvd (by decide) hd; omega).symm
  have hdrop : Rat.QModEq (p ^ (2 * l))
      ((M : ℚ) / 2 * bernoulli (M - 1) * (t : ℚ) ^ (M - 2) * (p ^ l : ℚ) ^ 2) 0 := by
    rcases hguard with hnot | hpdvd
    · rcases hModd with ⟨k, rfl⟩
      have hk1 : 1 ≤ k := by omega
      have hMsub : 2 * k + 1 - 1 = 2 * k := by omega
      rw [hMsub] at hnot ⊢
      have hnot_den : ¬ p ∣ (bernoulli (2 * k)).den :=
        mt (Bernoulli.prime_dvd_den_bernoulli_two_mul_iff hp hk1).mp hnot
      have hB_int : Rat.IsModIntegral p (bernoulli (2 * k)) :=
        (hp.coprime_iff_not_dvd.mpr hnot_den).symm
      have hEq : ((2 * k + 1 : ℕ) : ℚ) / 2 * bernoulli (2 * k) * (t : ℚ) ^ (2 * k + 1 - 2) *
          (p ^ l : ℚ) ^ 2 =
          (p : ℚ) ^ (2 * l) * (((2 * k + 1 : ℕ) : ℚ) / 2 * bernoulli (2 * k) *
            (t : ℚ) ^ (2 * k + 1 - 2)) := by
        rw [← pow_mul, mul_comm l 2]; ring
      rw [hEq]
      have hInt : Rat.IsModIntegral p
          (((2 * k + 1 : ℕ) : ℚ) / 2 * bernoulli (2 * k) * (t : ℚ) ^ (2 * k + 1 - 2)) :=
        (((Rat.isModIntegral_natCast p (2 * k + 1)).div_natCast (by decide) h2p).mul hB_int).mul
          ((Rat.isModIntegral_natCast p t).pow (2 * k + 1 - 2))
      exact Rat.qModEq_mul_prime_pow_zero hInt le_rfl
    · obtain ⟨q, rfl⟩ := hpdvd
      have hEq : ((p * q : ℕ) : ℚ) / 2 * bernoulli (p * q - 1) * (t : ℚ) ^ (p * q - 2) *
          (p ^ l : ℚ) ^ 2 =
          (p : ℚ) ^ (2 * l) * ((q : ℚ) / 2 * ((p : ℚ) * bernoulli (p * q - 1)) *
            (t : ℚ) ^ (p * q - 2)) := by
        rw [Nat.cast_mul, ← pow_mul, mul_comm l 2]; ring
      rw [hEq]
      have hInt : Rat.IsModIntegral p
          ((q : ℚ) / 2 * ((p : ℚ) * bernoulli (p * q - 1)) * (t : ℚ) ^ (p * q - 2)) :=
        (((Rat.isModIntegral_natCast p q).div_natCast (by decide) h2p).mul
          (isModIntegral_prime_mul_bernoulli hp (p * q - 1))).mul
          ((Rat.isModIntegral_natCast p t).pow (p * q - 2))
      exact Rat.qModEq_mul_prime_pow_zero hInt le_rfl
  exact h1.trans (((hdrop.add (Rat.QModEq.refl _ _))).congr rfl (by ring))

/-- Reciprocal sum congruence in terms of $M$ and $s = \mathrm{leastPosRes}(p^l, t)$ (`eq:27`):
for prime $p \ge 5$, $l \ge 1$, $t \ge 1$ with $p \nmid t$, and odd $M \ge \max(3, l)$ satisfying
$M + m = h \varphi(p^l)$,
$$S_m(p^l) \equiv (-1)^m t^{M + m} \frac{B_{M+1} - B_{M+1}(s / t)}{M + 1} \pmod{p^l}.$$ -/
theorem recipPowerSum_prime_pow_modEq_bernoulli_diff {p l t m M h : ℕ} (hp : p.Prime)
    (hp5 : 5 ≤ p) (hl : 1 ≤ l) (ht : 1 ≤ t) (hpt : ¬ p ∣ t) (hMl : l ≤ M) (hM3 : 3 ≤ M)
    (hModd : Odd M) (hM : M + m = h * (p ^ l).totient) :
    let s := leastPosRes (p ^ l) t
    Rat.QModEq (p ^ l) (recipPowerSum t m (p ^ l))
      ((-1 : ℚ) ^ m * (t : ℚ) ^ (M + m) *
        ((bernoulli (M + 1) - (Polynomial.bernoulli (M + 1)).eval ((s : ℚ) / (t : ℚ))) /
          ((M + 1 : ℕ) : ℚ))) := by
  dsimp only
  have hred := recipPowerSum_prime_pow_modEq_sum_sub hp hl hpt hMl hM
  have hber := sum_Icc_prime_pow_sub_mul_pow_odd_modEq_pow hp hp5 hl ht hpt hM3 hModd
  have hcoef_int : Rat.IsModIntegral (p ^ l) ((-1 : ℚ) ^ m * (t : ℚ) ^ m) :=
    ((Rat.isModIntegral_intCast _ (-1)).pow m).mul ((Rat.isModIntegral_natCast _ t).pow m)
  refine hred.trans ((hber.mul_left hcoef_int).congr rfl ?_)
  rw [pow_add]
  ring

/-- Odd-order specialization of the prime-power Bernoulli reduction (`eq:29`): when $m$ is odd,
$M = \varphi(p^{l + h}) - m \ge \max(3, l)$ is odd (so $M + m = \varphi(p^{l + h})$), and
$s = \mathrm{leastPosRes}(p^l, t)$,
$$S_m(p^l) \equiv \frac{B_{M+1}(s/t) - B_{M+1}}{M + 1} \pmod{p^l}.$$ -/
theorem recipPowerSum_prime_pow_odd_modEq_bernoulli_diff {p l t m h : ℕ} (hp : p.Prime)
    (hp5 : 5 ≤ p) (hl : 1 ≤ l) (ht : 1 ≤ t) (hpt : ¬ p ∣ t) (hm_odd : Odd m)
    (hMl : l ≤ (p ^ (l + h)).totient - m) (hM3 : 3 ≤ (p ^ (l + h)).totient - m)
    (hm_le : m ≤ (p ^ (l + h)).totient) :
    let M := (p ^ (l + h)).totient - m
    let s := leastPosRes (p ^ l) t
    Rat.QModEq (p ^ l) (recipPowerSum t m (p ^ l))
      (((Polynomial.bernoulli (M + 1)).eval ((s : ℚ) / (t : ℚ)) - bernoulli (M + 1)) /
        ((M + 1 : ℕ) : ℚ)) := by
  dsimp only
  set M := (p ^ (l + h)).totient - m
  have htot_eq : (p ^ (l + h)).totient = p ^ h * (p ^ l).totient := by
    rw [Nat.totient_prime_pow hp (by omega), Nat.totient_prime_pow hp hl,
      show l + h - 1 = h + (l - 1) by omega, pow_add, mul_assoc]
  have htot_even : Even (p ^ (l + h)).totient := by
    rw [Nat.totient_prime_pow hp (by omega)]
    have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
    exact even_iff_two_dvd.mpr (dvd_mul_of_dvd_right (Nat.Odd.sub_odd hp_odd odd_one).two_dvd _)
  have hModd : Odd M := by
    rcases htot_even with ⟨a, ha⟩
    rcases hm_odd with ⟨b, hb⟩
    exact ⟨a - b - 1, by omega⟩
  have hMm : M + m = p ^ h * (p ^ l).totient := by
    rw [← htot_eq]
    exact Nat.sub_add_cancel hm_le
  have hbase := recipPowerSum_prime_pow_modEq_bernoulli_diff hp hp5 hl ht hpt hMl hM3 hModd hMm
  set B : ℚ :=
    (bernoulli (M + 1) - (Polynomial.bernoulli (M + 1)).eval
      ((leastPosRes (p ^ l) t : ℚ) / (t : ℚ))) / ((M + 1 : ℕ) : ℚ)
  have ht_cop : t.Coprime (p ^ l) := (hp.coprime_iff_not_dvd.mpr hpt).symm.pow_right l
  have ht_pow_cop : (t ^ (M + m)).Coprime (p ^ l) := ht_cop.pow_left (M + m)
  have ht_pow_ne : t ^ (M + m) ≠ 0 := pow_ne_zero (M + m) (by omega)
  have hS_int : Rat.IsModIntegral (p ^ l) (recipPowerSum t m (p ^ l)) :=
    isModIntegral_recipPowerSum t m dvd_rfl
  have hprod_int : Rat.IsModIntegral (p ^ l) ((-1 : ℚ) ^ m * (t : ℚ) ^ (M + m) * B) :=
    hbase.isModIntegral_right hS_int
  have hinv_int : Rat.IsModIntegral (p ^ l) (-((t ^ (M + m) : ℕ) : ℚ)⁻¹) :=
    ((Rat.isModIntegral_one (p ^ l)).div_natCast ht_pow_ne ht_pow_cop).congr
      (by simp [one_div]) |>.neg
  have hB_eq : B = (-((t ^ (M + m) : ℕ) : ℚ)⁻¹) * ((-1 : ℚ) ^ m * (t : ℚ) ^ (M + m) * B) := by
    have htQ : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hm_odd.neg_one_pow, Nat.cast_pow]
    field_simp [pow_ne_zero (M + m) htQ]
  have hB_int : Rat.IsModIntegral (p ^ l) B := hB_eq ▸ hinv_int.mul hprod_int
  have ht_pow : Rat.QModEq (p ^ l) ((t : ℚ) ^ (M + m)) 1 := by
    have hnat : t ^ (M + m) ≡ 1 [MOD p ^ l] := by
      rw [hMm, mul_comm, pow_mul]
      simpa only [one_pow] using (Nat.ModEq.pow_totient ht_cop).pow (p ^ h)
    have hint : ((t ^ (M + m) : ℕ) : ℤ) ≡ (1 : ℤ) [ZMOD (p ^ l : ℕ)] := by exact_mod_cast hnat
    have hq : Rat.QModEq (p ^ l) (((t ^ (M + m) : ℕ) : ℤ) : ℚ) ((1 : ℤ) : ℚ) :=
      Rat.qModEq_intCast_iff.mpr hint
    exact hq.congr (by push_cast; rfl) (by norm_num)
  have hstep : Rat.QModEq (p ^ l) ((-1 : ℚ) ^ m * (t : ℚ) ^ (M + m) * B) (-B) := by
    rw [hm_odd.neg_one_pow]
    exact (ht_pow.neg.mul_right hB_int).congr (by ring) (by ring)
  exact hbase.trans (hstep.congr rfl (by dsimp only [B]; ring))

/-! ### 5. Intended-Domain Non-Vacuity Witness -/

/-- Joint intended-domain witness for Section 2.1 verifying that $p = 7, l = 1, t = 2, m = 3,
h = 1$ satisfy all hypotheses of the prime-power Bernoulli reduction (`M = 33 ≥ 3`) with nontrivial
reciprocal power sum evaluation. -/
theorem localBernoulli_intended_domain_witness :
    Nat.Prime 7 ∧ 5 ≤ 7 ∧ 1 ≤ 1 ∧ 1 ≤ 2 ∧ ¬ 7 ∣ 2 ∧ Odd 3 ∧
      1 ≤ (7 ^ (1 + 1)).totient - 3 ∧ 3 ≤ (7 ^ (1 + 1)).totient - 3 ∧
      3 ≤ (7 ^ (1 + 1)).totient ∧
      recipPowerSum 2 3 (7 ^ 1) = 251 / 216 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_, ?_, ?_, ?_⟩
  · rw [Nat.totient_prime_pow (by decide) (by decide)]; decide
  · rw [Nat.totient_prime_pow (by decide) (by decide)]; decide
  · rw [Nat.totient_prime_pow (by decide) (by decide)]; decide
  · rw [recipPowerSum_def, pow_one]
    have hs : (Finset.Icc 1 (7 / 2)).filter (fun r ↦ r.Coprime 7) = {1, 2, 3} := by decide
    rw [hs]
    norm_num

end Papers.arxiv_2607_11113
