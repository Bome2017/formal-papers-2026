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

public import PaperLib.NumberTheory.BernoulliPolynomial.DilcherConvolution
public import PaperLib.NumberTheory.BernoulliPolynomial.SunDuality
public import Papers.arxiv_2607_11113.LocalBernoulli

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sun's Bernoulli Congruence and Kummer's Congruence

This module proves the prime-factorization Chinese Remainder Theorem criterion for `Rat.QModEq`,
Z.-H. Sun's Bernoulli polynomial congruence, and Kummer's congruence for
Bernoulli polynomials from Section 2 of Zhenming Tang and Hao Zhong,
*Higher-Order Congruence for Reciprocal Power Sums and Generalized Lehmer-Type Products*
(`arXiv:2607.11113`, dated `2026-07-13`).

## Main declarations

- `Papers.arxiv_2607_11113.qModEq_of_forall_mem_primeFactors`,
  `Papers.arxiv_2607_11113.isModIntegral_of_forall_mem_primeFactors`: prime-factorization
  Chinese Remainder Theorem criteria for `Rat.QModEq` and `Rat.IsModIntegral`.
- `Papers.arxiv_2607_11113.sun_bernoulli_exact`,
  `Papers.arxiv_2607_11113.bernoulli_div_sub_modEq_sun`: exact polynomial identity and
  modular congruence for Z.-H. Sun's Bernoulli congruence (`\label{eq:43}`, Lemma 2.4).
- `Papers.arxiv_2607_11113.exists_primitiveRoot_zmod_prime`,
  `Papers.arxiv_2607_11113.bernoulli_div_kummer_modEq`: primitive roots modulo odd primes
  and Kummer's congruence for Bernoulli polynomials at $p$-integral rational points
  (`\label{eq:30}`, Lemma 2.2).
- `Papers.arxiv_2607_11113.kummerSun_intended_domain_witness`: concrete non-vacuity witness
  for Sun's and Kummer's congruences.

## Source correspondence

- Section 2.1 (`\label{eq:30}`, Lemma 2.2): `bernoulli_div_kummer_modEq`.
- Section 2.3 (`\label{eq:43}`, Lemma 2.4): `bernoulli_div_sub_modEq_sun`.

## Formalization Notes

None for the statements proved in this module; see `README.md#formalization-notes` for
downstream statement and proof-step discrepancies.
-/

@[expose] public section

namespace Papers.arxiv_2607_11113

open Finset

/-! ### 1. Prime-Factorization CRT Criterion for `Rat.QModEq` -/

/-- Prime-power Chinese Remainder Theorem for `Rat.QModEq`: if $q \ne 0$ and $x \equiv y
\pmod{p^{v_p(q)}}$ for every prime factor $p$ of $q$, then $x \equiv y \pmod q$. -/
theorem qModEq_of_forall_mem_primeFactors {q : ℕ} (hq : q ≠ 0) {x y : ℚ}
    (h : ∀ p ∈ q.primeFactors, Rat.QModEq (p ^ q.factorization p) x y) :
    Rat.QModEq q x y := by
  set d := x - y
  have hcop : d.den.Coprime q := by
    refine Nat.coprime_of_dvd' fun p hp hdvd_den hdvd_q ↦ ?_
    have hp_mem : p ∈ q.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hdvd_q, hq⟩
    have hcop_pow : d.den.Coprime (p ^ q.factorization p) := (h p hp_mem).1
    have hfac_pos : 1 ≤ q.factorization p := (hp.dvd_iff_one_le_factorization hq).mp hdvd_q
    have hp_dvd_pow : p ∣ p ^ q.factorization p := dvd_pow_self p (by omega)
    exact absurd (hcop_pow.gcd_eq_one ▸ Nat.dvd_gcd hdvd_den hp_dvd_pow) hp.not_dvd_one
  have hdvd : (q : ℤ) ∣ d.num := by
    rcases eq_or_ne d.num 0 with hnum0 | hnum0
    · simp [hnum0]
    have hnat0 : d.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hnum0
    have hnat_dvd : q ∣ d.num.natAbs := by
      rw [← Nat.factorization_le_iff_dvd hq hnat0]
      intro p
      by_cases hp_mem : p ∈ q.primeFactors
      · have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
        have hzdvd : (p ^ q.factorization p : ℤ) ∣ d.num := by
          simpa [Nat.cast_pow] using (h p hp_mem).2
        have hndvd : p ^ q.factorization p ∣ d.num.natAbs := Int.natCast_dvd.mp hzdvd
        have hle := (Nat.factorization_le_iff_dvd (pow_ne_zero _ hp.ne_zero) hnat0).mpr hndvd p
        simpa [hp.factorization_pow] using hle
      · have h0 : q.factorization p = 0 := Finsupp.notMem_support_iff.mp hp_mem
        rw [h0]
        exact Nat.zero_le _
    exact Int.natCast_dvd.mpr hnat_dvd
  exact ⟨hcop, hdvd⟩

/-- A rational number $x \in \mathbb{Q}$ is $q$-integral ($q \ne 0$) whenever it is $p$-integral
for every prime factor $p \mid q$. -/
theorem isModIntegral_of_forall_mem_primeFactors {q : ℕ} (hq : q ≠ 0) {x : ℚ}
    (h : ∀ p ∈ q.primeFactors, Rat.IsModIntegral p x) : Rat.IsModIntegral q x := by
  refine Nat.coprime_of_dvd' fun p hp hdvd_den hdvd_q ↦ ?_
  have hp_mem : p ∈ q.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hdvd_q, hq⟩
  exact absurd ((h p hp_mem).gcd_eq_one ▸ Nat.dvd_gcd hdvd_den dvd_rfl) hp.not_dvd_one

/-! ### 2. Z.-H. Sun's Bernoulli Polynomial Congruence (`eq:43`) -/

private noncomputable def sunExpPS (z : ℚ) : PowerSeries ℚ :=
  PowerSeries.rescale z (PowerSeries.exp ℚ)

private lemma sunExpPS_zero : sunExpPS 0 = 1 := by
  ext n
  cases n with
  | zero => simp [sunExpPS]
  | succ n => simp [sunExpPS]

private lemma sunExpPS_add (a b : ℚ) : sunExpPS a * sunExpPS b = sunExpPS (a + b) :=
  PowerSeries.exp_mul_exp_eq_exp_add a b

private lemma sunExpPS_nat_mul_eq_pow (a : ℚ) (n : ℕ) :
    sunExpPS ((n : ℚ) * a) = (sunExpPS a) ^ n := by
  induction n with
  | zero => simp [sunExpPS_zero]
  | succ n ih =>
    rw [pow_succ, ← ih, sunExpPS_add]
    congr 1
    push_cast
    ring

private lemma sunExpPS_mul_geom (a : ℚ) (n : ℕ) :
    (sunExpPS a - 1) * ∑ j ∈ Finset.range n, sunExpPS ((j : ℚ) * a) =
      sunExpPS ((n : ℚ) * a) - 1 := by
  have hpow : (∑ j ∈ Finset.range n, sunExpPS ((j : ℚ) * a)) =
      ∑ j ∈ Finset.range n, (sunExpPS a) ^ j :=
    Finset.sum_congr rfl fun j _ ↦ sunExpPS_nat_mul_eq_pow a j
  rw [hpow, mul_comm, geom_sum_mul, sunExpPS_nat_mul_eq_pow]

private lemma sunExpPS_sub_one_ne_zero {c : ℚ} (hc : c ≠ 0) : sunExpPS c - 1 ≠ 0 := by
  intro h0
  have h1 := congrArg (PowerSeries.coeff 1) h0
  simp [sunExpPS, PowerSeries.coeff_rescale, hc] at h1

/-- Auxiliary Bernoulli coefficient $\alpha_n(m) = \frac{m^{n+1} - 1}{n + 1} B_{n+1}$ in Z.-H. Sun's
polynomial identity. -/
def sunAlpha (m n : ℕ) : ℚ :=
  (((m : ℚ) ^ (n + 1) - 1) / ((n + 1 : ℕ) : ℚ)) * bernoulli (n + 1)

private lemma sunAlpha_zero (m : ℕ) : sunAlpha m 0 = (1 - (m : ℚ)) / 2 := by
  simp only [sunAlpha, zero_add, pow_one, Nat.cast_one, div_one, bernoulli_one]
  ring

/-- Auxiliary step-sum coefficient $\gamma_n(q, d)$ in Z.-H. Sun's polynomial identity, equal to
$\sum_{r=1}^{d} (-r q)^n$ for $d \ge 0$ and $-\sum_{r=0}^{-d-1} (r q)^n$ for $d < 0$. -/
def sunGamma (q : ℕ) (d : ℤ) (n : ℕ) : ℚ :=
  if 0 ≤ d then ∑ r ∈ Finset.Icc 1 d.toNat, ((-(r : ℤ) * (q : ℤ) : ℤ) : ℚ) ^ n
  else -∑ r ∈ Finset.range (-d).toNat, (((r : ℤ) * (q : ℤ) : ℤ) : ℚ) ^ n

private lemma sunGamma_zero (q : ℕ) (d : ℤ) : sunGamma q d 0 = (d : ℚ) := by
  rw [sunGamma]
  split_ifs with hd
  · simp only [pow_zero, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
      mul_one]
    exact_mod_cast Int.toNat_of_nonneg hd
  · simp only [pow_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have hnn : 0 ≤ -d := by omega
    have hto : ((-d).toNat : ℤ) = -d := Int.toNat_of_nonneg hnn
    have hq : (((-d).toNat : ℕ) : ℚ) = -(d : ℚ) := by exact_mod_cast hto
    rw [hq, neg_neg]

private lemma dvd_sunGamma_of_pos (q : ℕ) (d : ℤ) {n : ℕ} (hn : 1 ≤ n) :
    ∃ z : ℤ, sunGamma q d n = (q : ℚ) * (z : ℚ) := by
  rw [sunGamma]
  have hn_eq : n = 1 + (n - 1) := by omega
  split_ifs with hd
  · have hsum : (∑ r ∈ Finset.Icc 1 d.toNat, ((-(r : ℤ) * (q : ℤ) : ℤ) : ℚ) ^ n) =
        (q : ℚ) * ((∑ r ∈ Finset.Icc 1 d.toNat,
          (-(r : ℤ)) ^ n * (q : ℤ) ^ (n - 1) : ℤ) : ℚ) := by
      rw [Int.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hterm : (-(r : ℤ) * (q : ℤ)) ^ n = (q : ℤ) * ((-(r : ℤ)) ^ n * (q : ℤ) ^ (n - 1)) := by
        calc (-(r : ℤ) * (q : ℤ)) ^ n = (-(r : ℤ)) ^ n * (q : ℤ) ^ (1 + (n - 1)) := by
              rw [mul_pow]; exact congrArg _ (congrArg ((q : ℤ) ^ ·) hn_eq)
          _ = (q : ℤ) * ((-(r : ℤ)) ^ n * (q : ℤ) ^ (n - 1)) := by
              rw [pow_add, pow_one]; ring
      have htermQ := congrArg (Int.cast : ℤ → ℚ) hterm
      simpa only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_natCast] using htermQ
    exact ⟨_, hsum⟩
  · have hsum : -(∑ r ∈ Finset.range (-d).toNat, (((r : ℤ) * (q : ℤ) : ℤ) : ℚ) ^ n) =
        (q : ℚ) * ((-(∑ r ∈ Finset.range (-d).toNat,
          (r : ℤ) ^ n * (q : ℤ) ^ (n - 1)) : ℤ) : ℚ) := by
      rw [Int.cast_neg, mul_neg, Int.cast_sum, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hterm : ((r : ℤ) * (q : ℤ)) ^ n = (q : ℤ) * ((r : ℤ) ^ n * (q : ℤ) ^ (n - 1)) := by
        calc ((r : ℤ) * (q : ℤ)) ^ n = (r : ℤ) ^ n * (q : ℤ) ^ (1 + (n - 1)) := by
              rw [mul_pow]; exact congrArg _ (congrArg ((q : ℤ) ^ ·) hn_eq)
          _ = (q : ℤ) * ((r : ℤ) ^ n * (q : ℤ) ^ (n - 1)) := by
              rw [pow_add, pow_one]; ring
      have htermQ := congrArg (Int.cast : ℤ → ℚ) hterm
      simpa only [Int.cast_mul, Int.cast_pow, Int.cast_natCast] using htermQ
    exact ⟨_, hsum⟩

private noncomputable def sunAlphaPS (m : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n ↦ sunAlpha m n / (n.factorial : ℚ)

private noncomputable def sunGammaPS (q : ℕ) (d : ℤ) : PowerSeries ℚ :=
  PowerSeries.mk fun n ↦ sunGamma q d n / (n.factorial : ℚ)

private lemma x_mul_sunAlphaPS (m : ℕ) :
    PowerSeries.X * sunAlphaPS m =
      PowerSeries.rescale (m : ℚ) (bernoulliPowerSeries ℚ) - bernoulliPowerSeries ℚ := by
  ext n
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_X_mul, map_sub, PowerSeries.coeff_rescale, bernoulliPowerSeries,
      PowerSeries.coeff_mk]
    simp
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, sunAlphaPS, PowerSeries.coeff_mk, map_sub,
      PowerSeries.coeff_rescale, bernoulliPowerSeries, PowerSeries.coeff_mk,
      Algebra.algebraMap_self, RingHom.id_apply, sunAlpha, Nat.factorial_succ]
    have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hn1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    field_simp [hn0, hn1]

private lemma rescale_sunAlphaPS_mul_exp (q m : ℕ) (hq : 1 ≤ q) :
    PowerSeries.rescale (q : ℚ) (sunAlphaPS m) * (sunExpPS (q * m : ℕ) - 1) =
      PowerSeries.C (m : ℚ) - ∑ t ∈ Finset.range m, sunExpPS ((t : ℚ) * (q : ℚ)) := by
  have hqm : PowerSeries.rescale ((q * m : ℕ) : ℚ) (bernoulliPowerSeries ℚ) *
      (sunExpPS (q * m : ℕ) - 1) = PowerSeries.C ((q * m : ℕ) : ℚ) * PowerSeries.X := by
    have hb := congrArg (PowerSeries.rescale ((q * m : ℕ) : ℚ))
      (bernoulliPowerSeries_mul_exp_sub_one ℚ)
    simpa [PowerSeries.rescale_X, sunExpPS] using hb
  have hqB : PowerSeries.rescale (q : ℚ) (bernoulliPowerSeries ℚ) * (sunExpPS q - 1) =
      PowerSeries.C (q : ℚ) * PowerSeries.X := by
    have hb := congrArg (PowerSeries.rescale (q : ℚ)) (bernoulliPowerSeries_mul_exp_sub_one ℚ)
    simpa [PowerSeries.rescale_X, sunExpPS] using hb
  have hx_mul := congrArg (PowerSeries.rescale (q : ℚ)) (x_mul_sunAlphaPS m)
  rw [map_mul, PowerSeries.rescale_X, map_sub, PowerSeries.rescale_rescale,
    mul_comm (m : ℚ) (q : ℚ), ← Nat.cast_mul] at hx_mul
  have hgeom : sunExpPS (q * m : ℕ) - 1 =
      (sunExpPS q - 1) * ∑ t ∈ Finset.range m, sunExpPS ((t : ℚ) * (q : ℚ)) := by
    have h := sunExpPS_mul_geom (q : ℚ) m
    rw [mul_comm (m : ℚ) (q : ℚ), ← Nat.cast_mul] at h
    exact h.symm
  have hCX : (PowerSeries.C (q : ℚ) * PowerSeries.X) *
      (PowerSeries.rescale (q : ℚ) (sunAlphaPS m) * (sunExpPS (q * m : ℕ) - 1)) =
      (PowerSeries.C (q : ℚ) * PowerSeries.X) *
        (PowerSeries.C (m : ℚ) - ∑ t ∈ Finset.range m, sunExpPS ((t : ℚ) * (q : ℚ))) := by
    calc (PowerSeries.C (q : ℚ) * PowerSeries.X) *
          (PowerSeries.rescale (q : ℚ) (sunAlphaPS m) * (sunExpPS (q * m : ℕ) - 1))
        = (PowerSeries.rescale ((q * m : ℕ) : ℚ) (bernoulliPowerSeries ℚ) -
            PowerSeries.rescale (q : ℚ) (bernoulliPowerSeries ℚ)) *
            (sunExpPS (q * m : ℕ) - 1) := by rw [← hx_mul]; ring
      _ = PowerSeries.rescale ((q * m : ℕ) : ℚ) (bernoulliPowerSeries ℚ) *
            (sunExpPS (q * m : ℕ) - 1) -
            (PowerSeries.rescale (q : ℚ) (bernoulliPowerSeries ℚ) * (sunExpPS q - 1)) *
              ∑ t ∈ Finset.range m, sunExpPS ((t : ℚ) * (q : ℚ)) := by
          conv_lhs => rw [sub_mul]
          congr 1
          conv_lhs => rw [hgeom, ← mul_assoc]
      _ = PowerSeries.C ((q * m : ℕ) : ℚ) * PowerSeries.X -
            (PowerSeries.C (q : ℚ) * PowerSeries.X) *
              ∑ t ∈ Finset.range m, sunExpPS ((t : ℚ) * (q : ℚ)) := by rw [hqm, hqB]
      _ = (PowerSeries.C (q : ℚ) * PowerSeries.X) *
            (PowerSeries.C (m : ℚ) - ∑ t ∈ Finset.range m, sunExpPS ((t : ℚ) * (q : ℚ))) := by
          push_cast; simp only [map_mul]; ring
  have hCX0 : PowerSeries.C (q : ℚ) * PowerSeries.X ≠ 0 := by
    intro h0
    have hc1 := congrArg (PowerSeries.coeff 1) h0
    simp only [PowerSeries.coeff_C_mul, PowerSeries.coeff_one_X, mul_one] at hc1
    exact absurd (Nat.cast_eq_zero.mp hc1) (by omega)
  exact mul_left_cancel₀ hCX0 hCX

private lemma sunGammaPS_eq_sum (q : ℕ) (d : ℤ) :
    sunGammaPS q d =
      if 0 ≤ d then ∑ r ∈ Finset.Icc 1 d.toNat, sunExpPS (-((r : ℤ) * (q : ℤ) : ℚ))
      else -∑ r ∈ Finset.range (-d).toNat, sunExpPS (((r : ℤ) * (q : ℤ) : ℚ)) := by
  ext n
  rw [sunGammaPS, PowerSeries.coeff_mk, sunGamma]
  split_ifs with hd
  · rw [Finset.sum_div, map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp [sunExpPS, PowerSeries.coeff_rescale, div_eq_mul_inv]
  · rw [neg_div, Finset.sum_div, map_neg, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp [sunExpPS, PowerSeries.coeff_rescale, div_eq_mul_inv]

private lemma sunGammaPS_mul_exp_sub_one (q : ℕ) (d : ℤ) :
    sunGammaPS q d * (sunExpPS q - 1) = 1 - sunExpPS (-(d : ℚ) * (q : ℚ)) := by
  rw [sunGammaPS_eq_sum]
  split_ifs with hd
  · have hsum_mul : (∑ r ∈ Finset.Icc 1 d.toNat, sunExpPS (-((r : ℤ) * (q : ℤ) : ℚ))) *
        (sunExpPS q - 1) =
        ∑ r ∈ Finset.Icc 1 d.toNat,
          (sunExpPS (-(((r - 1 : ℤ) * (q : ℤ) : ℚ))) -
            sunExpPS (-((r : ℤ) * (q : ℤ) : ℚ))) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [mul_sub, mul_one, sunExpPS_add]
      congr 1
      congr 1
      push_cast
      ring
    rw [hsum_mul, ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
      Nat.add_sub_cancel]
    have hrew : (∑ x ∈ Finset.range d.toNat,
        (sunExpPS (-((((1 + x : ℕ) : ℤ) - 1 : ℤ) * (q : ℤ) : ℚ)) -
          sunExpPS (-(((1 + x : ℕ) : ℤ) * (q : ℤ) : ℚ)))) =
        ∑ k ∈ Finset.range d.toNat,
          (sunExpPS (-((k : ℚ) * (q : ℚ))) - sunExpPS (-(((k + 1 : ℕ) : ℚ) * (q : ℚ)))) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      congr 2
      · congr 1; push_cast; ring
      · congr 1; push_cast; ring
    rw [hrew, Finset.sum_range_sub' (fun k ↦ sunExpPS (-((k : ℚ) * (q : ℚ)))) d.toNat,
      Nat.cast_zero, zero_mul, neg_zero, sunExpPS_zero]
    have hdto : ((d.toNat : ℕ) : ℚ) = (d : ℚ) := by exact_mod_cast Int.toNat_of_nonneg hd
    rw [hdto]
    ring_nf
  · have hsum_mul : -(∑ r ∈ Finset.range (-d).toNat, sunExpPS (((r : ℤ) * (q : ℤ) : ℚ))) *
        (sunExpPS q - 1) =
        -∑ r ∈ Finset.range (-d).toNat,
          (sunExpPS ((((r + 1 : ℕ) : ℚ) * (q : ℚ))) - sunExpPS ((r : ℚ) * (q : ℚ))) := by
      rw [neg_mul, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [mul_sub, mul_one, sunExpPS_add]
      congr 1
      congr 1
      push_cast
      ring
    rw [hsum_mul, Finset.sum_range_sub (fun r ↦ sunExpPS ((r : ℚ) * (q : ℚ))) (-d).toNat,
      Nat.cast_zero, zero_mul, sunExpPS_zero]
    have hnn : 0 ≤ -d := by omega
    have hdto : (((-d).toNat : ℕ) : ℚ) = -(d : ℚ) := by exact_mod_cast Int.toNat_of_nonneg hnn
    rw [hdto]
    ring_nf

private lemma sunGammaPS_mul_exp_qm (q m : ℕ) (d : ℤ) :
    sunGammaPS q d * (sunExpPS (q * m : ℕ) - 1) =
      (∑ t ∈ Finset.range m, sunExpPS ((t : ℚ) * (q : ℚ))) -
        ∑ t ∈ Finset.range m, sunExpPS (((t : ℤ) - d : ℚ) * (q : ℚ)) := by
  have hgeom : sunExpPS (q * m : ℕ) - 1 =
      (sunExpPS q - 1) * ∑ t ∈ Finset.range m, sunExpPS ((t : ℚ) * (q : ℚ)) := by
    have h := sunExpPS_mul_geom (q : ℚ) m
    rw [mul_comm (m : ℚ) (q : ℚ), ← Nat.cast_mul] at h
    exact h.symm
  rw [hgeom, ← mul_assoc, sunGammaPS_mul_exp_sub_one, sub_mul, one_mul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [sunExpPS_add]
  congr 1
  push_cast
  ring

private lemma sun_prod_range_bijection (a : ℤ) {q m : ℕ} (hq : 1 ≤ q) (hm : 1 ≤ m)
    (hmq : m.Coprime q) (f : ℕ → PowerSeries ℚ) :
    (∑ j ∈ Finset.range q, ∑ t ∈ Finset.range m,
        f (q * t + ((a + (j : ℤ) * (m : ℤ)) % (q : ℤ)).toNat)) =
      ∑ r ∈ Finset.range (q * m), f r := by
  have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
  have : NeZero q := ⟨by omega⟩
  let u : ℕ → ℕ := fun j ↦ ((a + (j : ℤ) * (m : ℤ)) % (q : ℤ)).toNat
  have hu_Z : ∀ j : ℕ, (u j : ℤ) = (a + (j : ℤ) * (m : ℤ)) % (q : ℤ) := fun j ↦
    Int.toNat_of_nonneg (Int.emod_nonneg _ hqZ.ne')
  have hu_lt : ∀ j : ℕ, u j < q := fun j ↦ by
    have h := Int.emod_lt_of_pos (a + (j : ℤ) * (m : ℤ)) hqZ
    exact_mod_cast (hu_Z j).symm ▸ h
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun p _ ↦ q * p.2 + u p.1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro ⟨j, t⟩ hp
    dsimp only at hp ⊢
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    rw [Finset.mem_range]
    have hle : q * t + u j ≤ q * (m - 1) + (q - 1) :=
      Nat.add_le_add (Nat.mul_le_mul_left q (by omega)) (by have := hu_lt j; omega)
    have hqm : q * (m - 1) + (q - 1) < q * m := by
      calc q * (m - 1) + (q - 1) < q * (m - 1) + q := by omega
        _ = q * ((m - 1) + 1) := by ring
        _ = q * m := by rw [Nat.sub_add_cancel hm]
    omega
  · intro ⟨j₁, t₁⟩ hp₁ ⟨j₂, t₂⟩ hp₂ hEq
    dsimp only at hp₁ hp₂ hEq
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp₁ hp₂
    have hdiv1 : (q * t₁ + u j₁) / q = t₁ := by
      rw [Nat.mul_add_div hq, Nat.div_eq_of_lt (hu_lt j₁), add_zero]
    have hdiv2 : (q * t₂ + u j₂) / q = t₂ := by
      rw [Nat.mul_add_div hq, Nat.div_eq_of_lt (hu_lt j₂), add_zero]
    have ht : t₁ = t₂ := by rw [← hdiv1, ← hdiv2, hEq]
    have hu : u j₁ = u j₂ := by rw [ht] at hEq; exact Nat.add_left_cancel hEq
    have huZ : ((a + (j₁ : ℤ) * (m : ℤ)) % (q : ℤ)) = (a + (j₂ : ℤ) * (m : ℤ)) % (q : ℤ) := by
      rw [← hu_Z j₁, ← hu_Z j₂, hu]
    have hzm : ((a + (j₁ : ℤ) * (m : ℤ) : ℤ) : ZMod q) =
        ((a + (j₂ : ℤ) * (m : ℤ) : ℤ) : ZMod q) := by
      rw [← ZMod.intCast_mod (a + (j₁ : ℤ) * (m : ℤ)),
        ← ZMod.intCast_mod (a + (j₂ : ℤ) * (m : ℤ)), huZ]
    have hzm' : ((j₁ : ZMod q) * (m : ZMod q)) = (j₂ : ZMod q) * (m : ZMod q) := by
      have h := add_left_cancel (by simpa using hzm : (a : ZMod q) + _ = (a : ZMod q) + _)
      exact_mod_cast h
    let um : (ZMod q)ˣ := ZMod.unitOfCoprime m hmq
    have hum : (um : ZMod q) = (m : ZMod q) := ZMod.coe_unitOfCoprime m hmq
    have hjz : (j₁ : ZMod q) = (j₂ : ZMod q) := by
      have h' := congrArg (fun z : ZMod q ↦ z * ((um⁻¹ : (ZMod q)ˣ) : ZMod q)) hzm'
      simpa [← hum, mul_assoc] using h'
    have hj : j₁ = j₂ := by
      have hval := congrArg ZMod.val hjz
      rwa [ZMod.val_natCast_of_lt hp₁.1, ZMod.val_natCast_of_lt hp₂.1] at hval
    ext <;> simp [hj, ht]
  · intro r hr
    rw [Finset.mem_range] at hr
    let t := r / q
    let u₀ := r % q
    let um : (ZMod q)ˣ := ZMod.unitOfCoprime m hmq
    have hum : (um : ZMod q) = (m : ZMod q) := ZMod.coe_unitOfCoprime m hmq
    let jz : ZMod q := ((u₀ : ZMod q) - (a : ZMod q)) * ((um⁻¹ : (ZMod q)ˣ) : ZMod q)
    let j : ℕ := jz.val
    have hj_lt : j < q := jz.val_lt
    have ht_lt : t < m := Nat.div_lt_of_lt_mul (mul_comm q m ▸ hr)
    refine ⟨(j, t), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hj_lt,
      Finset.mem_range.mpr ht_lt⟩, ?_⟩
    have huj : u j = u₀ := by
      have hj_cast : (j : ZMod q) = jz := ZMod.natCast_zmod_val jz
      have hmod_zmod : ((a + (j : ℤ) * (m : ℤ) : ℤ) : ZMod q) = (u₀ : ZMod q) := by
        push_cast
        rw [hj_cast]
        dsimp only [jz]
        rw [← hum, mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one,
          add_sub_cancel]
      have hsub0 : ((a + (j : ℤ) * (m : ℤ) - (u₀ : ℤ) : ℤ) : ZMod q) = 0 := by
        push_cast at hmod_zmod ⊢
        rw [hmod_zmod, sub_self]
      have hdvd_q : (q : ℤ) ∣ a + (j : ℤ) * (m : ℤ) - (u₀ : ℤ) :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp hsub0
      have hmodZ : (a + (j : ℤ) * (m : ℤ)) % (q : ℤ) = (u₀ : ℤ) := by
        have heq := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.dvd_iff_emod_eq_zero.mp hdvd_q)
        rwa [Int.emod_eq_of_lt (Int.natCast_nonneg u₀) (by exact_mod_cast Nat.mod_lt r hq)] at heq
      have htonat := congrArg Int.toNat hmodZ
      rw [← hu_Z j, Int.toNat_natCast, Int.toNat_natCast] at htonat
      exact htonat
    rw [huj]
    exact Nat.div_add_mod r q

/-- Exact algebraic identity underlying Z.-H. Sun's Bernoulli polynomial congruence (`eq:43`):
for all $q, m, k \ge 1$ with $\gcd(m, q) = 1$, $a \in \mathbb{Z}$, and $x \in \mathbb{Q}$,
$$\frac{1}{k}\left(m^k B_k\!\left(\frac{x + a}{m}\right) - B_k(x)\right)
  = \sum_{j=0}^{q-1} \sum_{n=0}^{k-1} \binom{k - 1}{n}
      \bigl(q^n \alpha_n(m) + \gamma_n(q, \lfloor (a + j m)/q \rfloor)\bigr)
      (x + a + j m)^{k - 1 - n},$$
where $\alpha_0(m) = \frac{1 - m}{2}$, $\alpha_n(m) = \frac{m^{n+1} - 1}{n + 1} B_{n+1}$, and
$\gamma_n(q, d)$ equals $\sum_{r=1}^d (-r q)^n$ for $d \ge 0$ and $-\sum_{r=0}^{-d-1} (r q)^n$ for
$d < 0$. -/
theorem sun_bernoulli_exact {q m k : ℕ} (hq : 1 ≤ q) (hm : 1 ≤ m) (hk : 1 ≤ k)
    (hmq : m.Coprime q) (a : ℤ) (x : ℚ) :
    (m : ℚ) ^ k * (Polynomial.bernoulli k).eval ((x + (a : ℚ)) / (m : ℚ)) / (k : ℚ) -
        (Polynomial.bernoulli k).eval x / (k : ℚ) =
      ∑ j ∈ Finset.range q, ∑ n ∈ Finset.range k,
        ((k - 1).choose n : ℚ) *
          ((q : ℚ) ^ n * sunAlpha m n + sunGamma q ((a + (j : ℤ) * (m : ℤ)) / (q : ℤ)) n) *
          (x + (a : ℚ) + (j : ℚ) * (m : ℚ)) ^ (k - 1 - n) := by
  let L : PowerSeries ℚ :=
    PowerSeries.rescale (m : ℚ) (PowerSeries.bernoulliPoly ((x + (a : ℚ)) / (m : ℚ))) -
      PowerSeries.bernoulliPoly x
  let d : ℕ → ℤ := fun j ↦ (a + (j : ℤ) * (m : ℤ)) / (q : ℤ)
  let R_sum : PowerSeries ℚ :=
    ∑ j ∈ Finset.range q,
      (PowerSeries.rescale (q : ℚ) (sunAlphaPS m) + sunGammaPS q (d j)) *
        sunExpPS (x + (a : ℚ) + (j : ℚ) * (m : ℚ))
  have hmQ : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hL_mul : L * (sunExpPS (q * m : ℕ) - 1) = (PowerSeries.X * R_sum) *
      (sunExpPS (q * m : ℕ) - 1) := by
    have hL1 : PowerSeries.rescale (m : ℚ)
          (PowerSeries.bernoulliPoly ((x + (a : ℚ)) / (m : ℚ))) * (sunExpPS m - 1) =
        PowerSeries.C (m : ℚ) * PowerSeries.X * sunExpPS (x + (a : ℚ)) := by
      rw [PowerSeries.bernoulliPoly_eq_mul_exp, map_mul, PowerSeries.rescale_rescale,
        div_mul_cancel₀ _ hmQ]
      have hb := congrArg (PowerSeries.rescale (m : ℚ)) (bernoulliPowerSeries_mul_exp_sub_one ℚ)
      rw [map_mul, map_sub, map_one, PowerSeries.rescale_X] at hb
      calc PowerSeries.rescale (m : ℚ) (bernoulliPowerSeries ℚ) * sunExpPS (x + (a : ℚ)) *
            (sunExpPS m - 1)
          = (PowerSeries.rescale (m : ℚ) (bernoulliPowerSeries ℚ) * (sunExpPS m - 1)) *
              sunExpPS (x + (a : ℚ)) := by ring
        _ = (PowerSeries.C (m : ℚ) * PowerSeries.X) * sunExpPS (x + (a : ℚ)) := by
            simpa [sunExpPS] using congrArg (· * sunExpPS (x + (a : ℚ))) hb
    have hL2 : PowerSeries.bernoulliPoly x * (sunExpPS 1 - 1) = PowerSeries.X * sunExpPS x := by
      rw [PowerSeries.bernoulliPoly_eq_mul_exp]
      have hb := bernoulliPowerSeries_mul_exp_sub_one ℚ
      calc bernoulliPowerSeries ℚ * PowerSeries.rescale x (PowerSeries.exp ℚ) * (sunExpPS 1 - 1)
          = (bernoulliPowerSeries ℚ * (sunExpPS 1 - 1)) * sunExpPS x := by
              simp [sunExpPS]; ring
        _ = PowerSeries.X * sunExpPS x := by
            have h1 : sunExpPS 1 = PowerSeries.exp ℚ := by simp [sunExpPS]
            rw [h1, hb]
    have hgeom_m : sunExpPS (q * m : ℕ) - 1 =
        (sunExpPS m - 1) * ∑ j ∈ Finset.range q, sunExpPS ((j : ℚ) * (m : ℚ)) := by
      have h := sunExpPS_mul_geom (m : ℚ) q
      rw [mul_comm (q : ℚ) (m : ℚ), ← Nat.cast_mul, mul_comm m q] at h
      exact h.symm
    have hgeom_1 : sunExpPS (q * m : ℕ) - 1 =
        (sunExpPS 1 - 1) * ∑ r ∈ Finset.range (q * m), sunExpPS (r : ℚ) := by
      have h := sunExpPS_mul_geom 1 (q * m)
      simpa using h.symm
    have hLHS_exp : L * (sunExpPS (q * m : ℕ) - 1) =
        PowerSeries.X * (∑ j ∈ Finset.range q,
          PowerSeries.C (m : ℚ) * sunExpPS (x + (a : ℚ) + (j : ℚ) * (m : ℚ))) -
          PowerSeries.X * (∑ r ∈ Finset.range (q * m), sunExpPS (x + (r : ℚ))) := by
      dsimp only [L]
      rw [sub_mul]
      congr 1
      · rw [hgeom_m, ← mul_assoc, hL1, mul_comm (PowerSeries.C (m : ℚ)) PowerSeries.X,
          mul_assoc, mul_assoc, Finset.mul_sum, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [sunExpPS_add]
      · rw [hgeom_1, ← mul_assoc, hL2, mul_assoc, Finset.mul_sum]
        refine congrArg ((PowerSeries.X : PowerSeries ℚ) * ·) ?_
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [sunExpPS_add]
    have hRHS_exp : (PowerSeries.X * R_sum) * (sunExpPS (q * m : ℕ) - 1) =
        PowerSeries.X * ∑ j ∈ Finset.range q,
          ((PowerSeries.C (m : ℚ) * sunExpPS (x + (a : ℚ) + (j : ℚ) * (m : ℚ))) -
            ∑ t ∈ Finset.range m, sunExpPS (x + (q : ℚ) * (t : ℚ) +
              (((a + (j : ℤ) * (m : ℤ)) % (q : ℤ)).toNat : ℚ))) := by
      dsimp only [R_sum]
      rw [mul_assoc, Finset.sum_mul]
      refine congrArg ((PowerSeries.X : PowerSeries ℚ) * ·) ?_
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_right_comm, add_mul, rescale_sunAlphaPS_mul_exp q m hq,
        sunGammaPS_mul_exp_qm q m (d j), sub_add_sub_cancel, sub_mul, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [sunExpPS_add]
      congr 1
      have hhq : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
      have htonat : ((((a + (j : ℤ) * (m : ℤ)) % (q : ℤ)).toNat : ℕ) : ℤ) =
          (a + (j : ℤ) * (m : ℤ)) % (q : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg _ hhq.ne')
      have hrel : (a : ℚ) + (j : ℚ) * (m : ℚ) - (d j : ℚ) * (q : ℚ) =
          (((a + (j : ℤ) * (m : ℤ)) % (q : ℤ)).toNat : ℚ) := by
        have hrelZ : a + (j : ℤ) * (m : ℤ) - d j * (q : ℤ) =
            (((a + (j : ℤ) * (m : ℤ)) % (q : ℤ)).toNat : ℤ) := by
          rw [htonat]
          dsimp only [d]
          linarith [Int.mul_ediv_add_emod (a + (j : ℤ) * (m : ℤ)) (q : ℤ)]
        exact_mod_cast hrelZ
      push_cast
      linarith
    rw [hLHS_exp, hRHS_exp, Finset.sum_sub_distrib, mul_sub]
    congr 2
    refine (sun_prod_range_bijection a hq hm hmq (fun r ↦ sunExpPS (x + (r : ℚ)))).symm.trans ?_
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
    push_cast
    ring_nf
  have hqm_ne : ((q * m : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_pos hq hm).ne'
  have hL_eq : L = PowerSeries.X * R_sum :=
    mul_right_cancel₀ (sunExpPS_sub_one_ne_zero hqm_ne) hL_mul
  have hcoeff := congrArg (fun f ↦ ((k - 1).factorial : ℚ) * PowerSeries.coeff k f) hL_eq
  have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hLHS_coeff : ((k - 1).factorial : ℚ) * PowerSeries.coeff k L =
      (m : ℚ) ^ k * (Polynomial.bernoulli k).eval ((x + (a : ℚ)) / (m : ℚ)) / (k : ℚ) -
        (Polynomial.bernoulli k).eval x / (k : ℚ) := by
    have hk_fac : (k.factorial : ℚ) = (k : ℚ) * ((k - 1).factorial : ℚ) := by
      exact_mod_cast (Nat.mul_factorial_pred (by omega : k ≠ 0)).symm
    have hkm10 : ((k - 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    simp only [L, map_sub, PowerSeries.coeff_rescale, PowerSeries.coeff_bernoulliPoly,
      Algebra.algebraMap_self, RingHom.id_apply, Polynomial.aeval_def, Polynomial.eval₂_id,
      hk_fac]
    field_simp [hk0, hkm10]
  have hRHS_coeff : ((k - 1).factorial : ℚ) * PowerSeries.coeff k (PowerSeries.X * R_sum) =
      ∑ j ∈ Finset.range q, ∑ n ∈ Finset.range k,
        ((k - 1).choose n : ℚ) *
          ((q : ℚ) ^ n * sunAlpha m n + sunGamma q (d j) n) *
          (x + (a : ℚ) + (j : ℚ) * (m : ℚ)) ^ (k - 1 - n) := by
    have hX : PowerSeries.coeff k (PowerSeries.X * R_sum) = PowerSeries.coeff (k - 1) R_sum := by
      have hk_eq : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hk_eq, PowerSeries.coeff_succ_X_mul]
    rw [hX]
    dsimp only [R_sum]
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      show (k - 1).succ = k by omega, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn_le : n ≤ k - 1 := by have := Finset.mem_range.mp hn; omega
    have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hkn0 : ((k - 1 - n).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - 1 - n))
    simp only [map_add, PowerSeries.coeff_rescale, sunAlphaPS, sunGammaPS, PowerSeries.coeff_mk,
      sunExpPS, PowerSeries.coeff_exp, Algebra.algebraMap_self, RingHom.id_apply,
      Nat.cast_choose ℚ hn_le]
    field_simp [hn0, hkn0]
  rw [← hLHS_coeff, ← hRHS_coeff, hcoeff]

private lemma qModEq_prime_pow_sunAlpha_term {p q v m n : ℕ} (hp : p.Prime) (hv : 1 ≤ v)
    (hn : 1 ≤ n) (hpm : ¬ p ∣ m) (hq_pow : p ^ v ∣ q) :
    Rat.QModEq (p ^ v) ((q : ℚ) ^ n * sunAlpha m n) 0 := by
  have hp_fact : Fact p.Prime := ⟨hp⟩
  rcases eq_or_ne n 1 with rfl | hn2
  · rw [sunAlpha, show (1 + 1 : ℕ) = 2 by rfl, bernoulli_two, pow_one]
    have h12 : ((m : ℚ) ^ 2 - 1) / ((2 : ℕ) : ℚ) * (6 : ℚ)⁻¹ =
        (((m : ℤ) ^ 2 - 1 : ℤ) : ℚ) / 12 := by
      push_cast; ring
    rw [h12]
    obtain ⟨u, hu⟩ := hq_pow
    have hfac_int : Rat.IsModIntegral p ((((m : ℤ) ^ 2 - 1 : ℤ) : ℚ) / 12 * (u : ℚ)) := by
      have hu_int := Rat.isModIntegral_natCast p u
      by_cases hp2 : p = 2
      · subst hp2
        have hm_odd : m % 2 = 1 :=
          Nat.odd_iff.mp (Nat.not_even_iff_odd.mp (fun hev ↦ hpm hev.two_dvd))
        obtain ⟨t, ht⟩ : ∃ t : ℕ, m = 2 * t + 1 := ⟨m / 2, by omega⟩
        have h4 : (4 : ℤ) ∣ (m : ℤ) ^ 2 - 1 := by
          have ht_eq : (m : ℤ) ^ 2 - 1 = 4 * ((t : ℤ) * ((t : ℤ) + 1)) := by
            have : (m : ℤ) = 2 * (t : ℤ) + 1 := by exact_mod_cast ht
            rw [this]; ring
          exact ⟨_, ht_eq⟩
        obtain ⟨c, hc⟩ := h4
        have hEq : (((m : ℤ) ^ 2 - 1 : ℤ) : ℚ) / 12 = (c : ℚ) / (3 : ℚ) := by
          have hcQ : (((m : ℤ) ^ 2 - 1 : ℤ) : ℚ) = 4 * (c : ℚ) := by exact_mod_cast hc
          rw [hcQ]; ring
        rw [hEq]
        exact ((Rat.isModIntegral_intCast 2 c).div_natCast (by decide) (by decide)).mul hu_int
      · by_cases hp3 : p = 3
        · subst hp3
          have hm3 : m % 3 = 1 ∨ m % 3 = 2 := by
            have := Nat.mod_lt m (by decide : 0 < 3)
            have hne0 : m % 3 ≠ 0 := fun h ↦ hpm (Nat.dvd_of_mod_eq_zero h)
            omega
          have h3 : (3 : ℤ) ∣ (m : ℤ) ^ 2 - 1 := by
            rcases hm3 with h1 | h2
            · refine ⟨(m / 3 : ℕ) * ((m : ℤ) + 1), ?_⟩
              have hm_eq : (m : ℤ) = 3 * ((m / 3 : ℕ) : ℤ) + 1 := by
                exact_mod_cast (by omega : m = 3 * (m / 3) + 1)
              calc (m : ℤ) ^ 2 - 1 = ((m : ℤ) - 1) * ((m : ℤ) + 1) := by ring
                _ = 3 * (((m / 3 : ℕ) : ℤ) * ((m : ℤ) + 1)) := by rw [hm_eq]; ring
            · refine ⟨((m / 3 : ℕ) + 1 : ℕ) * ((m : ℤ) - 1), ?_⟩
              have hm_eq : (m : ℤ) = 3 * ((m / 3 : ℕ) : ℤ) + 2 := by
                exact_mod_cast (by omega : m = 3 * (m / 3) + 2)
              calc (m : ℤ) ^ 2 - 1 = ((m : ℤ) + 1) * ((m : ℤ) - 1) := by ring
                _ = 3 * (((m / 3 + 1 : ℕ) : ℤ) * ((m : ℤ) - 1)) := by rw [hm_eq]; push_cast; ring
          obtain ⟨c, hc⟩ := h3
          have hEq : (((m : ℤ) ^ 2 - 1 : ℤ) : ℚ) / 12 = (c : ℚ) / (4 : ℚ) := by
            have hcQ : (((m : ℤ) ^ 2 - 1 : ℤ) : ℚ) = 3 * (c : ℚ) := by exact_mod_cast hc
            rw [hcQ]; ring
          rw [hEq]
          exact ((Rat.isModIntegral_intCast 3 c).div_natCast (by decide) (by decide)).mul hu_int
        · have h12p : (12 : ℕ).Coprime p := by
            have h2p : (2 : ℕ).Coprime p := (hp.coprime_iff_not_dvd.mpr fun hd ↦ by
              have := (Nat.dvd_prime Nat.prime_two).mp hd
              rcases this with h | h <;> simp_all).symm
            have h3p : (3 : ℕ).Coprime p := (hp.coprime_iff_not_dvd.mpr fun hd ↦ by
              have := (Nat.dvd_prime Nat.prime_three).mp hd
              rcases this with h | h <;> simp_all).symm
            exact (h2p.mul_left h2p).mul_left h3p
          exact ((Rat.isModIntegral_intCast p ((m : ℤ) ^ 2 - 1)).div_natCast
            (by decide) h12p).mul hu_int
    have hrew : (q : ℚ) * ((((m : ℤ) ^ 2 - 1 : ℤ) : ℚ) / 12) =
        (p : ℚ) ^ v * ((((m : ℤ) ^ 2 - 1 : ℤ) : ℚ) / 12 * (u : ℚ)) := by
      have hqQ : (q : ℚ) = (p : ℚ) ^ v * (u : ℚ) := by exact_mod_cast hu
      rw [hqQ]; ring
    rw [hrew]
    exact Rat.qModEq_mul_prime_pow_zero hfac_int le_rfl
  · rcases eq_or_ne q 0 with rfl | hq0
    · simp [zero_pow (by omega : n ≠ 0)]
    rcases Nat.even_or_odd (n + 1) with ⟨s, hs⟩ | ⟨t, ht⟩
    · have hs2 : 2 ≤ s := by
        rcases eq_or_ne n 0 with rfl | hn0
        · omega
        · have : 2 ≤ n := by omega
          omega
      have hn_eq : n = 2 * s - 1 := by omega
      rw [sunAlpha, show n + 1 = 2 * s by omega]
      by_cases hm1 : m = 1
      · subst hm1; simp
      have hm0 : m ≠ 0 := fun h ↦ hpm (h ▸ dvd_zero p)
      have hB_ne : bernoulli (2 * s) ≠ 0 := Bernoulli.bernoulli_two_mul_ne_zero s
      have hm_ne : ((m : ℚ) ^ (2 * s) - 1) ≠ 0 := by
        have h1 : (1 : ℚ) < (m : ℚ) ^ (2 * s) :=
          one_lt_pow₀ (by exact_mod_cast (by omega : 1 < m)) (by omega)
        linarith
      have hq_ne : (q : ℚ) ^ n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr hq0)
      have hs_ne : ((2 * s : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Rat.qModEq_prime_pow_iff_padicValRat hv, sub_zero]
      right
      rw [← mul_assoc, padicValRat.mul (mul_ne_zero hq_ne (div_ne_zero hm_ne hs_ne)) hB_ne,
        padicValRat.mul hq_ne (div_ne_zero hm_ne hs_ne),
        padicValRat.div hm_ne hs_ne, padicValRat.pow]
      have hval_q : (v : ℤ) ≤ padicValRat p (q : ℚ) := by
        rw [padicValRat.of_nat]
        exact_mod_cast (Nat.pow_dvd_iff_le_multiplicity hp.ne_one hq0).mp hq_pow
      have hval_B : (-1 : ℤ) ≤ padicValRat p (bernoulli (2 * s)) := by
        rw [padicValRat_def]
        have hden_sq := Bernoulli.squarefree_den_bernoulli_two_mul s
        have hden_le : multiplicity p (bernoulli (2 * s)).den ≤ 1 := by
          by_contra hgt
          have h2 : 2 ≤ multiplicity p (bernoulli (2 * s)).den := by omega
          have hdvd : p ^ 2 ∣ (bernoulli (2 * s)).den :=
            (Nat.pow_dvd_iff_le_multiplicity hp.ne_one (bernoulli (2 * s)).den_nz).mpr h2
          exact hp.not_isUnit (hden_sq p (sq p ▸ hdvd))
        omega
      have hval_s_bound : ∀ {a : ℕ} (ha : 1 ≤ a),
          multiplicity p a ≤ if p = 2 then a - 1 else 2 * a - 3 := by
        intro a ha
        set k := multiplicity p a
        have hk_le : p ^ k ∣ a :=
          (Nat.pow_dvd_iff_le_multiplicity hp.ne_one (by omega)).mpr le_rfl
        have hk_pow : p ^ k ≤ a := Nat.le_of_dvd ha hk_le
        split_ifs with hp2
        · subst hp2
          have h2k : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self
          omega
        · have hp3 : 3 ≤ p := by have := hp.two_le; omega
          have h3k : 2 * k + 1 ≤ 3 ^ k := by
            clear hk_le hk_pow hB_ne
            generalize k = r
            induction r with
            | zero => norm_num
            | succ r ih =>
              calc 2 * (r + 1) + 1 ≤ 3 * (2 * r + 1) := by omega
                _ ≤ 3 * 3 ^ r := Nat.mul_le_mul_left 3 ih
                _ = 3 ^ (r + 1) := by rw [pow_succ']
          have hpk : 3 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp3 k
          omega
      by_cases hp2 : p = 2
      · subst hp2
        have hval_num : (3 : ℤ) ≤ padicValRat 2 ((m : ℚ) ^ (2 * s) - 1) := by
          have hm_odd : Odd m := Nat.not_even_iff_odd.mp (fun hev ↦ hpm hev.two_dvd)
          obtain ⟨t, ht⟩ := hm_odd
          have htm : (m : ℤ) = 2 * (t : ℤ) + 1 := by exact_mod_cast ht
          have h8 : (8 : ℤ) ∣ (m : ℤ) ^ 2 - 1 := by
            rcases Int.even_or_odd (t : ℤ) with ⟨c, hc⟩ | ⟨c, hc⟩
            · exact ⟨c * ((t : ℤ) + 1), by rw [htm, hc]; ring⟩
            · exact ⟨(t : ℤ) * (c + 1), by rw [htm, hc]; ring⟩
          have h8s : (8 : ℤ) ∣ (m : ℤ) ^ (2 * s) - 1 := by
            rw [pow_mul]
            exact Int.modEq_iff_dvd.mp
              (by simpa only [one_pow] using (Int.modEq_iff_dvd.mpr h8).pow s)
          have hge1 : 1 ≤ m ^ (2 * s) := Nat.one_le_pow (2 * s) m (by omega)
          have hpow2 : 2 ≤ m ^ (2 * s) :=
            le_trans (by omega : 2 ≤ m) (Nat.le_self_pow (by omega) m)
          have h8s_nat : 2 ^ 3 ∣ m ^ (2 * s) - 1 := by
            have h8s' : ((2 ^ 3 : ℕ) : ℤ) ∣ ((m ^ (2 * s) - 1 : ℕ) : ℤ) := by
              rw [Nat.cast_sub hge1, Nat.cast_pow, Nat.cast_one]
              exact h8s
            exact Int.natCast_dvd_natCast.mp h8s'
          have hCast : ((m : ℚ) ^ (2 * s) - 1) = (((m ^ (2 * s) - 1 : ℕ) : ℚ)) := by
            rw [Nat.cast_sub hge1, Nat.cast_pow, Nat.cast_one]
          rw [hCast, padicValRat.of_nat]
          exact_mod_cast (Nat.pow_dvd_iff_le_multiplicity (by decide) (by omega)).mp h8s_nat
        have hval_2s : padicValRat 2 (((2 * s : ℕ) : ℚ)) ≤ s := by
          have hmul22 : multiplicity 2 2 = 1 := by simp
          rw [padicValRat.of_nat, Nat.multiplicity_mul (by decide) (by omega), hmul22,
            Nat.cast_add, Nat.cast_one]
          have hle := hval_s_bound (by omega : 1 ≤ s)
          simp only [↓reduceIte] at hle
          omega
        have h1 : (1 : ℤ) ≤ v := by exact_mod_cast hv
        have hs_int : (2 : ℤ) ≤ s := by exact_mod_cast hs2
        have hn_int : (n : ℤ) = 2 * s - 1 := by
          have hn1 : n + 1 = 2 * s := by omega
          have hn1Z : (n : ℤ) + 1 = 2 * (s : ℤ) := by exact_mod_cast hn1
          linarith
        nlinarith
      · have hval_num : (0 : ℤ) ≤ padicValRat p ((m : ℚ) ^ (2 * s) - 1) := by
          have hCast : ((m : ℚ) ^ (2 * s) - 1) = ((((m : ℤ) ^ (2 * s) - 1 : ℤ) : ℚ)) := by
            push_cast; rfl
          rw [hCast, padicValRat.of_int_multiplicity]
          exact Int.natCast_nonneg _
        have hval_2s : padicValRat p (((2 * s : ℕ) : ℚ)) ≤ 2 * (s : ℤ) - 3 := by
          rw [padicValRat.of_nat, Nat.multiplicity_mul (by decide) (by omega),
            multiplicity_eq_zero_of_not_dvd (fun h ↦ hp2
              ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left hp.ne_one)),
            zero_add]
          have hle := hval_s_bound (by omega : 1 ≤ s)
          simp only [hp2, ↓reduceIte] at hle
          have hleZ : (multiplicity p s : ℤ) ≤ ((2 * s - 3 : ℕ) : ℤ) := by exact_mod_cast hle
          have hsubZ : ((2 * s - 3 : ℕ) : ℤ) = 2 * (s : ℤ) - 3 := by omega
          linarith
        have h1 : (1 : ℤ) ≤ v := by exact_mod_cast hv
        have hs_int : (2 : ℤ) ≤ s := by exact_mod_cast hs2
        have hn_int : (n : ℤ) = 2 * s - 1 := by
          have hn1 : n + 1 = 2 * s := by omega
          have hn1Z : (n : ℤ) + 1 = 2 * (s : ℤ) := by exact_mod_cast hn1
          linarith
        nlinarith
    · rw [sunAlpha, bernoulli_eq_zero_of_odd ⟨t, ht⟩ (by omega), mul_zero, mul_zero]

private lemma isModIntegral_sunAlpha_zero {q m : ℕ} (hmq : m.Coprime q) :
    Rat.IsModIntegral q (sunAlpha m 0) := by
  rw [sunAlpha_zero]
  by_cases h2q : 2 ∣ q
  · have hm_odd : m % 2 = 1 := by
      by_contra hne
      have h2m : 2 ∣ m := Nat.dvd_of_mod_eq_zero (by omega)
      exact absurd (Nat.dvd_gcd h2m h2q) (by rw [hmq.gcd_eq_one]; decide)
    obtain ⟨t, ht⟩ : ∃ t : ℕ, m = 2 * t + 1 := ⟨m / 2, by omega⟩
    have hEq : (1 - (m : ℚ)) / 2 = ((-(t : ℤ) : ℤ) : ℚ) := by
      have : (m : ℚ) = 2 * (t : ℚ) + 1 := by exact_mod_cast ht
      rw [this]; push_cast; ring
    rw [hEq]
    exact Rat.isModIntegral_intCast q (-t)
  · have h2cop : (2 : ℕ).Coprime q := (Nat.prime_two.coprime_iff_not_dvd.mpr h2q)
    have hEq : (1 - (m : ℚ)) / 2 = ((1 - (m : ℤ) : ℤ) : ℚ) / (2 : ℚ) := by push_cast; rfl
    rw [hEq]
    exact (Rat.isModIntegral_intCast q (1 - m)).div_natCast two_ne_zero h2cop

/-- Z.-H. Sun's Bernoulli polynomial congruence (`eq:43`): for integers $a \in \mathbb{Z}$,
$k, q, m \ge 1$ with $\gcd(m, q) = 1$, and any $q$-integral rational $x \in \mathbb{Q}$,
$$\frac{1}{k}\left(m^k B_k\!\left(\frac{x + a}{m}\right) - B_k(x)\right)
  \equiv \sum_{j=0}^{q-1} \left(\left\lfloor \frac{a + j m}{q} \right\rfloor +
    \frac{1 - m}{2}\right)(x + a + j m)^{k - 1} \pmod{q}.$$ -/
theorem bernoulli_div_sub_modEq_sun {q m k : ℕ} (hq : 1 ≤ q) (hm : 1 ≤ m) (hk : 1 ≤ k)
    (hmq : m.Coprime q) (a : ℤ) {x : ℚ} (hx : Rat.IsModIntegral q x) :
    Rat.QModEq q
      (((m : ℚ) ^ k * (Polynomial.bernoulli k).eval ((x + (a : ℚ)) / (m : ℚ)) -
          (Polynomial.bernoulli k).eval x) / (k : ℚ))
      (∑ j ∈ Finset.range q,
        ((((a + (j : ℤ) * (m : ℤ)) / (q : ℤ) : ℤ) : ℚ) + (1 - (m : ℚ)) / 2) *
          (x + (a : ℚ) + (j : ℚ) * (m : ℚ)) ^ (k - 1)) := by
  have hLHS_eq : ((m : ℚ) ^ k * (Polynomial.bernoulli k).eval ((x + (a : ℚ)) / (m : ℚ)) -
        (Polynomial.bernoulli k).eval x) / (k : ℚ) =
      (m : ℚ) ^ k * (Polynomial.bernoulli k).eval ((x + (a : ℚ)) / (m : ℚ)) / (k : ℚ) -
        (Polynomial.bernoulli k).eval x / (k : ℚ) := by ring
  rw [hLHS_eq, sun_bernoulli_exact hq hm hk hmq a x]
  have hsplit_sum : ∀ j ∈ Finset.range q,
      (∑ n ∈ Finset.range k,
        ((k - 1).choose n : ℚ) *
          ((q : ℚ) ^ n * sunAlpha m n + sunGamma q ((a + (j : ℤ) * (m : ℤ)) / (q : ℤ)) n) *
          (x + (a : ℚ) + (j : ℚ) * (m : ℚ)) ^ (k - 1 - n)) =
      ((((a + (j : ℤ) * (m : ℤ)) / (q : ℤ) : ℤ) : ℚ) + (1 - (m : ℚ)) / 2) *
          (x + (a : ℚ) + (j : ℚ) * (m : ℚ)) ^ (k - 1) +
        ∑ n ∈ Finset.Ico 1 k,
          ((k - 1).choose n : ℚ) *
            ((q : ℚ) ^ n * sunAlpha m n + sunGamma q ((a + (j : ℤ) * (m : ℤ)) / (q : ℤ)) n) *
            (x + (a : ℚ) + (j : ℚ) * (m : ℚ)) ^ (k - 1 - n) := by
    intro j _
    conv_lhs =>
      rw [Finset.sum_range_eq_add_Ico _ hk]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, pow_zero, sunAlpha_zero,
      sunGamma_zero, Nat.sub_zero, add_comm ((1 - (m : ℚ)) / 2)]
  rw [Finset.sum_congr rfl hsplit_sum, Finset.sum_add_distrib]
  have htail0 : Rat.QModEq q
      (∑ j ∈ Finset.range q, ∑ n ∈ Finset.Ico 1 k,
        ((k - 1).choose n : ℚ) *
          ((q : ℚ) ^ n * sunAlpha m n + sunGamma q ((a + (j : ℤ) * (m : ℤ)) / (q : ℤ)) n) *
          (x + (a : ℚ) + (j : ℚ) * (m : ℚ)) ^ (k - 1 - n)) 0 := by
    rw [← Finset.sum_const_zero]
    refine Rat.QModEq.sum _ fun j _ ↦ ?_
    rw [← Finset.sum_const_zero]
    refine Rat.QModEq.sum _ fun n hn ↦ ?_
    rw [Finset.mem_Ico] at hn
    have hcoeff_alpha : Rat.QModEq q ((q : ℚ) ^ n * sunAlpha m n) 0 := by
      refine qModEq_of_forall_mem_primeFactors (by omega) fun p hp_mem ↦ ?_
      have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      have hv : 1 ≤ q.factorization p :=
        (hp.dvd_iff_one_le_factorization (by omega)).mp (Nat.dvd_of_mem_primeFactors hp_mem)
      have hpm : ¬ p ∣ m := fun h ↦
        hp.not_dvd_one (hmq.gcd_eq_one ▸ Nat.dvd_gcd h (Nat.dvd_of_mem_primeFactors hp_mem))
      exact qModEq_prime_pow_sunAlpha_term hp hv hn.1 hpm (Nat.ordProj_dvd q p)
    have hcoeff_gamma : Rat.QModEq q (sunGamma q ((a + (j : ℤ) * (m : ℤ)) / (q : ℤ)) n) 0 := by
      obtain ⟨z, hz⟩ := dvd_sunGamma_of_pos q ((a + (j : ℤ) * (m : ℤ)) / (q : ℤ)) hn.1
      rw [hz, ← Int.cast_natCast, ← Int.cast_mul, ← Int.cast_zero (R := ℚ), Rat.qModEq_intCast_iff]
      exact Int.modEq_zero_iff_dvd.mpr ⟨z, by ring⟩
    have hpref_int : Rat.IsModIntegral q (((k - 1).choose n : ℚ)) :=
      Rat.isModIntegral_natCast q _
    have hpow_int : Rat.IsModIntegral q ((x + (a : ℚ) + (j : ℚ) * (m : ℚ)) ^ (k - 1 - n)) :=
      ((hx.add (Rat.isModIntegral_intCast q a)).add
        ((Rat.isModIntegral_natCast q j).mul (Rat.isModIntegral_natCast q m))).pow _
    exact ((((hcoeff_alpha.add hcoeff_gamma).congr rfl (add_zero _)).mul_left hpref_int).mul_right
      hpow_int).congr rfl (by ring)
  exact ((Rat.QModEq.refl q _).add htail0).congr rfl (add_zero _)

/-! ### 3. Kummer's Congruence (`eq:30`) -/

/-- Existence of a primitive root modulo an odd prime $p$: there exists $2 \le g < p$ such that
$p \nmid g^k - 1$ whenever $(p - 1) \nmid k$. -/
theorem exists_primitiveRoot_zmod_prime {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    ∃ g : ℕ, 2 ≤ g ∧ g < p ∧ ∀ (k : ℕ), ¬ p - 1 ∣ k → ¬ p ∣ g ^ k - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨g₀, hg₀⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g₀ = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg₀, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, Nat.totient_prime hp]
  let g : ℕ := (g₀ : ZMod p).val
  have hg_lt : g < p := (g₀ : ZMod p).val_lt
  have hg_cast : (g : ZMod p) = (g₀ : ZMod p) := ZMod.natCast_zmod_val _
  have hg0 : g ≠ 0 := by
    intro h0
    have hval0 : (g₀ : ZMod p) = 0 := by rw [← hg_cast, h0, Nat.cast_zero]
    exact g₀.ne_zero hval0
  have hg1 : g ≠ 1 := by
    intro h1
    have hg₀1 : g₀ = 1 := Units.ext (by rw [← hg_cast, h1, Nat.cast_one, Units.val_one])
    rw [hg₀1, orderOf_one] at hord
    omega
  refine ⟨g, by omega, hg_lt, fun k hk hdiv ↦ ?_⟩
  have hge1 : 1 ≤ g ^ k := Nat.one_le_pow k g (by omega)
  have hz : (g : ZMod p) ^ k - 1 = 0 := by
    have hcast : ((g ^ k - 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hdiv
    simpa [Nat.cast_sub hge1] using hcast
  have hg₀_pow : g₀ ^ k = 1 := Units.ext (by
    rw [Units.val_pow_eq_pow_val, Units.val_one, ← hg_cast]
    exact sub_eq_zero.mp hz)
  exact hk (hord ▸ orderOf_dvd_of_pow_eq_one hg₀_pow)

private lemma bernoulli_div_modEq_int_shift {p l N : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hl : 1 ≤ l) (hN_even : Even N) (hNl : 2 ≤ N) (x : ℚ)
    (a : ℤ) (hxa : Rat.QModEq (p ^ l) x (a : ℚ)) :
    Rat.QModEq (p ^ l) ((Polynomial.bernoulli N).eval x / (N : ℚ))
      ((Polynomial.bernoulli N).eval (a : ℚ) / (N : ℚ)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hx_eq : x = (a : ℚ) + (x - (a : ℚ)) := by ring
  have hadd := Polynomial.aeval_bernoulli_add (R := ℚ) N (a : ℚ) (x - (a : ℚ))
  simp only [Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id, ← hx_eq] at hadd
  rw [hadd, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero,
    mul_one, add_comm]
  have hdiv : ((Polynomial.bernoulli N).eval (a : ℚ) +
        ∑ j ∈ Finset.range N,
          (N.choose j : ℚ) * (Polynomial.bernoulli j).eval (a : ℚ) * (x - (a : ℚ)) ^ (N - j)) /
        (N : ℚ) =
      (Polynomial.bernoulli N).eval (a : ℚ) / (N : ℚ) +
        ∑ j ∈ Finset.range N,
          ((N.choose j : ℚ) * (Polynomial.bernoulli j).eval (a : ℚ) *
            (x - (a : ℚ)) ^ (N - j)) / (N : ℚ) := by
    rw [add_div, Finset.sum_div]
  rw [hdiv]
  have htail : Rat.QModEq (p ^ l)
      (∑ j ∈ Finset.range N,
        ((N.choose j : ℚ) * (Polynomial.bernoulli j).eval (a : ℚ) *
          (x - (a : ℚ)) ^ (N - j)) / (N : ℚ)) 0 := by
    rw [← Finset.sum_const_zero]
    refine Rat.QModEq.sum _ fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    set d := N - j
    have hd1 : 1 ≤ d := by omega
    have hch : (N.choose j : ℚ) / (N : ℚ) = ((N - 1).choose j : ℚ) / (d : ℚ) := by
      have hnat : N.choose j * d = (N - 1).choose j * N := by
        have h1 := Nat.choose_mul_factorial_mul_factorial (show j ≤ N by omega)
        have h2 := Nat.choose_mul_factorial_mul_factorial (show j ≤ N - 1 by omega)
        have hN_fac : N.factorial = N * (N - 1).factorial :=
          (Nat.mul_factorial_pred (by omega)).symm
        have hd_fac : d.factorial = d * (d - 1).factorial :=
          (Nat.mul_factorial_pred (by omega)).symm
        have hsub : N - 1 - j = d - 1 := by omega
        have hm_pos : 0 < j.factorial * (d - 1).factorial * (d * N) := by positivity
        apply Nat.eq_of_mul_eq_mul_right hm_pos
        calc N.choose j * d * (j.factorial * (d - 1).factorial * (d * N))
            = (N.choose j * j.factorial * (d * (d - 1).factorial)) * (d * N) := by ring
          _ = (N * (N - 1).factorial) * (d * N) := by rw [← hd_fac, h1, hN_fac]
          _ = ((N - 1).choose j * j.factorial * (d - 1).factorial) * N * (d * N) := by
              rw [← hsub, h2]; ring
          _ = (N - 1).choose j * N * (j.factorial * (d - 1).factorial * (d * N)) := by ring
      have hQ : (N.choose j : ℚ) * (d : ℚ) = ((N - 1).choose j : ℚ) * (N : ℚ) := by
        exact_mod_cast hnat
      have hN0 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hN0, hd0]
      linarith
    have hrew : ((N.choose j : ℚ) * (Polynomial.bernoulli j).eval (a : ℚ) *
          (x - (a : ℚ)) ^ d) / (N : ℚ) =
        ((N - 1).choose j : ℚ) *
          ((Polynomial.bernoulli j).eval (a : ℚ) * (x - (a : ℚ)) ^ d / (d : ℚ)) := by
      calc ((N.choose j : ℚ) * (Polynomial.bernoulli j).eval (a : ℚ) * (x - (a : ℚ)) ^ d) / (N : ℚ)
          = ((N.choose j : ℚ) / (N : ℚ)) * ((Polynomial.bernoulli j).eval (a : ℚ) *
              (x - (a : ℚ)) ^ d) := by ring
        _ = (((N - 1).choose j : ℚ) / (d : ℚ)) * ((Polynomial.bernoulli j).eval (a : ℚ) *
              (x - (a : ℚ)) ^ d) := by rw [hch]
        _ = _ := by ring
    rw [hrew]
    have hch_int : Rat.IsModIntegral (p ^ l) (((N - 1).choose j : ℚ)) :=
      Rat.isModIntegral_natCast _ _
    suffices hcore : Rat.QModEq (p ^ l)
        ((Polynomial.bernoulli j).eval (a : ℚ) * (x - (a : ℚ)) ^ d / (d : ℚ)) 0 by
      exact (hcore.mul_left hch_int).congr rfl (mul_zero _)
    rcases eq_or_ne d 1 with hd_eq1 | hd2
    · have hj_odd : Odd j := by rcases hN_even with ⟨m, rfl⟩; exact ⟨m - 1, by omega⟩
      have hB_int : Rat.IsModIntegral (p ^ l) ((Polynomial.bernoulli j).eval (a : ℚ)) :=
        (isModIntegral_eval_bernoulli_intCast_of_odd hp hp2 hj_odd a).pow_right l
      rw [hd_eq1, Nat.cast_one, div_one, pow_one]
      exact (hxa.sub (Rat.QModEq.refl _ _)).congr rfl (sub_self _) |>.mul_left hB_int |>.congr
        rfl (mul_zero _)
    · have hd2_ge : 2 ≤ d := by omega
      rcases eq_or_ne (x - (a : ℚ)) 0 with hxa0 | hxa0
      · rw [hxa0, zero_pow (by omega), mul_zero, zero_div]
      rcases eq_or_ne ((Polynomial.bernoulli j).eval (a : ℚ)) 0 with hB0 | hB0
      · rw [hB0, zero_mul, zero_div]
      rw [Rat.qModEq_prime_pow_iff_padicValRat hl, sub_zero]
      right
      have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [padicValRat.div (mul_ne_zero hB0 (pow_ne_zero d hxa0)) hd0,
        padicValRat.mul hB0 (pow_ne_zero d hxa0), padicValRat.pow, padicValRat.of_nat]
      have hval_xa : (l : ℤ) ≤ padicValRat p (x - (a : ℚ)) := by
        have h := (Rat.qModEq_prime_pow_iff_padicValRat hl).mp hxa
        rcases h with h0 | hle
        · exact absurd (sub_eq_zero.mpr h0) hxa0
        · exact hle
      have hval_B : (-1 : ℤ) ≤ padicValRat p ((Polynomial.bernoulli j).eval (a : ℚ)) := by
        have hpB := isModIntegral_prime_mul_eval_bernoulli hp (Rat.isModIntegral_intCast p a) j
        have hmul_nonneg : 0 ≤ padicValRat p ((p : ℚ) * (Polynomial.bernoulli j).eval (a : ℚ)) := by
          rw [padicValRat_def]
          have hnot : ¬ p ∣ ((p : ℚ) * (Polynomial.bernoulli j).eval (a : ℚ)).den := fun h ↦
            hp.not_dvd_one (hpB.gcd_eq_one ▸ Nat.dvd_gcd h dvd_rfl)
          rw [multiplicity_eq_zero_of_not_dvd hnot, Nat.cast_zero, sub_zero]
          exact Int.natCast_nonneg _
        rw [padicValRat.mul (Nat.cast_ne_zero.mpr hp.ne_zero) hB0,
          padicValRat.self hp.one_lt] at hmul_nonneg
        omega
      have hval_d : (multiplicity p d : ℤ) ≤ (d : ℤ) - 2 := by
        rcases eq_or_ne (multiplicity p d) 0 with hv0 | hv0
        · rw [hv0]; omega
        have hpk : p ^ multiplicity p d ≤ d :=
          Nat.le_of_dvd (by omega)
            ((Nat.pow_dvd_iff_le_multiplicity hp.ne_one (by omega)).mpr le_rfl)
        have h3v : ∀ r : ℕ, r ≠ 0 → r + 2 ≤ 3 ^ r := by
          intro r
          induction r with
          | zero => omega
          | succ r ih =>
            intro _
            rcases eq_or_ne r 0 with rfl | hr0
            · norm_num
            · have ih' := ih hr0
              calc r + 1 + 2 ≤ 3 * (r + 2) := by omega
                _ ≤ 3 * 3 ^ r := Nat.mul_le_mul_left 3 ih'
                _ = 3 ^ (r + 1) := by rw [pow_succ']
        have hp3 : 3 ≤ p := by omega
        have hle3 : 3 ^ multiplicity p d ≤ p ^ multiplicity p d :=
          Nat.pow_le_pow_left hp3 (multiplicity p d)
        have hstep := h3v (multiplicity p d) hv0
        omega
      have hd_int : (2 : ℤ) ≤ d := by exact_mod_cast hd2_ge
      have hl_int : (1 : ℤ) ≤ l := by exact_mod_cast hl
      nlinarith
  exact ((Rat.QModEq.refl _ _).add htail).congr rfl (add_zero _)

private lemma bernoulli_div_zero_kummer_modEq {p l N N' : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hl : 1 ≤ l) (hNl : l < N) (hN'l : l < N') (hNN' : N ≡ N' [MOD (p ^ l).totient])
    (hNdvd : ¬ p - 1 ∣ N) (hN'dvd : ¬ p - 1 ∣ N') :
    Rat.QModEq (p ^ l) (bernoulli N / (N : ℚ)) (bernoulli N' / (N' : ℚ)) := by
  obtain ⟨g, hg2, hgp, hgn⟩ := exists_primitiveRoot_zmod_prime hp hp2
  have hgp_cop : g.Coprime p :=
    (hp.coprime_iff_not_dvd.mpr fun hd ↦ by have := Nat.le_of_dvd (by omega) hd; omega).symm
  have hgpl_cop : g.Coprime (p ^ l) := hgp_cop.pow_right l
  have hpl1 : 1 ≤ p ^ l := pow_pos hp.pos l
  have h2p : (2 : ℕ).Coprime (p ^ l) :=
    ((hp.coprime_iff_not_dvd.mpr fun hd ↦ by
      have := (Nat.dvd_prime Nat.prime_two).mp hd
      rcases this with h | h <;> simp_all).symm).pow_right l
  have hsunN := bernoulli_div_sub_modEq_sun hpl1 (by omega : 1 ≤ g) (by omega : 1 ≤ N)
    hgpl_cop 0 (Rat.isModIntegral_zero (p ^ l))
  have hsunN' := bernoulli_div_sub_modEq_sun hpl1 (by omega : 1 ≤ g) (by omega : 1 ≤ N')
    hgpl_cop 0 (Rat.isModIntegral_zero (p ^ l))
  simp only [zero_add, Int.cast_zero, zero_div, Polynomial.bernoulli_eval_zero] at hsunN hsunN'
  have hrewL : ∀ k : ℕ, ((g : ℚ) ^ k * bernoulli k - bernoulli k) / (k : ℚ) =
      ((g ^ k - 1 : ℕ) : ℚ) * (bernoulli k / (k : ℚ)) := fun k ↦ by
    have hge1 : 1 ≤ g ^ k := Nat.one_le_pow k g (by omega)
    rw [Nat.cast_sub hge1, Nat.cast_pow, Nat.cast_one]
    ring
  rw [hrewL N] at hsunN
  rw [hrewL N'] at hsunN'
  have hRHS_mod : Rat.QModEq (p ^ l)
      (∑ j ∈ Finset.range (p ^ l),
        (((((j : ℤ) * (g : ℤ)) / ((p ^ l : ℕ) : ℤ) : ℤ) : ℚ) + (1 - (g : ℚ)) / 2) *
          ((j : ℚ) * (g : ℚ)) ^ (N - 1))
      (∑ j ∈ Finset.range (p ^ l),
        (((((j : ℤ) * (g : ℤ)) / ((p ^ l : ℕ) : ℤ) : ℤ) : ℚ) + (1 - (g : ℚ)) / 2) *
          ((j : ℚ) * (g : ℚ)) ^ (N' - 1)) := by
    refine Rat.QModEq.sum _ fun j _ ↦ ?_
    have hcoef_int : Rat.IsModIntegral (p ^ l)
        (((((j : ℤ) * (g : ℤ)) / ((p ^ l : ℕ) : ℤ) : ℤ) : ℚ) + (1 - (g : ℚ)) / 2) := by
      refine (Rat.isModIntegral_intCast _ _).add ?_
      have hEq : (1 - (g : ℚ)) / 2 = ((1 - (g : ℤ) : ℤ) : ℚ) / (2 : ℚ) := by push_cast; rfl
      rw [hEq]
      exact (Rat.isModIntegral_intCast _ (1 - g)).div_natCast two_ne_zero h2p
    refine Rat.QModEq.mul_left hcoef_int ?_
    rw [← Nat.cast_mul, ← Nat.cast_pow, ← Nat.cast_pow]
    by_cases hpj : p ∣ j
    · have hp_jg : p ∣ j * g := dvd_mul_of_dvd_left hpj g
      have hpl_pow : ∀ k : ℕ, l ≤ k → p ^ l ∣ (j * g) ^ k := fun k hk ↦
        (Nat.pow_dvd_pow p hk).trans (pow_dvd_pow_of_dvd hp_jg k)
      have h1 : Rat.QModEq (p ^ l) (((j * g) ^ (N - 1) : ℕ) : ℚ) 0 := by
        rw [← Int.cast_natCast, ← Int.cast_zero (R := ℚ), Rat.qModEq_intCast_iff]
        exact_mod_cast (Int.modEq_zero_iff_dvd.mpr
          (Int.natCast_dvd_natCast.mpr (hpl_pow _ (by omega))))
      have h2 : Rat.QModEq (p ^ l) (((j * g) ^ (N' - 1) : ℕ) : ℚ) 0 := by
        rw [← Int.cast_natCast, ← Int.cast_zero (R := ℚ), Rat.qModEq_intCast_iff]
        exact_mod_cast (Int.modEq_zero_iff_dvd.mpr
          (Int.natCast_dvd_natCast.mpr (hpl_pow _ (by omega))))
      exact h1.trans h2.symm
    · have hjg_cop : (j * g).Coprime (p ^ l) :=
        ((hp.coprime_iff_not_dvd.mpr hpj).symm.pow_right l).mul_left hgpl_cop
      have hpow_nat : (j * g) ^ (N - 1) ≡ (j * g) ^ (N' - 1) [MOD p ^ l] := by
        have htot : (N - 1) ≡ (N' - 1) [MOD (p ^ l).totient] := by
          have h1 : N - 1 + 1 = N := by omega
          have h2 : N' - 1 + 1 = N' := by omega
          exact Nat.ModEq.add_right_cancel' 1 (by simpa [h1, h2] using hNN')
        have hle_diff : ∀ u v : ℕ, u ≤ v → u ≡ v [MOD (p ^ l).totient] →
            (j * g) ^ u ≡ (j * g) ^ v [MOD p ^ l] := fun u v huv hmod ↦ by
          obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' huv).mp hmod
          rw [show v = u + (p ^ l).totient * k by omega, pow_add, pow_mul]
          simpa [Nat.ModEq] using
            ((Nat.ModEq.refl ((j * g) ^ u)).mul ((Nat.ModEq.pow_totient hjg_cop).pow k)).symm
        rcases le_total (N - 1) (N' - 1) with hle | hle
        · exact hle_diff (N - 1) (N' - 1) hle htot
        · exact (hle_diff (N' - 1) (N - 1) hle htot.symm).symm
      have hq : Rat.QModEq (p ^ l) ((((j * g) ^ (N - 1) : ℕ) : ℤ) : ℚ)
          ((((j * g) ^ (N' - 1) : ℕ) : ℤ) : ℚ) :=
        Rat.qModEq_intCast_iff.mpr (by exact_mod_cast hpow_nat)
      simpa using hq
  have hRHS_int : ∀ k : ℕ, Rat.IsModIntegral (p ^ l)
      (∑ j ∈ Finset.range (p ^ l),
        (((((j : ℤ) * (g : ℤ)) / ((p ^ l : ℕ) : ℤ) : ℤ) : ℚ) + (1 - (g : ℚ)) / 2) *
          ((j : ℚ) * (g : ℚ)) ^ (k - 1)) := fun k ↦ by
    refine Rat.isModIntegral_sum _ _ fun j _ ↦ ?_
    refine ((Rat.isModIntegral_intCast _ _).add ?_).mul
      (((Rat.isModIntegral_natCast _ j).mul (Rat.isModIntegral_natCast _ g)).pow _)
    have hEq : (1 - (g : ℚ)) / 2 = ((1 - (g : ℤ) : ℤ) : ℚ) / (2 : ℚ) := by push_cast; rfl
    rw [hEq]
    exact (Rat.isModIntegral_intCast _ (1 - g)).div_natCast two_ne_zero h2p
  have hgN_ndvd : ¬ p ∣ g ^ N - 1 := hgn N hNdvd
  have hgN'_ndvd : ¬ p ∣ g ^ N' - 1 := hgn N' hN'dvd
  have hgN_cop : (g ^ N - 1).Coprime (p ^ l) :=
    (hp.coprime_iff_not_dvd.mpr hgN_ndvd).symm.pow_right l
  have hgN_ne : g ^ N - 1 ≠ 0 := fun h ↦ hgN_ndvd (h ▸ dvd_zero p)
  have hgN'_ne : g ^ N' - 1 ≠ 0 := fun h ↦ hgN'_ndvd (h ▸ dvd_zero p)
  have hgN_mod_gN' : Rat.QModEq (p ^ l) ((g ^ N - 1 : ℕ) : ℚ) ((g ^ N' - 1 : ℕ) : ℚ) := by
    have hle_diff : ∀ u v : ℕ, u ≤ v → u ≡ v [MOD (p ^ l).totient] →
        g ^ u ≡ g ^ v [MOD p ^ l] := fun u v huv hmod ↦ by
      obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' huv).mp hmod
      rw [show v = u + (p ^ l).totient * k by omega, pow_add, pow_mul]
      simpa [Nat.ModEq] using
        ((Nat.ModEq.refl (g ^ u)).mul ((Nat.ModEq.pow_totient hgpl_cop).pow k)).symm
    have hpow : g ^ N ≡ g ^ N' [MOD p ^ l] := by
      rcases le_total N N' with hle | hle
      · exact hle_diff N N' hle hNN'
      · exact (hle_diff N' N hle hNN'.symm).symm
    have hgeN : 1 ≤ g ^ N := Nat.one_le_pow N g (by omega)
    have hgeN' : 1 ≤ g ^ N' := Nat.one_le_pow N' g (by omega)
    have hsub_mod : (g ^ N - 1 : ℤ) ≡ (g ^ N' - 1 : ℤ) [ZMOD ((p ^ l : ℕ) : ℤ)] :=
      Int.ModEq.sub_right 1 (by exact_mod_cast hpow)
    have hq : Rat.QModEq (p ^ l) (((g ^ N - 1 : ℕ) : ℤ) : ℚ) (((g ^ N' - 1 : ℕ) : ℤ) : ℚ) := by
      rw [Rat.qModEq_intCast_iff, Nat.cast_sub hgeN, Nat.cast_sub hgeN']
      exact hsub_mod
    simpa using hq
  have hBN_int : Rat.IsModIntegral (p ^ l) (bernoulli N / (N : ℚ)) := by
    have hmul := hsunN.isModIntegral_left (hRHS_int N)
    have hinv : Rat.IsModIntegral (p ^ l) (((g ^ N - 1 : ℕ) : ℚ)⁻¹) :=
      ((Rat.isModIntegral_one (p ^ l)).div_natCast hgN_ne hgN_cop).congr (by simp [one_div])
    have hEq : bernoulli N / (N : ℚ) =
        (((g ^ N - 1 : ℕ) : ℚ)⁻¹) * (((g ^ N - 1 : ℕ) : ℚ) * (bernoulli N / (N : ℚ))) := by
      have hgN_Q : ((g ^ N - 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hgN_ne
      field_simp [hgN_Q]
    exact hEq ▸ hinv.mul hmul
  have hgN'_cop : (g ^ N' - 1).Coprime (p ^ l) :=
    (hp.coprime_iff_not_dvd.mpr hgN'_ndvd).symm.pow_right l
  have hBN'_int : Rat.IsModIntegral (p ^ l) (bernoulli N' / (N' : ℚ)) := by
    have hmul := hsunN'.isModIntegral_left (hRHS_int N')
    have hinv : Rat.IsModIntegral (p ^ l) (((g ^ N' - 1 : ℕ) : ℚ)⁻¹) :=
      ((Rat.isModIntegral_one (p ^ l)).div_natCast hgN'_ne hgN'_cop).congr (by simp [one_div])
    have hEq : bernoulli N' / (N' : ℚ) =
        (((g ^ N' - 1 : ℕ) : ℚ)⁻¹) * (((g ^ N' - 1 : ℕ) : ℚ) * (bernoulli N' / (N' : ℚ))) := by
      have hgN'_Q : ((g ^ N' - 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hgN'_ne
      field_simp [hgN'_Q]
    exact hEq ▸ hinv.mul hmul
  have hmul_eq : Rat.QModEq (p ^ l) (((g ^ N - 1 : ℕ) : ℚ) * (bernoulli N / (N : ℚ)))
      (((g ^ N - 1 : ℕ) : ℚ) * (bernoulli N' / (N' : ℚ))) := by
    refine hsunN.trans (hRHS_mod.trans (hsunN'.symm.trans ?_))
    exact hgN_mod_gN'.symm.mul_right hBN'_int
  have hinv : Rat.IsModIntegral (p ^ l) (((g ^ N - 1 : ℕ) : ℚ)⁻¹) :=
    ((Rat.isModIntegral_one (p ^ l)).div_natCast hgN_ne hgN_cop).congr (by simp [one_div])
  have hgN_Q : ((g ^ N - 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hgN_ne
  exact (hmul_eq.mul_left hinv).congr (by field_simp [hgN_Q]) (by field_simp [hgN_Q])

/-- Congruence of powers modulo $M$ when exponents agree modulo $\varphi(M)$. -/
theorem pow_modEq_of_modEq_totient {x M a b : ℕ} (hcop : x.Coprime M)
    (hab : a ≡ b [MOD M.totient]) : x ^ a ≡ x ^ b [MOD M] := by
  have hpow : ∀ u v : ℕ, u ≤ v → u ≡ v [MOD M.totient] → x ^ u ≡ x ^ v [MOD M] := by
    intro u v huv hmod
    obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' huv).mp hmod
    rw [show v = u + M.totient * k by omega, pow_add, pow_mul]
    simpa [Nat.ModEq] using
      ((Nat.ModEq.refl (x ^ u)).mul ((Nat.ModEq.pow_totient hcop).pow k)).symm
  rcases le_total a b with hle | hle
  · exact hpow a b hle hab
  · exact (hpow b a hle hab.symm).symm

/-- Kummer's congruence for Bernoulli polynomials (`eq:30`):
let $p$ be an odd prime, $l \ge 1$, and let $N, N' > l$ be even positive integers with
$N \equiv N' \pmod{\varphi(p^l)}$ and $(p - 1) \nmid N, N'$. Then for every $p$-integral rational
$x \in \mathbb{Q}$,
$$\frac{B_N(x)}{N} \equiv \frac{B_{N'}(x)}{N'} \pmod{p^l}.$$ -/
theorem bernoulli_div_kummer_modEq {p l N N' : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hl : 1 ≤ l)
    (hN_even : Even N) (hN'_even : Even N') (hNl : l < N) (hN'l : l < N')
    (hNN' : N ≡ N' [MOD (p ^ l).totient]) (hNdvd : ¬ p - 1 ∣ N) (hN'dvd : ¬ p - 1 ∣ N')
    {x : ℚ} (hx : Rat.IsModIntegral p x) :
    Rat.QModEq (p ^ l) ((Polynomial.bernoulli N).eval x / (N : ℚ))
      ((Polynomial.bernoulli N').eval x / (N' : ℚ)) := by
  have : NeZero (p ^ l) := ⟨pow_ne_zero l hp.ne_zero⟩
  let a : ℕ := (Rat.zmodOf (p ^ l) x).val
  have ha_mod : Rat.QModEq (p ^ l) x (a : ℚ) := by
    have hx_pl : Rat.IsModIntegral (p ^ l) x := hx.pow_right l
    rw [Rat.qModEq_iff_zmodOf_eq hx_pl (Rat.isModIntegral_natCast (p ^ l) a), Rat.zmodOf_natCast]
    exact (ZMod.natCast_zmod_val (Rat.zmodOf (p ^ l) x)).symm
  have hshN := bernoulli_div_modEq_int_shift hp hp2 hl hN_even (by omega) x a ha_mod
  have hshN' := bernoulli_div_modEq_int_shift hp hp2 hl hN'_even (by omega) x a ha_mod
  have hfaul : ∀ k : ℕ, 1 ≤ k →
      (Polynomial.bernoulli k).eval (a : ℚ) / (k : ℚ) - bernoulli k / (k : ℚ) =
        ∑ r ∈ Finset.range a, (r : ℚ) ^ (k - 1) := fun k hk1 ↦ by
    have hf := Polynomial.sum_range_add_pow (R := ℚ) a (k - 1) 0
    simp only [zero_add, add_zero, Polynomial.aeval_def, Algebra.algebraMap_self,
      Polynomial.eval₂_id, Polynomial.bernoulli_eval_zero, RingHom.id_apply] at hf
    have hk_eq : (k - 1 : ℕ) + 1 = k := by omega
    have hkQ : ((k - 1 : ℕ) : ℚ) + 1 = (k : ℚ) := by exact_mod_cast hk_eq
    rw [hk_eq, hkQ] at hf
    rw [hf]
    ring
  have hdiff_mod : Rat.QModEq (p ^ l)
      ((Polynomial.bernoulli N).eval (a : ℚ) / (N : ℚ) - bernoulli N / (N : ℚ))
      ((Polynomial.bernoulli N').eval (a : ℚ) / (N' : ℚ) - bernoulli N' / (N' : ℚ)) := by
    rw [hfaul N (by omega), hfaul N' (by omega)]
    refine Rat.QModEq.sum _ fun r _ ↦ ?_
    by_cases hpr : p ∣ r
    · have hpow : ∀ k : ℕ, l ≤ k → Rat.QModEq (p ^ l) ((r : ℚ) ^ k) 0 := fun k hk ↦ by
        rw [← Nat.cast_pow, ← Int.cast_natCast, ← Int.cast_zero (R := ℚ), Rat.qModEq_intCast_iff]
        exact_mod_cast (Int.modEq_zero_iff_dvd.mpr
          (Int.natCast_dvd_natCast.mpr ((Nat.pow_dvd_pow p hk).trans (pow_dvd_pow_of_dvd hpr k))))
      exact (hpow _ (by omega)).trans (hpow _ (by omega)).symm
    · have hrcop : r.Coprime (p ^ l) := (hp.coprime_iff_not_dvd.mpr hpr).symm.pow_right l
      have htot : N - 1 ≡ N' - 1 [MOD (p ^ l).totient] := by
        have h1 : N - 1 + 1 = N := by omega
        have h2 : N' - 1 + 1 = N' := by omega
        exact Nat.ModEq.add_right_cancel' 1 (by simpa [h1, h2] using hNN')
      have hq : Rat.QModEq (p ^ l) (((r ^ (N - 1) : ℕ) : ℤ) : ℚ)
          (((r ^ (N' - 1) : ℕ) : ℤ) : ℚ) :=
        Rat.qModEq_intCast_iff.mpr (by exact_mod_cast pow_modEq_of_modEq_totient hrcop htot)
      simpa [Nat.cast_pow] using hq
  have hzero := bernoulli_div_zero_kummer_modEq hp hp2 hl hNl hN'l hNN' hNdvd hN'dvd
  have hsum := hdiff_mod.add hzero
  have hlhs_eq : (Polynomial.bernoulli N).eval (a : ℚ) / (N : ℚ) - bernoulli N / (N : ℚ) +
      bernoulli N / (N : ℚ) = (Polynomial.bernoulli N).eval (a : ℚ) / (N : ℚ) := by ring
  have hrhs_eq : (Polynomial.bernoulli N').eval (a : ℚ) / (N' : ℚ) - bernoulli N' / (N' : ℚ) +
      bernoulli N' / (N' : ℚ) = (Polynomial.bernoulli N').eval (a : ℚ) / (N' : ℚ) := by ring
  exact hshN.trans ((hsum.congr hlhs_eq hrhs_eq).trans hshN'.symm)

/-! ### 4. Intended-Domain Non-Vacuity Witness -/

/-- Joint intended-domain witness verifying that Kummer's congruence applies to $p = 5$, $l = 1$,
$N = 6$, $N' = 2$, $x = 1 / 2$ (satisfying $4 \nmid 6, 2$ and $6 \equiv 2 \pmod 4$) with nontrivial
Bernoulli evaluations $B_6(1/2)/6 = -31 / 8064 \equiv -1/24 = B_2(1/2)/2 \pmod 5$. -/
theorem kummerSun_intended_domain_witness :
    Nat.Prime 5 ∧ 2 < 5 ∧ 1 ≤ 1 ∧ Even 6 ∧ Even 2 ∧ 1 < 6 ∧ 1 < 2 ∧
      6 ≡ 2 [MOD (5 ^ 1).totient] ∧ ¬ 5 - 1 ∣ 6 ∧ ¬ 5 - 1 ∣ 2 ∧
      Rat.IsModIntegral 5 (1 / 2 : ℚ) ∧
      Rat.QModEq (5 ^ 1) ((Polynomial.bernoulli 6).eval (1 / 2 : ℚ) / 6)
        ((Polynomial.bernoulli 2).eval (1 / 2 : ℚ) / 2) := by
  have hhalf : Rat.IsModIntegral 5 (1 / 2 : ℚ) := by
    simpa [one_div] using
      (Rat.isModIntegral_one 5).div_natCast (by decide : 2 ≠ 0) (by decide : (2 : ℕ).Coprime 5)
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_,
    by decide, by decide, hhalf, ?_⟩
  · rw [pow_one, Nat.totient_prime (by decide)]; decide
  · exact bernoulli_div_kummer_modEq (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by rw [pow_one, Nat.totient_prime (by decide)]; decide)
      (by decide) (by decide) hhalf

end Papers.arxiv_2607_11113
