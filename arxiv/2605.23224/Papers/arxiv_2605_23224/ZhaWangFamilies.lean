module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Namhun Koo, Soonhak Kwon, Minwoo Ko,
   Byunguk Kim, "On APN Exponents and the Differential and Boomerang Properties of Binomials in
   Characteristic 3", arXiv:2605.23224 (v1), https://arxiv.org/abs/2605.23224v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2605_23224.Defs
public import Papers.arxiv_2605_23224.ZhaWangSetup

import Mathlib.FieldTheory.Finite.Basic
import Papers.arxiv_2605_23224.ZhaWangAPN

/-!
# Explicit Zha–Wang APN Exponent Families and Linear Equivalences

This module formalizes the explicit APN exponent constructions, uniqueness, Frobenius symmetry,
divisibility families, and $n = 1$ boundary counterexamples from Section 3 of `arXiv:2605.23224v1`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2605_23224.isZhaWangExponent_zwEven`,
  `Papers.arxiv_2605_23224.isZhaWangExponent_three_mul_zwOdd`,
  `Papers.arxiv_2605_23224.isAPN_zwEven_of_mul_modEq_one`,
  `Papers.arxiv_2605_23224.isAPN_zwOdd_of_mul_modEq_one`: Proposition 3.3 (`ZW10_general_prop`).
* `Papers.arxiv_2605_23224.modEq_of_isZhaWangExponent`,
  `Papers.arxiv_2605_23224.exists_isZhaWangExponent`: Proposition 3.4 (`ZW10_unique_prop`).
* `Papers.arxiv_2605_23224.zw_symmetry_modEq_even`,
  `Papers.arxiv_2605_23224.zw_symmetry_modEq_odd`,
  `Papers.arxiv_2605_23224.pow_frobenius_eq_of_modEq`,
  `Papers.arxiv_2605_23224.zw_symmetry_pow_equiv_even`,
  `Papers.arxiv_2605_23224.zw_symmetry_pow_equiv_odd`: Remark 3.6 (`ZW10_symmetry_remark`).
* `Papers.arxiv_2605_23224.isAPN_of_dvd_add_one`,
  `Papers.arxiv_2605_23224.isAPN_of_dvd_sub_one`: Proposition 3.7 (`Our_general_prop`).
* `Papers.arxiv_2605_23224.isAPN_of_two_pow_dvd_add_one`,
  `Papers.arxiv_2605_23224.isAPN_of_two_pow_dvd_sub_one`: Corollaries 3.8 and 3.9
  (`Led12_corollary`, `New APN_corollary`).
* `Papers.arxiv_2605_23224.zw_remark_ell_eq_one`,
  `Papers.arxiv_2605_23224.zw_remark_m_eq_one`: Remark 3.10 (`New APN_corollary remark`).
* `Papers.arxiv_2605_23224.counterexample_n_eq_one_r_eq_zero`,
  `Papers.arxiv_2605_23224.counterexample_n_eq_one_r_eq_two`: boundary counterexamples at
  $n = 1$ over $\mathbb{F}_3$.

## Source correspondence

`OnAPNexponentsArxiv.tex` (`arXiv:2605.23224v1`):
* Sec 3, Prop 3.3 (`\label{ZW10_general_prop}`, `OnAPNexponentsArxiv.tex:695-739`).
* Sec 3, Prop 3.4 (`\label{ZW10_unique_prop}`, `OnAPNexponentsArxiv.tex:745-777`).
* Sec 3, Rem 3.6 (`\label{ZW10_symmetry_remark}`, `OnAPNexponentsArxiv.tex:789-809`).
* Sec 3, Prop 3.7 (`\label{Our_general_prop}`, `OnAPNexponentsArxiv.tex:815-842`).
* Sec 3, Cor 3.8–3.9 (`\label{Led12_corollary}`,
  `OnAPNexponentsArxiv.tex:847-874`).
* Sec 3, Rem 3.10 (`\label{New APN_corollary remark}`, `OnAPNexponentsArxiv.tex:876-890`).

## Formalization notes

For $n = 1$ ($\mathbb{F}_3$), `IsZhaWangExponent 1 1 0 (-1)` holds while $x^0 = 1$ has
differential uniformity $3$ (`counterexample_n_eq_one_r_eq_zero`), and
`IsZhaWangExponent 1 1 2 3` holds while $x^2$ is planar with $\delta = 1 \ne 2$
(`counterexample_n_eq_one_r_eq_two`). Thus Proposition 3.7(ii) and Corollaries 3.8–3.9 require
$3 \le n$ (in Proposition 3.7(i), $m \mid (n + 1)$, $(n + 1)/m$ even, and $m \ne 1$ already imply
$n \ge 3$).
-/

public section

namespace Papers.arxiv_2605_23224

open Finset FiniteField

section ConstructionsAndSymmetry

private lemma three_pow_mod_two (e : ℕ) : 3 ^ e % 2 = 1 := by rw [Nat.pow_mod]; norm_num
private lemma int_three_pow_mod_two (e : ℕ) : ((3 : ℤ) ^ e) % 2 = 1 :=
  mod_cast three_pow_mod_two e
private lemma three_pow_mod_four_of_odd {e : ℕ} (he : Odd e) : 3 ^ e % 4 = 3 := by
  rcases he with ⟨t, rfl⟩; rw [pow_add, pow_one, pow_mul, Nat.mul_mod, Nat.pow_mod]; norm_num
private lemma even_three_pow_sub_one (m : ℕ) : Even (3 ^ m - 1) :=
  Nat.even_iff.mpr (by have := three_pow_mod_two m; omega)
private lemma cast_three_pow_sub_one (e : ℕ) : ((3 ^ e - 1 : ℕ) : ℤ) = (3 : ℤ) ^ e - 1 := by
  rw [Nat.cast_sub (Nat.one_le_pow e 3 (by decide))]; push_cast; rfl

private lemma alt_geom_sum_int (a : ℤ) (u : ℕ) :
    (a + 1) * ∑ i ∈ range u, (-a) ^ i = 1 - (-a) ^ u := by
  induction u with | zero => simp | succ u ih => rw [sum_range_succ, mul_add, ih, pow_succ]; ring

private lemma geom_sum_int (a : ℤ) (t : ℕ) : (a - 1) * ∑ i ∈ range t, a ^ i = a ^ t - 1 := by
  induction t with | zero => simp | succ t ih => rw [sum_range_succ, mul_add, ih, pow_succ]; ring

private lemma sum_odd_pow_mod_two {a : ℤ} (ha : a % 2 = 1) (t : ℕ) :
    (∑ i ∈ range t, a ^ i) % 2 = (t : ℤ) % 2 := by
  have hpow : ∀ k : ℕ, (a ^ k) % 2 = 1 := fun k ↦ by
    induction k with | zero => simp | succ k ih => rw [pow_succ, Int.mul_emod, ih, ha]; decide
  induction t with | zero => simp | succ t ih =>
    rw [sum_range_succ, Nat.cast_succ, Int.add_emod, ih, hpow t]; omega

private lemma pos_right_of_mul_modEq_one {a b n : ℕ} (hn : 3 ≤ n) (hmod : a * b ≡ 1 [MOD n]) :
    1 ≤ b := by
  rcases Nat.eq_zero_or_pos b with rfl | h
  · rw [mul_zero, Nat.ModEq, Nat.zero_mod, Nat.one_mod_eq_one.mpr (by omega)] at hmod; omega
  · exact h

private lemma dvd_three_pow_mul_sub_one_of_even {m u : ℕ} (hu : Even u) :
    (3 ^ m + 1) ∣ (3 ^ (u * m) - 1) := by
  have hsum := alt_geom_sum_int ((3 : ℤ) ^ m) u
  rw [Even.neg_pow hu, ← pow_mul, mul_comm m u] at hsum
  refine Int.natCast_dvd_natCast.mp ?_
  rw [Nat.cast_add, cast_three_pow_sub_one, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  exact ⟨-(∑ i ∈ range u, (-((3 : ℤ) ^ m)) ^ i), by linear_combination hsum⟩

private lemma int_dvd_one_sub_three_pow_of_even {m u : ℕ} (hu : Even u) :
    (1 + (3 : ℤ) ^ m) ∣ (1 - (3 : ℤ) ^ (u * m)) := by
  have hsum := alt_geom_sum_int ((3 : ℤ) ^ m) u
  rw [Even.neg_pow hu, ← pow_mul, mul_comm m u] at hsum
  exact ⟨∑ i ∈ range u, (-((3 : ℤ) ^ m)) ^ i, by linear_combination -hsum⟩

private lemma one_sub_three_pow_ediv_eq_sum {m u : ℕ} (hu : Even u) :
    (1 - (3 : ℤ) ^ (u * m)) / (1 + (3 : ℤ) ^ m) = ∑ i ∈ range u, (-((3 : ℤ) ^ m)) ^ i := by
  have hsum := alt_geom_sum_int ((3 : ℤ) ^ m) u
  rw [Even.neg_pow hu, ← pow_mul, mul_comm m u] at hsum
  exact Int.ediv_eq_of_eq_mul_left (by positivity) (by linear_combination -hsum)

private lemma nat_div_three_pow_add_one_eq_neg_sum {m u : ℕ} (hu : Even u) :
    (((3 ^ (u * m) - 1) / (3 ^ m + 1) : ℕ) : ℤ) =
      -(∑ i ∈ range u, (-((3 : ℤ) ^ m)) ^ i) := by
  have hsum := alt_geom_sum_int ((3 : ℤ) ^ m) u
  rw [Even.neg_pow hu, ← pow_mul, mul_comm m u] at hsum
  have h1 := congrArg (Nat.cast (R := ℤ))
    (Nat.mul_div_cancel' (dvd_three_pow_mul_sub_one_of_even (m := m) hu))
  rw [Nat.cast_mul, Nat.cast_add, cast_three_pow_sub_one, Nat.cast_pow, Nat.cast_ofNat,
    Nat.cast_one] at h1
  exact mul_left_cancel₀ (by positivity : ((3 : ℤ) ^ m + 1) ≠ 0) (by linear_combination h1 + hsum)

private lemma even_div_three_pow_add_one {m u : ℕ} (hu : Even u) :
    Even ((3 ^ (u * m) - 1) / (3 ^ m + 1)) := by
  have hq := nat_div_three_pow_add_one_eq_neg_sum (m := m) hu
  have hmod : (∑ i ∈ range u, (-((3 : ℤ) ^ m)) ^ i) % 2 = 0 := by
    rw [sum_odd_pow_mod_two (by have := int_three_pow_mod_two m; omega) u]
    rcases hu with ⟨t, rfl⟩; push_cast; omega
  rw [Nat.even_iff]; omega

private lemma isZhaWangExponent_mod {m n r : ℕ} {k : ℤ} (hzw : IsZhaWangExponent m n r k) :
    ∃ k' : ℤ, IsZhaWangExponent m n (r % (3 ^ n - 1)) k' := by
  rcases (isZhaWangExponent_iff m n r k).mp hzw with ⟨heq, hr, hk, hcop⟩
  have hdivZ : ((3 : ℤ) ^ n - 1) * ((r / (3 ^ n - 1) : ℕ) : ℤ) +
      ((r % (3 ^ n - 1) : ℕ) : ℤ) = (r : ℤ) := by
    have h := congrArg (Nat.cast (R := ℤ)) (Nat.div_add_mod r (3 ^ n - 1))
    rwa [Nat.cast_add, Nat.cast_mul, cast_three_pow_sub_one] at h
  refine ⟨k - ((3 : ℤ) ^ m + 1) * ((r / (3 ^ n - 1) : ℕ) : ℤ),
    (isZhaWangExponent_iff _ _ _ _).mpr ⟨by linear_combination heq + ((3 : ℤ) ^ m + 1) * hdivZ,
      Nat.even_iff.mpr ((Nat.mod_mod_of_dvd r
        (even_iff_two_dvd.mp (even_three_pow_sub_one n))).trans (Nat.even_iff.mp hr)), ?_, hcop⟩⟩
  rcases hk with ⟨t, rfl⟩
  obtain ⟨a, ha⟩ := Int.dvd_of_emod_eq_zero (by have := int_three_pow_mod_two m; omega :
    ((3 : ℤ) ^ m + 1) % 2 = 0)
  exact ⟨t - a * ((r / (3 ^ n - 1) : ℕ) : ℤ), by rw [ha]; ring⟩

private lemma modEq_one_dvd_sub {a n : ℕ} (hn3 : 3 ≤ n) (ha : 1 ≤ a) (hmod : a ≡ 1 [MOD n]) :
    n ∣ (a - 1) := by
  have hm : a % n = 1 := by rwa [Nat.ModEq, Nat.one_mod_eq_one.mpr (by omega)] at hmod
  have h1 := Nat.div_add_mod a n; rw [hm] at h1; exact ⟨a / n, by omega⟩

private lemma odd_sub_of_even {n u : ℕ} (hu_le : u ≤ n) (hn : Odd n) (hu : Even u) :
    Odd (n - u) := by rcases hn with ⟨a, rfl⟩; rcases hu with ⟨b, rfl⟩; exact ⟨a - b, by omega⟩

private lemma even_sub_of_odd {n u : ℕ} (hu_le : u ≤ n) (hn : Odd n) (hu : Odd u) :
    Even (n - u) := by rcases hn with ⟨a, rfl⟩; rcases hu with ⟨b, rfl⟩; exact ⟨a - b, by omega⟩

private lemma odd_sum_three_pow_mod_two (n t : ℕ) (ht : Odd t) :
    (∑ i ∈ range t, ((3 : ℤ) ^ n) ^ i) % 2 = 1 := by
  have hs := sum_odd_pow_mod_two (int_three_pow_mod_two n) t
  rcases ht with ⟨j, hj⟩; rw [hs, hj]; push_cast; omega

/-- Even-$u$ Zha–Wang exponent characterization: when $n$ is odd, $1 \le u \le n - 1$ is even,
$u m \equiv 1 \pmod n$, and $\gcd(m, n) = 1$, then $(3^m + 1) \mid (3^{um} - 1)$ and
$r = (3^{um} - 1)/(3^m + 1)$ satisfies `IsZhaWangExponent m n r k` for some integer $k$. -/
theorem isZhaWangExponent_zwEven {m n u : ℕ} (hn : Odd n) (hu1 : 1 ≤ u) (hun : u ≤ n - 1)
    (hum : u * m ≡ 1 [MOD n]) (hcop : Nat.Coprime m n) (hueven : Even u) :
    (3 ^ m + 1) ∣ (3 ^ (u * m) - 1) ∧
    ∃ k : ℤ, IsZhaWangExponent m n ((3 ^ (u * m) - 1) / (3 ^ m + 1)) k := by
  have hn3 : 3 ≤ n := by rcases hn with ⟨j, rfl⟩; omega
  have hm1 := pos_right_of_mul_modEq_one hn3 hum
  have hdvd := dvd_three_pow_mul_sub_one_of_even (m := m) hueven
  refine ⟨hdvd, ?_⟩
  have hum1 : 1 ≤ u * m := Nat.mul_pos hu1 hm1
  set t : ℕ := (u * m - 1) / n
  have hnt : t * n + 1 = u * m := by
    have h1 : t * n = u * m - 1 := by
      dsimp only [t]; rw [mul_comm]
      exact Nat.mul_div_cancel' (modEq_one_dvd_sub hn3 hum1 hum)
    omega
  have htodd : Odd t := by
    rcases hueven with ⟨j, rfl⟩
    have htn : Odd (t * n) := Nat.odd_iff.mpr (by
      have : t * n + 1 = 2 * (j * m) := by rw [hnt]; ring
      omega)
    exact (Nat.odd_mul.mp htn).1
  set k : ℤ := 3 * ∑ i ∈ range t, ((3 : ℤ) ^ n) ^ i
  refine ⟨k, (isZhaWangExponent_iff _ _ _ _).mpr
    ⟨?_, even_div_three_pow_add_one hueven, ?_, hcop⟩⟩
  · have hmulZ := congrArg (Nat.cast (R := ℤ)) (Nat.mul_div_cancel' hdvd)
    rw [Nat.cast_mul, Nat.cast_add, cast_three_pow_sub_one, Nat.cast_pow, Nat.cast_ofNat,
      Nat.cast_one] at hmulZ
    have hgeom : ((3 : ℤ) ^ n - 1) * ∑ i ∈ range t, ((3 : ℤ) ^ n) ^ i =
        (3 : ℤ) ^ (t * n) - 1 := by
      have := geom_sum_int ((3 : ℤ) ^ n) t; rwa [← pow_mul, mul_comm n t] at this
    have hpow : (3 : ℤ) ^ (u * m) = 3 * (3 : ℤ) ^ (t * n) := by rw [← hnt, pow_succ, mul_comm]
    dsimp only [k]; linear_combination hmulZ + hpow - 3 * hgeom
  · have := odd_sum_three_pow_mod_two n t htodd
    exact ⟨3 * ((∑ i ∈ range t, ((3 : ℤ) ^ n) ^ i) / 2) + 1, by dsimp only [k]; omega⟩

/-- Odd-$u$ Zha–Wang exponent characterization: when $n$ is odd, $1 \le u \le n - 1$ is odd,
$u m \equiv 1 \pmod n$, and $\gcd(m, n) = 1$, then $(1 + 3^m) \mid (1 - 3^{(n - u)m})$ in
$\mathbb{Z}$, `0 < zwOddExponent m n u`, and `3 * zwOddExponent m n u` satisfies
`IsZhaWangExponent`. -/
theorem isZhaWangExponent_three_mul_zwOdd {m n u : ℕ} (hn : Odd n) (hu1 : 1 ≤ u) (hun : u ≤ n - 1)
    (hum : u * m ≡ 1 [MOD n]) (hcop : Nat.Coprime m n) (huodd : Odd u) :
    (1 + (3 : ℤ) ^ m) ∣ (1 - (3 : ℤ) ^ ((n - u) * m)) ∧
    0 < zwOddExponent m n u ∧
    ∃ k : ℤ, IsZhaWangExponent m n (3 * zwOddExponent m n u) k := by
  have hn3 : 3 ≤ n := by rcases hn with ⟨j, rfl⟩; omega
  have hm1 := pos_right_of_mul_modEq_one hn3 hum
  have hnu_even := even_sub_of_odd (by omega) hn huodd
  have hdvd := int_dvd_one_sub_three_pow_of_even (m := m) hnu_even
  set r_int : ℤ := (1 - (3 : ℤ) ^ ((n - u) * m)) / (1 + (3 : ℤ) ^ m)
  set M : ℤ := (3 : ℤ) ^ n - 1
  have hMpos : 0 < M := by
    have : (27 : ℤ) ≤ (3 : ℤ) ^ n := mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 3) hn3
    dsimp only [M]; omega
  have hr_eq : (zwOddExponent m n u : ℤ) = r_int.emod M := by
    rw [zwOddExponent_apply]; exact Int.toNat_of_nonneg (Int.emod_nonneg r_int hMpos.ne')
  have hr_int_even : r_int % 2 = 0 := by
    rw [show r_int = ∑ i ∈ range (n - u), (-((3 : ℤ) ^ m)) ^ i from
      one_sub_three_pow_ediv_eq_sum hnu_even,
      sum_odd_pow_mod_two (by have := int_three_pow_mod_two m; omega) (n - u)]
    rcases hnu_even with ⟨a, ha⟩; rw [ha]; push_cast; omega
  have hMeven : M % 2 = 0 := by have := int_three_pow_mod_two n; dsimp only [M]; omega
  set q : ℤ := r_int / M
  have hdiv : M * q + (zwOddExponent m n u : ℤ) = r_int := by
    rw [hr_eq]; exact Int.mul_ediv_add_emod r_int M
  have hr_even : Even (zwOddExponent m n u) := by
    have hMq : (M * q) % 2 = 0 := by rw [Int.mul_emod, hMeven]; simp
    have : (zwOddExponent m n u : ℤ) % 2 = 0 := by omega
    rw [Nat.even_iff]; omega
  have hum1 : 1 ≤ u * m := Nat.mul_pos hu1 hm1
  have hndvd_num : n ∣ ((n - u) * m + 1) := by
    obtain ⟨t, ht⟩ := modEq_one_dvd_sub hn3 hum1 hum
    have htm : t ≤ m := le_of_lt (Nat.lt_of_mul_lt_mul_left (show n * t < n * m by
      have := Nat.mul_lt_mul_of_pos_right (by omega : u < n) hm1; omega))
    have h1 : (n - u) * m + u * m = n * m := by rw [← add_mul, Nat.sub_add_cancel (by omega)]
    have h2 : n * (m - t) + n * t = n * m := by rw [← mul_add, Nat.sub_add_cancel htm]
    exact ⟨m - t, by omega⟩
  set t' : ℕ := ((n - u) * m + 1) / n
  have hnt' : t' * n = (n - u) * m + 1 := by
    have h := Nat.mul_div_cancel' hndvd_num; rwa [mul_comm] at h
  have ht'odd : Odd t' := by
    have h1 : Odd ((n - u) * m + 1) := by
      rcases hnu_even with ⟨a, ha⟩; exact ⟨a * m, by rw [ha]; ring⟩
    rw [← hnt'] at h1; exact (Nat.odd_mul.mp h1).1
  set k₀ : ℤ := ∑ i ∈ range t', ((3 : ℤ) ^ n) ^ i
  have hk₀_odd : Odd k₀ := ⟨k₀ / 2, by have := odd_sum_three_pow_mod_two n t' ht'odd; omega⟩
  have hzw3 : ∃ k : ℤ, IsZhaWangExponent m n (3 * zwOddExponent m n u) k := by
    refine ⟨-k₀ - 3 * ((3 : ℤ) ^ m + 1) * q, (isZhaWangExponent_iff _ _ _ _).mpr
      ⟨?_, Even.mul_left hr_even 3, ?_, hcop⟩⟩
    · have hmul : ((3 : ℤ) ^ m + 1) * r_int = 1 - (3 : ℤ) ^ ((n - u) * m) := by
        have := Int.mul_ediv_cancel' hdvd; linear_combination this
      have hgeom : M * k₀ = 3 * (3 : ℤ) ^ ((n - u) * m) - 1 := by
        have h := geom_sum_int ((3 : ℤ) ^ n) t'
        rw [← pow_mul, mul_comm n t', hnt', pow_succ, mul_comm _ (3 : ℤ)] at h
        simpa only [M, k₀] using h
      have hcast : ((3 : ℤ) ^ m + 1) * ((3 * zwOddExponent m n u : ℕ) : ℤ) - 2 =
          3 * ((3 : ℤ) ^ m + 1) * (r_int - M * q) - 2 := by
        rw [Nat.cast_mul, Nat.cast_ofNat, ← hdiv]; ring
      rw [hcast, show (-k₀ - 3 * ((3 : ℤ) ^ m + 1) * q) * ((3 : ℤ) ^ n - 1) =
        -(M * k₀) - 3 * ((3 : ℤ) ^ m + 1) * q * M by dsimp only [M]; ring, hgeom]
      linear_combination 3 * hmul
    · rcases hk₀_odd with ⟨j, hj⟩
      obtain ⟨a, ha⟩ := Int.dvd_of_emod_eq_zero (by have := int_three_pow_mod_two m; omega :
        ((3 : ℤ) ^ m + 1) % 2 = 0)
      exact ⟨-j - 1 - 3 * a * q, by rw [hj, ha]; ring⟩
  rcases hzw3 with ⟨k, hk⟩
  exact ⟨hdvd, by have := pos_of_isZhaWangExponent_of_three_le hn3 hk; omega, k, hk⟩

section PowerAPNInvariance

variable {F : Type*} [Field F] [Fintype F] [CharP F 3]

private lemma differentialCount_pow_three_mul (r : ℕ) (a b : F) :
    differentialCount (fun x : F ↦ x ^ r) a b =
      differentialCount (fun x : F ↦ x ^ (3 * r)) a (b ^ 3) := by
  classical
  rw [differentialCount_eq_card, differentialCount_eq_card]; congr 1; ext x
  simp only [mem_filter, mem_univ, true_and]
  have h3 : ((x + a) ^ r - x ^ r) ^ 3 = (x + a) ^ (3 * r) - x ^ (3 * r) := by
    rw [sub_pow_char, ← pow_mul, ← pow_mul, mul_comm r 3]
  exact ⟨fun h ↦ by rw [← h, h3], fun h ↦ sub_eq_zero.mp (eq_zero_of_pow_eq_zero
    (show ((x + a) ^ r - x ^ r - b) ^ 3 = 0 by rw [sub_pow_char, h3, h, sub_self]))⟩

private lemma isAPN_of_isAPN_pow_three_mul {r : ℕ}
    (h : IsAPN (fun x : F ↦ x ^ (3 * r))) : IsAPN (fun x : F ↦ x ^ r) := by
  have hsurj : Function.Surjective (fun y : F ↦ y ^ 3) := Finite.surjective_of_injective
    fun y₁ y₂ heq ↦ sub_eq_zero.mp (eq_zero_of_pow_eq_zero (by rw [sub_pow_char, heq, sub_self]))
  have hdu : differentialUniformity (fun x : F ↦ x ^ r) =
      differentialUniformity (fun x : F ↦ x ^ (3 * r)) := le_antisymm
    (differentialUniformity_le_iff.mpr fun a ha b ↦ by
      rw [differentialCount_pow_three_mul]; exact differentialCount_le_differentialUniformity ha)
    (differentialUniformity_le_iff.mpr fun a ha c ↦ by
      rcases hsurj c with ⟨b, rfl⟩; rw [← differentialCount_pow_three_mul]
      exact differentialCount_le_differentialUniformity ha)
  rw [isAPN_iff] at h ⊢; exact hdu.trans h

/-- Even-$u$ Zha–Wang APN power family: when $n$ is odd, $1 \le u \le n - 1$ is even,
$u m \equiv 1 \pmod n$, and $\gcd(m, n) = 1$, $x^{(3^{um} - 1)/(3^m + 1)}$ is APN on
$\mathbb{F}_{3^n}$. -/
theorem isAPN_zwEven_of_mul_modEq_one {m n u : ℕ} (hcard : Fintype.card F = 3 ^ n)
    (hn : Odd n) (hu1 : 1 ≤ u) (hun : u ≤ n - 1) (hum : u * m ≡ 1 [MOD n])
    (hcop : Nat.Coprime m n) (hueven : Even u) :
    IsAPN (fun x : F ↦ x ^ ((3 ^ (u * m) - 1) / (3 ^ m + 1))) := by
  have hn3 : 3 ≤ n := by rcases hn with ⟨j, rfl⟩; omega
  exact isAPN_of_isZhaWangExponent hcard hn3
    (isZhaWangExponent_zwEven hn hu1 hun hum hcop hueven).2.choose_spec

/-- Odd-$u$ Zha–Wang APN power family: when $n$ is odd, $1 \le u \le n - 1$ is odd,
$u m \equiv 1 \pmod n$, and $\gcd(m, n) = 1$, $x^{\mathrm{zwOddExponent}(m, n, u)}$ is APN on
$\mathbb{F}_{3^n}$. -/
theorem isAPN_zwOdd_of_mul_modEq_one {m n u : ℕ} (hcard : Fintype.card F = 3 ^ n)
    (hn : Odd n) (hu1 : 1 ≤ u) (hun : u ≤ n - 1) (hum : u * m ≡ 1 [MOD n])
    (hcop : Nat.Coprime m n) (huodd : Odd u) : IsAPN (fun x : F ↦ x ^ zwOddExponent m n u) := by
  have hn3 : 3 ≤ n := by rcases hn with ⟨j, rfl⟩; omega
  exact isAPN_of_isAPN_pow_three_mul (isAPN_of_isZhaWangExponent hcard hn3
    (isZhaWangExponent_three_mul_zwOdd hn hu1 hun hum hcop huodd).2.2.choose_spec)

end PowerAPNInvariance

/-- Uniqueness of Zha–Wang exponents modulo $3^n - 1$: for odd $n$ and $\gcd(m, n) = 1$, any two
exponents $r_1, r_2$ satisfying `IsZhaWangExponent` for the same $(m, n)$ are congruent modulo
$3^n - 1$. -/
theorem modEq_of_isZhaWangExponent {m n r₁ r₂ : ℕ} {k₁ k₂ : ℤ} (hn : Odd n)
    (hzw₁ : IsZhaWangExponent m n r₁ k₁) (hzw₂ : IsZhaWangExponent m n r₂ k₂) :
    r₁ ≡ r₂ [MOD 3 ^ n - 1] := by
  rcases (isZhaWangExponent_iff m n r₁ k₁).mp hzw₁ with ⟨heq₁, hr₁, _, hcop⟩
  rcases (isZhaWangExponent_iff m n r₂ k₂).mp hzw₂ with ⟨heq₂, hr₂, _, _⟩
  set A : ℕ := (3 ^ m + 1) / 2; set B : ℕ := (3 ^ n - 1) / 2
  have hA2 : ((3 : ℤ) ^ m + 1) = 2 * (A : ℤ) := by
    have := three_pow_mod_two m; exact_mod_cast (by dsimp only [A]; omega : 3 ^ m + 1 = 2 * A)
  have hB2 : ((3 : ℤ) ^ n - 1) = 2 * (B : ℤ) := by
    have h2 := congrArg (Nat.cast (R := ℤ))
      (by have := three_pow_mod_two n; dsimp only [B]; omega : 2 * B = 3 ^ n - 1)
    rw [Nat.cast_mul, Nat.cast_ofNat, cast_three_pow_sub_one] at h2; exact h2.symm
  have hAB : (A : ℤ) * ((r₂ : ℤ) - r₁) = (B : ℤ) * (k₂ - k₁) := by
    have : 2 * ((A : ℤ) * ((r₂ : ℤ) - r₁)) = 2 * ((B : ℤ) * (k₂ - k₁)) := by
      linear_combination heq₂ - heq₁ - ((r₂ : ℤ) - r₁) * hA2 + (k₂ - k₁) * hB2
    omega
  have hBdvd : (B : ℤ) ∣ ((r₂ : ℤ) - r₁) :=
    ((Nat.isCoprime_iff_coprime).mpr
      (coprime_three_pow_add_one_div_two hn hcop)).symm.dvd_of_dvd_mul_left ⟨k₂ - k₁, hAB⟩
  have h2dvd : (2 : ℤ) ∣ ((r₂ : ℤ) - r₁) := by
    rcases hr₁ with ⟨a, rfl⟩; rcases hr₂ with ⟨b, rfl⟩; exact ⟨(b : ℤ) - a, by push_cast; ring⟩
  have hcop2B : IsCoprime (2 : ℤ) (B : ℤ) :=
    (Nat.isCoprime_iff_coprime).mpr (Nat.prime_two.coprime_iff_not_dvd.mpr (by
      have := three_pow_mod_four_of_odd hn; have := Nat.one_le_pow n 3 (by decide)
      dsimp only [B]; omega))
  exact Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr
    (by rw [cast_three_pow_sub_one, hB2]; exact hcop2B.mul_dvd h2dvd hBdvd))

/-- Existence of a canonical even Zha–Wang exponent: for odd $n$ and $\gcd(m, n) = 1$, there
exists an even residue $r < 3^n - 1$ satisfying `IsZhaWangExponent m n r k`. -/
theorem exists_isZhaWangExponent {m n : ℕ} (hn : Odd n) (hcop : Nat.Coprime m n) :
    ∃ r < 3 ^ n - 1, Even r ∧ ∃ k : ℤ, IsZhaWangExponent m n r k := by
  rcases hn with ⟨j, rfl⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · exact ⟨0, by norm_num, Even.zero, -1, (isZhaWangExponent_iff _ _ _ _).mpr
      ⟨by norm_num, Even.zero, ⟨-1, by norm_num⟩, hcop⟩⟩
  · have hn3 : 3 ≤ 2 * j + 1 := by omega
    have hbez : (1 : ℤ) = (m : ℤ) * Nat.gcdA m (2 * j + 1) +
        ((2 * j + 1 : ℕ) : ℤ) * Nat.gcdB m (2 * j + 1) := by
      have := Nat.gcd_eq_gcd_ab m (2 * j + 1); rwa [hcop.gcd_eq_one, Nat.cast_one] at this
    set u : ℕ := ((Nat.gcdA m (2 * j + 1)) % ((2 * j + 1 : ℕ) : ℤ)).toNat
    have hu_cast : (u : ℤ) = (Nat.gcdA m (2 * j + 1)) % ((2 * j + 1 : ℕ) : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))
    have hu_lt : u < 2 * j + 1 := by
      have := Int.emod_lt_of_pos (Nat.gcdA m (2 * j + 1))
        (by positivity : (0 : ℤ) < ((2 * j + 1 : ℕ) : ℤ)); omega
    have hum : u * m ≡ 1 [MOD 2 * j + 1] := by
      rw [← Int.natCast_modEq_iff, Nat.cast_mul, Nat.cast_one, hu_cast]
      refine ((Int.mod_modEq (Nat.gcdA m (2 * j + 1)) _).mul_right (m : ℤ)).trans ?_
      rw [Int.modEq_iff_dvd]; exact ⟨Nat.gcdB m (2 * j + 1), by linear_combination hbez⟩
    have hu1 : 1 ≤ u := pos_right_of_mul_modEq_one hn3 (mul_comm u m ▸ hum)
    have hMpos : 0 < 3 ^ (2 * j + 1) - 1 := by
      have : 27 ≤ 3 ^ (2 * j + 1) := Nat.pow_le_pow_right (by decide : 1 ≤ 3) hn3; omega
    rcases Nat.even_or_odd u with hue | huo
    · obtain ⟨_, k, hk⟩ := isZhaWangExponent_zwEven ⟨j, rfl⟩ hu1 (by omega) hum hcop hue
      obtain ⟨k', hk'⟩ := isZhaWangExponent_mod hk
      exact ⟨_, Nat.mod_lt _ hMpos, ((isZhaWangExponent_iff _ _ _ _).mp hk').2.1, k', hk'⟩
    · obtain ⟨_, _, k, hk⟩ :=
        isZhaWangExponent_three_mul_zwOdd ⟨j, rfl⟩ hu1 (by omega) hum hcop huo
      obtain ⟨k', hk'⟩ := isZhaWangExponent_mod hk
      exact ⟨_, Nat.mod_lt _ hMpos, ((isZhaWangExponent_iff _ _ _ _).mp hk').2.1, k', hk'⟩

/-- Zha–Wang duality congruence (even-$u_1$ branch): for $m_1 + m_2 = n$,
$1 \le u_1 \le n - 1$ even, and $u_2 = n - u_1$, we have
$3^{m_1(u_1 - 1)} r_2 \equiv r_1 \pmod{3^n - 1}$. -/
theorem zw_symmetry_modEq_even {m₁ m₂ n u₁ : ℕ} (hm : m₁ + m₂ = n)
    (hu1 : 1 ≤ u₁) (hun : u₁ ≤ n - 1) (hueven : Even u₁) :
    (3 : ℤ) ^ (m₁ * (u₁ - 1)) * (zwOddExponent m₂ n (n - u₁) : ℤ) ≡
      ((3 ^ (u₁ * m₁) - 1) / (3 ^ m₁ + 1) : ℕ) [ZMOD (3 : ℤ) ^ n - 1] := by
  have hnu : n - (n - u₁) = u₁ := by omega
  set M : ℤ := (3 : ℤ) ^ n - 1
  have hMpos : 0 < M := by
    have hn3 : 3 ≤ n := by rcases hueven with ⟨a, rfl⟩; omega
    have : (27 : ℤ) ≤ (3 : ℤ) ^ n := mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 3) hn3
    dsimp only [M]; omega
  set r₂_int : ℤ := (1 - (3 : ℤ) ^ (u₁ * m₂)) / (1 + (3 : ℤ) ^ m₂)
  have hr₂_mod : (zwOddExponent m₂ n (n - u₁) : ℤ) ≡ r₂_int [ZMOD M] := by
    rw [zwOddExponent_apply, hnu, Int.modEq_iff_dvd]
    have hcast : ((r₂_int.emod M).toNat : ℤ) = r₂_int.emod M :=
      Int.toNat_of_nonneg (Int.emod_nonneg r₂_int hMpos.ne')
    have hdiv := Int.mul_ediv_add_emod r₂_int M
    exact ⟨r₂_int / M, by
      change r₂_int - ((r₂_int.emod M).toNat : ℤ) = M * (r₂_int / M)
      rw [hcast]; change r₂_int - r₂_int % M = M * (r₂_int / M); linarith⟩
  refine (hr₂_mod.mul_left _).trans ?_; dsimp only [r₂_int]
  rw [one_sub_three_pow_ediv_eq_sum hueven, nat_div_three_pow_add_one_eq_neg_sum (m := m₁) hueven,
    mul_sum, ← sum_neg_distrib]
  have h3n_mod : (3 : ℤ) ^ n ≡ 1 [ZMOD M] := Int.modEq_iff_dvd.mpr ⟨-1, by dsimp only [M]; ring⟩
  have hterm : ∀ i ∈ range u₁, (3 : ℤ) ^ (m₁ * (u₁ - 1)) * (-((3 : ℤ) ^ m₂)) ^ i ≡
      -((-((3 : ℤ) ^ m₁)) ^ (u₁ - 1 - i)) [ZMOD M] := fun i hi ↦ by
    have hi_lt := mem_range.mp hi
    have hsign : (-1 : ℤ) ^ i = -((-1 : ℤ) ^ (u₁ - 1 - i)) := by
      rcases hueven with ⟨a, ha⟩
      have hprod : (-1 : ℤ) ^ i * (-1 : ℤ) ^ (u₁ - 1 - i) = -1 := by
        rw [← pow_add]; exact Odd.neg_one_pow ⟨a - 1, by omega⟩
      rcases Nat.even_or_odd (u₁ - 1 - i) with h | h
      · rw [Even.neg_one_pow h, mul_one] at hprod; rw [hprod, Even.neg_one_pow h]
      · rw [Odd.neg_one_pow h, mul_neg_one] at hprod
        rw [Odd.neg_one_pow h]; linear_combination -hprod
    rw [show (-((3 : ℤ) ^ m₂)) = (-1) * (3 : ℤ) ^ m₂ by ring,
      show (-((3 : ℤ) ^ m₁)) = (-1) * (3 : ℤ) ^ m₁ by ring,
      mul_pow, mul_pow, ← pow_mul, ← pow_mul, hsign]
    have hexp : m₁ * (u₁ - 1) + m₂ * i = i * n + m₁ * (u₁ - 1 - i) := by
      have h1 : m₁ * (u₁ - 1 - i) + m₁ * i = m₁ * (u₁ - 1) := by
        rw [← mul_add, Nat.sub_add_cancel (by omega)]
      have h2 : i * m₁ + i * m₂ = i * n := by rw [← mul_add, hm]
      linarith
    have heqL : (3 : ℤ) ^ (m₁ * (u₁ - 1)) * (-(-1 : ℤ) ^ (u₁ - 1 - i) * (3 : ℤ) ^ (m₂ * i)) =
        -(-1 : ℤ) ^ (u₁ - 1 - i) * (((3 : ℤ) ^ n) ^ i * (3 : ℤ) ^ (m₁ * (u₁ - 1 - i))) := by
      rw [mul_left_comm, ← pow_add, hexp, pow_add, ← pow_mul, mul_comm n i]
    have heqR : -(-1 : ℤ) ^ (u₁ - 1 - i) * ((1 : ℤ) ^ i * (3 : ℤ) ^ (m₁ * (u₁ - 1 - i))) =
        -((-1 : ℤ) ^ (u₁ - 1 - i) * (3 : ℤ) ^ (m₁ * (u₁ - 1 - i))) := by
      rw [one_pow, one_mul]; ring
    rw [heqL, ← heqR]; exact ((h3n_mod.pow i).mul_right _).mul_left _
  classical
  have hadd : ∀ s : Finset ℕ, (∀ i ∈ s, (3 : ℤ) ^ (m₁ * (u₁ - 1)) * (-((3 : ℤ) ^ m₂)) ^ i ≡
      -((-((3 : ℤ) ^ m₁)) ^ (u₁ - 1 - i)) [ZMOD M]) →
      (∑ i ∈ s, (3 : ℤ) ^ (m₁ * (u₁ - 1)) * (-((3 : ℤ) ^ m₂)) ^ i) ≡
        ∑ i ∈ s, -((-((3 : ℤ) ^ m₁)) ^ (u₁ - 1 - i)) [ZMOD M] := fun s hs ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [sum_insert ha, sum_insert ha]
      exact (hs a (mem_insert_self a s)).add (ih fun i hi ↦ hs i (mem_insert_of_mem hi))
  simpa only [Finset.sum_range_reflect (fun i ↦ -((-((3 : ℤ) ^ m₁)) ^ i)) u₁] using
    hadd (range u₁) hterm

/-- Zha–Wang duality congruence (odd-$u_1$ branch): swapping $(m_1, u_1) \leftrightarrow
(m_2, u_2)$ gives $3^{m_2(u_2 - 1)} r_1 \equiv r_2 \pmod{3^n - 1}$. -/
theorem zw_symmetry_modEq_odd {m₁ m₂ n u₁ : ℕ} (hn : Odd n) (hm : m₁ + m₂ = n)
    (hun : u₁ ≤ n - 1) (huodd : Odd u₁) :
    (3 : ℤ) ^ (m₂ * (n - u₁ - 1)) * (zwOddExponent m₁ n u₁ : ℤ) ≡
      ((3 ^ ((n - u₁) * m₂) - 1) / (3 ^ m₂ + 1) : ℕ) [ZMOD (3 : ℤ) ^ n - 1] := by
  have hu1 : 1 ≤ u₁ := by rcases huodd with ⟨b, hb⟩; omega
  have h := zw_symmetry_modEq_even (by omega : m₂ + m₁ = n) (by omega) (by omega)
    (even_sub_of_odd (by omega) hn huodd)
  rwa [show n - (n - u₁) = u₁ by omega] at h

/-- Frobenius linear equivalence of power maps: if $3^e r_2 \equiv r_1 \pmod{3^n - 1}$ with
$r_1, r_2 > 0$, then $(x^{3^e})^{r_2} = x^{r_1}$ on $\mathbb{F}_{3^n}$. -/
theorem pow_frobenius_eq_of_modEq {F : Type*} [Field F] [Fintype F] {n e r₁ r₂ : ℕ}
    (hcard : Fintype.card F = 3 ^ n) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hmod : (3 : ℤ) ^ e * (r₂ : ℤ) ≡ (r₁ : ℤ) [ZMOD (3 : ℤ) ^ n - 1]) (x : F) :
    (x ^ (3 ^ e)) ^ r₂ = x ^ r₁ := by
  by_cases hx : x = 0
  · subst hx; rw [zero_pow (by positivity), zero_pow hr₂.ne', zero_pow hr₁.ne']
  · rw [← pow_mul, ← zpow_natCast, ← zpow_natCast]
    rcases Int.modEq_iff_dvd.mp hmod with ⟨q, hq⟩
    have hexp : (((3 ^ e * r₂ : ℕ) : ℤ)) =
        (r₁ : ℤ) + (-q) * ((Fintype.card F - 1 : ℕ) : ℤ) := by
      rw [hcard, cast_three_pow_sub_one]; push_cast; linear_combination -hq
    rw [hexp, zpow_add₀ hx, zpow_natCast, mul_comm (-q) _, zpow_mul, zpow_natCast,
      FiniteField.pow_card_sub_one_eq_one x hx, one_zpow, mul_one]

private lemma zw_dual_params {m₁ m₂ n u₁ : ℕ} (hn : Odd n) (hm : m₁ + m₂ = n)
    (hcop₁ : Nat.Coprime m₁ n) (hu1 : 1 ≤ u₁) (hun : u₁ ≤ n - 1) (hum₁ : u₁ * m₁ ≡ 1 [MOD n]) :
    Nat.Coprime m₂ n ∧ (n - u₁) * m₂ ≡ 1 [MOD n] ∧ 0 < m₁ ∧ 0 < m₂ := by
  have hn3 : 3 ≤ n := by rcases hn with ⟨j, rfl⟩; omega
  have hm1 := pos_right_of_mul_modEq_one hn3 hum₁
  have hcop₂ : Nat.Coprime m₂ n := by
    rw [← hm] at hcop₁ ⊢
    exact Nat.coprime_add_self_right.mpr
      (Nat.coprime_add_self_right.mp (add_comm m₁ m₂ ▸ hcop₁)).symm
  have hum₂ : (n - u₁) * m₂ ≡ 1 [MOD n] := by
    rw [← Int.natCast_modEq_iff]
    have h1 := Int.ModEq.eq (Int.natCast_modEq_iff.mpr hum₁)
    rw [Int.ModEq, Nat.cast_mul, Nat.cast_sub (by omega : u₁ ≤ n), Nat.cast_one]
    have hm₂ : (m₂ : ℤ) = (n : ℤ) - m₁ := by omega
    rw [hm₂, show ((n : ℤ) - u₁) * ((n : ℤ) - m₁) =
        (n : ℤ) * ((n : ℤ) - u₁ - m₁) + (u₁ : ℤ) * m₁ by ring, Int.mul_add_emod_self_left]
    exact_mod_cast h1
  exact ⟨hcop₂, hum₂, hm1, pos_right_of_mul_modEq_one hn3 hum₂⟩

/-- Power-map Frobenius equivalence in the even-$u_1$ Zha–Wang duality branch:
$(x^{3^{m_1(u_1 - 1)}})^{r_2} = x^{r_1}$ on $\mathbb{F}_{3^n}$. -/
theorem zw_symmetry_pow_equiv_even {F : Type*} [Field F] [Fintype F] {m₁ m₂ n u₁ : ℕ}
    (hcard : Fintype.card F = 3 ^ n) (hn : Odd n) (hm : m₁ + m₂ = n) (hcop₁ : Nat.Coprime m₁ n)
    (hu1 : 1 ≤ u₁) (hun : u₁ ≤ n - 1) (hum₁ : u₁ * m₁ ≡ 1 [MOD n]) (hueven : Even u₁) (x : F) :
    (x ^ (3 ^ (m₁ * (u₁ - 1)))) ^ (zwOddExponent m₂ n (n - u₁)) =
      x ^ ((3 ^ (u₁ * m₁) - 1) / (3 ^ m₁ + 1)) := by
  obtain ⟨hcop₂, hum₂, hm1_pos, _⟩ := zw_dual_params hn hm hcop₁ hu1 hun hum₁
  have hr₁_pos : 0 < (3 ^ (u₁ * m₁) - 1) / (3 ^ m₁ + 1) := by
    have : 2 * m₁ ≤ u₁ * m₁ := Nat.mul_le_mul_right m₁ (by rcases hueven with ⟨a, rfl⟩; omega)
    have h9 : (3 ^ m₁) ^ 2 ≤ 3 ^ (u₁ * m₁) := by
      rw [← pow_mul, mul_comm m₁ 2]; exact Nat.pow_le_pow_right (by decide) this
    have h3m := Nat.le_self_pow hm1_pos.ne' 3
    have hlt : 3 ^ m₁ + 2 ≤ 3 ^ (u₁ * m₁) := by nlinarith
    exact Nat.div_pos (by omega) (by positivity)
  have hr₂_pos := (isZhaWangExponent_three_mul_zwOdd hn (by omega) (by omega) hum₂ hcop₂
    (odd_sub_of_even (by omega) hn hueven)).2.1
  exact pow_frobenius_eq_of_modEq hcard hr₁_pos hr₂_pos
    (zw_symmetry_modEq_even hm hu1 hun hueven) x

/-- Power-map Frobenius equivalence in the odd-$u_1$ Zha–Wang duality branch:
$(x^{3^{m_2(u_2 - 1)}})^{r_1} = x^{r_2}$ on $\mathbb{F}_{3^n}$. -/
theorem zw_symmetry_pow_equiv_odd {F : Type*} [Field F] [Fintype F] {m₁ m₂ n u₁ : ℕ}
    (hcard : Fintype.card F = 3 ^ n) (hn : Odd n) (hm : m₁ + m₂ = n) (hcop₁ : Nat.Coprime m₁ n)
    (hu1 : 1 ≤ u₁) (hun : u₁ ≤ n - 1) (hum₁ : u₁ * m₁ ≡ 1 [MOD n]) (huodd : Odd u₁) (x : F) :
    (x ^ (3 ^ (m₂ * (n - u₁ - 1)))) ^ (zwOddExponent m₁ n u₁) =
      x ^ ((3 ^ ((n - u₁) * m₂) - 1) / (3 ^ m₂ + 1)) := by
  obtain ⟨hcop₂, hum₂, _, _⟩ := zw_dual_params hn hm hcop₁ hu1 hun hum₁
  have h := zw_symmetry_pow_equiv_even hcard hn (by omega : m₂ + m₁ = n) hcop₂
    (by omega : 1 ≤ n - u₁) (by omega : n - u₁ ≤ n - 1) hum₂
    (even_sub_of_odd (by omega) hn huodd) x
  rwa [show n - (n - u₁) = u₁ by omega] at h

/-- Divisibility APN family for $m \mid (n + 1)$: for odd $n$, if $m \mid (n + 1)$, $(n + 1)/m$ is
even, and $m \ne 1$, then $x^{(3^{n+1} - 1)/(3^m + 1)}$ is APN on $\mathbb{F}_{3^n}$. -/
theorem isAPN_of_dvd_add_one {F : Type*} [Field F] [Fintype F] [CharP F 3] {m n : ℕ}
    (hcard : Fintype.card F = 3 ^ n) (hn : Odd n) (hdvd : m ∣ n + 1)
    (heven : Even ((n + 1) / m)) (hm1 : m ≠ 1) :
    IsAPN (fun x : F ↦ x ^ ((3 ^ (n + 1) - 1) / (3 ^ m + 1))) := by
  have hm0 : m ≠ 0 := fun h ↦ by subst h; simp at hdvd
  set u : ℕ := (n + 1) / m; have hum_eq : u * m = n + 1 := Nat.div_mul_cancel hdvd
  have hu1 : 1 ≤ u := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hum_eq; omega
  have hu2 : 2 ≤ u := by rcases heven with ⟨a, ha⟩; change u = a + a at ha; omega
  have hun : u ≤ n - 1 := by have : u * 2 ≤ u * m := Nat.mul_le_mul_left u (by omega); omega
  have hcop : Nat.Coprime m n := Nat.coprime_iff_gcd_eq_one.mpr (Nat.dvd_one.mp
    ((Nat.dvd_add_right (Nat.gcd_dvd_right m n)).mp (hum_eq ▸
      dvd_mul_of_dvd_right (Nat.gcd_dvd_left m n) u)))
  simpa only [hum_eq] using isAPN_zwEven_of_mul_modEq_one hcard hn hu1 hun
    (by rw [hum_eq, Nat.ModEq, Nat.add_mod_left]) hcop heven

/-- Divisibility APN family for $m \mid (n - 1)$: for odd $n \ge 3$, if $m \mid (n - 1)$ and
$(n - 1)/m$ is even, then $x^r$ with $r \equiv (1 - 3^{n-1})/(1 + 3^m) \pmod{3^n - 1}$ is APN on
$\mathbb{F}_{3^n}$. -/
theorem isAPN_of_dvd_sub_one {F : Type*} [Field F] [Fintype F] [CharP F 3] {m n : ℕ}
    (hcard : Fintype.card F = 3 ^ n) (hn : Odd n) (hn3 : 3 ≤ n) (hdvd : m ∣ n - 1)
    (heven : Even ((n - 1) / m)) :
    IsAPN (fun x : F ↦
      x ^ ((((1 - (3 : ℤ) ^ (n - 1)) / (1 + (3 : ℤ) ^ m)).emod ((3 : ℤ) ^ n - 1)).toNat)) := by
  have hm0 : m ≠ 0 := fun h ↦ by subst h; have : n - 1 = 0 := zero_dvd_iff.mp hdvd; omega
  set u' : ℕ := (n - 1) / m; have hu'm_eq : u' * m = n - 1 := Nat.div_mul_cancel hdvd
  have hu'1 : 1 ≤ u' := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hu'm_eq; omega
  have hu'le : u' ≤ n - 1 := by
    have : u' * 1 ≤ u' * m := Nat.mul_le_mul_left u' (Nat.pos_of_ne_zero hm0); omega
  set u : ℕ := n - u'
  have hum : u * m ≡ 1 [MOD n] := by
    have h1 : u * m + u' * m = n * m := by rw [← add_mul, Nat.sub_add_cancel (by omega)]
    have h2 : n * (m - 1) + n * 1 = n * m := by rw [← mul_add, Nat.sub_add_cancel (by omega)]
    rw [show u * m = n * (m - 1) + 1 by omega, Nat.ModEq, Nat.mul_add_mod]
  have hcop : Nat.Coprime m n := Nat.coprime_iff_gcd_eq_one.mpr (Nat.dvd_one.mp
    ((Nat.dvd_add_right (hu'm_eq ▸ dvd_mul_of_dvd_right (Nat.gcd_dvd_left m n) u')).mp
      (by rw [Nat.sub_add_cancel (by omega)]; exact Nat.gcd_dvd_right m n)))
  simpa only [zwOddExponent_apply, show n - u = u' by omega, hu'm_eq] using
    isAPN_zwOdd_of_mul_modEq_one hcard hn (by omega) (by omega) hum hcop
      (odd_sub_of_even (by omega) hn heven)

/-- Dyadic APN family for $2^\ell \mid (n + 1)$: for $n \ge 3$ and $\ell \ge 1$ with
$2^\ell \mid (n + 1)$ and $m = (n + 1)/2^\ell$, $x^{(3^{n+1} - 1)/(3^m + 1)}$ is APN on
$\mathbb{F}_{3^n}$. -/
theorem isAPN_of_two_pow_dvd_add_one {F : Type*} [Field F] [Fintype F] [CharP F 3] {n ℓ m : ℕ}
    (hcard : Fintype.card F = 3 ^ n) (hn3 : 3 ≤ n) (hℓ : 1 ≤ ℓ) (hdvd : 2 ^ ℓ ∣ n + 1)
    (hm : m = (n + 1) / 2 ^ ℓ) :
    IsAPN (fun x : F ↦ x ^ ((3 ^ (n + 1) - 1) / (3 ^ m + 1))) := by
  have heven2ℓ : Even (2 ^ ℓ) := even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
  have hmul : 2 ^ ℓ * m = n + 1 := hm ▸ Nat.mul_div_cancel' hdvd
  have hn : Odd n := Nat.odd_iff.mpr (by
    have : 2 ∣ n + 1 := dvd_trans (even_iff_two_dvd.mp heven2ℓ) hdvd; omega)
  by_cases hm1 : m = 1
  · subst hm1
    have hn1e : Even (n + 1) := even_iff_two_dvd.mpr (by rcases hn with ⟨a, rfl⟩; omega)
    refine isAPN_of_isZhaWangExponent (m := 1) (k := 3) hcard hn3
      ((isZhaWangExponent_iff _ _ _ _).mpr ⟨?_,
        (by simpa [mul_one] using even_div_three_pow_add_one (m := 1) hn1e),
        ⟨1, by norm_num⟩, Nat.coprime_one_left n⟩)
    have hmulZ := congrArg (Nat.cast (R := ℤ)) (Nat.mul_div_cancel'
      (by simpa [mul_one] using dvd_three_pow_mul_sub_one_of_even (m := 1) hn1e :
        4 ∣ 3 ^ (n + 1) - 1))
    rw [Nat.cast_mul, cast_three_pow_sub_one] at hmulZ; push_cast at hmulZ ⊢
    linear_combination hmulZ
  · have hm0 : m ≠ 0 := fun h ↦ by rw [h, mul_zero] at hmul; omega
    exact isAPN_of_dvd_add_one hcard hn ⟨2 ^ ℓ, by rw [mul_comm, hmul]⟩
      (by rw [← hmul, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hm0)]; exact heven2ℓ) hm1

/-- Dyadic APN family for $2^\ell \mid (n - 1)$: for $n \ge 3$ and $\ell \ge 1$ with
$2^\ell \mid (n - 1)$ and $m = (n - 1)/2^\ell$, $x^r$ with
$r \equiv (1 - 3^{n-1})/(1 + 3^m) \pmod{3^n - 1}$ is APN on $\mathbb{F}_{3^n}$. -/
theorem isAPN_of_two_pow_dvd_sub_one {F : Type*} [Field F] [Fintype F] [CharP F 3] {n ℓ m : ℕ}
    (hcard : Fintype.card F = 3 ^ n) (hn3 : 3 ≤ n) (hℓ : 1 ≤ ℓ) (hdvd : 2 ^ ℓ ∣ n - 1)
    (hm : m = (n - 1) / 2 ^ ℓ) :
    IsAPN (fun x : F ↦
      x ^ ((((1 - (3 : ℤ) ^ (n - 1)) / (1 + (3 : ℤ) ^ m)).emod ((3 : ℤ) ^ n - 1)).toNat)) := by
  have heven2ℓ : Even (2 ^ ℓ) := even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
  have hmul : 2 ^ ℓ * m = n - 1 := hm ▸ Nat.mul_div_cancel' hdvd
  have hn : Odd n := Nat.odd_iff.mpr (by
    have : 2 ∣ n - 1 := dvd_trans (even_iff_two_dvd.mp heven2ℓ) hdvd; omega)
  have hm0 : m ≠ 0 := fun h ↦ by rw [h, mul_zero] at hmul; omega
  exact isAPN_of_dvd_sub_one hcard hn hn3 ⟨2 ^ ℓ, by rw [mul_comm, hmul]⟩
    (by rw [← hmul, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hm0)]; exact heven2ℓ)

/-- Simplification at $\ell = 1$ for odd $n$: $(3^{n+1} - 1)/(3^{(n+1)/2} + 1) = 3^{(n+1)/2} - 1$
and $(1 - 3^{n-1})/(1 + 3^{(n-1)/2}) = 1 - 3^{(n-1)/2} \equiv 3^{(n-1)/2}(3^{(n+1)/2} - 1)
\pmod{3^n - 1}$. -/
theorem zw_remark_ell_eq_one {n : ℕ} (hn : Odd n) :
    (3 ^ (n + 1) - 1) / (3 ^ ((n + 1) / 2) + 1) = 3 ^ ((n + 1) / 2) - 1 ∧
    (1 - (3 : ℤ) ^ (n - 1)) / (1 + (3 : ℤ) ^ ((n - 1) / 2)) = 1 - (3 : ℤ) ^ ((n - 1) / 2) ∧
    (1 - (3 : ℤ) ^ ((n - 1) / 2)) ≡
      (3 : ℤ) ^ ((n - 1) / 2) * ((3 : ℤ) ^ ((n + 1) / 2) - 1) [ZMOD (3 : ℤ) ^ n - 1] := by
  rcases hn with ⟨k, rfl⟩
  rw [show (2 * k + 1 + 1) / 2 = k + 1 by omega, show (2 * k + 1 - 1) / 2 = k by omega]
  refine ⟨Nat.div_eq_of_eq_mul_left (by positivity) ?_,
    Int.ediv_eq_of_eq_mul_left (by positivity) ?_, Int.modEq_iff_dvd.mpr ⟨1, ?_⟩⟩
  · have hpow : 3 ^ (2 * k + 1 + 1) = (3 ^ (k + 1)) ^ 2 := by
      rw [← pow_mul, show (k + 1) * 2 = 2 * k + 1 + 1 by ring]
    have h1 := Nat.one_le_pow (k + 1) 3 (by decide)
    have h2 := Nat.one_le_pow 2 (3 ^ (k + 1)) (by omega); rw [hpow]; zify [h1, h2]; ring
  · rw [show 2 * k + 1 - 1 = 2 * k by omega,
      show (3 : ℤ) ^ (2 * k) = ((3 : ℤ) ^ k) ^ 2 by rw [← pow_mul, mul_comm]]; ring
  · have hpow : (3 : ℤ) ^ k * (3 : ℤ) ^ (k + 1) = (3 : ℤ) ^ (2 * k + 1) := by
      rw [← pow_add, show k + (k + 1) = 2 * k + 1 by ring]
    linear_combination hpow

/-- Arithmetic identity at $m = 1$ for odd $n$:
$3 \cdot \frac{1 - 3^{n-1}}{1 + 3^1} + (3^n - 1) = \frac{3^{n+1} - 1}{4}$. -/
theorem zw_remark_m_eq_one {n : ℕ} (hn : Odd n) :
    3 * ((1 - (3 : ℤ) ^ (n - 1)) / (1 + (3 : ℤ) ^ 1)) + ((3 : ℤ) ^ n - 1) =
      ((3 : ℤ) ^ (n + 1) - 1) / 4 := by
  have h1dvd : (1 + (3 : ℤ) ^ 1) ∣ (1 - (3 : ℤ) ^ (n - 1)) := by
    simpa [mul_one] using int_dvd_one_sub_three_pow_of_even (m := 1)
      (by rcases hn with ⟨k, rfl⟩; exact ⟨k, by omega⟩)
  have h4dvd : (4 : ℤ) ∣ ((3 : ℤ) ^ (n + 1) - 1) := dvd_neg.mp (by
    simpa [neg_sub, mul_one] using int_dvd_one_sub_three_pow_of_even (m := 1) (u := n + 1)
      (by rcases hn with ⟨k, rfl⟩; exact ⟨k + 1, by omega⟩))
  refine mul_left_cancel₀ (by decide : (4 : ℤ) ≠ 0) ?_
  have hmul1 :
      (4 : ℤ) * ((1 - (3 : ℤ) ^ (n - 1)) / (1 + (3 : ℤ) ^ 1)) = 1 - (3 : ℤ) ^ (n - 1) := by
    have := Int.mul_ediv_cancel' h1dvd; norm_num at this ⊢; exact this
  have h3n : (3 : ℤ) ^ n = 3 * (3 : ℤ) ^ (n - 1) := by
    have : n - 1 + 1 = n := by rcases hn with ⟨k, rfl⟩; omega
    conv_lhs => rw [← this, pow_succ, mul_comm]
  rw [Int.mul_ediv_cancel' h4dvd,
    show (3 : ℤ) ^ (n + 1) = 3 * (3 : ℤ) ^ n by rw [pow_succ, mul_comm]]
  linear_combination 3 * hmul1 + h3n

/-- Boundary counterexample at $n = 1, r = 0$: `IsZhaWangExponent 1 1 0 (-1)` holds, yet
$x \mapsto x^0$ is not APN on $\mathbb{F}_3$. -/
theorem counterexample_n_eq_one_r_eq_zero :
    IsZhaWangExponent 1 1 0 (-1) ∧ ¬ IsAPN (fun x : ZMod 3 ↦ x ^ 0) := by
  refine ⟨(isZhaWangExponent_iff _ _ _ _).mpr
      ⟨by norm_num, Even.zero, ⟨-1, by norm_num⟩, Nat.coprime_one_right 1⟩, fun hapn ↦ ?_⟩
  have hle : differentialCount (fun x : ZMod 3 ↦ x ^ 0) 1 0 ≤ 2 :=
    (differentialUniformity_le_iff.mp (le_of_eq ((isAPN_iff _).mp hapn))) 1 one_ne_zero 0
  have h3 : differentialCount (fun x : ZMod 3 ↦ x ^ 0) 1 0 = 3 := by
    rw [differentialCount_eq_card]; decide
  omega

/-- Boundary counterexample at $n = 1, r = 2$: `IsZhaWangExponent 1 1 2 3` holds, yet
$x \mapsto x^2$ is planar ($\delta = 1 \ne 2$), hence not APN on $\mathbb{F}_3$. -/
theorem counterexample_n_eq_one_r_eq_two :
    IsZhaWangExponent 1 1 2 3 ∧ ¬ IsAPN (fun x : ZMod 3 ↦ x ^ 2) := by
  refine ⟨(isZhaWangExponent_iff _ _ _ _).mpr
      ⟨by norm_num, ⟨1, rfl⟩, ⟨1, by norm_num⟩, Nat.coprime_one_right 1⟩, fun hapn ↦ ?_⟩
  have hle1 : differentialUniformity (fun x : ZMod 3 ↦ x ^ 2) ≤ 1 := by
    rw [differentialUniformity_le_iff]; intro a ha b; rw [differentialCount_eq_card]
    fin_cases a
    · exact absurd rfl ha
    · fin_cases b <;> decide
    · fin_cases b <;> decide
  rw [isAPN_iff] at hapn; omega

end ConstructionsAndSymmetry

end Papers.arxiv_2605_23224
