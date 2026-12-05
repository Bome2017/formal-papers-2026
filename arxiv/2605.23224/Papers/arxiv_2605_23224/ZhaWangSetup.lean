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

public import Papers.arxiv_2605_23224.Defs

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Setup and Reduction Helpers for Zha–Wang Exponents in Characteristic 3

This module provides the core definitions, arithmetic invariants, and finite-field reduction
identities for Zha–Wang exponents from Section 3 of `arXiv:2605.23224v1` under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2605_23224.IsZhaWangExponent`, `Papers.arxiv_2605_23224.zwOddExponent`:
  standing Zha–Wang exponent relation $(3^m + 1) r - 2 = k(3^n - 1)$ and the canonical positive
  modulo-$(3^n - 1)$ residue for the odd-$u$ branch.
* `Papers.arxiv_2605_23224.odd_of_isZhaWangExponent`,
  `Papers.arxiv_2605_23224.gcd_dvd_two_of_isZhaWangExponent`,
  `Papers.arxiv_2605_23224.gcd_eq_two_of_isZhaWangExponent`,
  `Papers.arxiv_2605_23224.pos_of_isZhaWangExponent_of_three_le`,
  `Papers.arxiv_2605_23224.coprime_three_pow_add_one_div_two`,
  `Papers.arxiv_2605_23224.gcd_three_pow_add_one_eq_two`: arithmetic consequences of the
  standing Zha–Wang relation.
* `Papers.arxiv_2605_23224.mem_bot_iff_eq_zero_or_one_or_neg_one`,
  `Papers.arxiv_2605_23224.pow_eq_one_iff_sq_eq_one_of_gcd_eq_two`,
  `Papers.arxiv_2605_23224.exists_pow_eq_iff_quadraticChar_eq_one`,
  `Papers.arxiv_2605_23224.eq_or_eq_neg_of_pow_eq`,
  `Papers.arxiv_2605_23224.pow_half_mul_three_pow_add_one`,
  `Papers.arxiv_2605_23224.zw_pow_recover`,
  `Papers.arxiv_2605_23224.same_sign_quad_iff`,
  `Papers.arxiv_2605_23224.opp_sign_quad_iff`,
  `Papers.arxiv_2605_23224.vieta_quad_factor`,
  `Papers.arxiv_2605_23224.zw_sol_analysis`: finite-field quadratic-character exponent,
  root extraction, and differential equation reduction identities over $\mathbb{F}_{3^n}$.

## Source correspondence

`OnAPNexponentsArxiv.tex` (`arXiv:2605.23224v1`):
* Sec 3, Eq. `\eqref{ZW10 assumption}` (`OnAPNexponentsArxiv.tex:650-652`): `IsZhaWangExponent`.
* Sec 3, Thm 3.1 (`\label{ZW10_theorem}`, `OnAPNexponentsArxiv.tex:648-662`):
  `pow_half_mul_three_pow_add_one`, `zw_sol_analysis`.
* Sec 3, Prop 3.3(ii) (`\label{ZW10_general_prop}`, `OnAPNexponentsArxiv.tex:691-708`):
  `odd_of_isZhaWangExponent`, `zwOddExponent`.
* Sec 3, Prop 3.4 (`\label{ZW10_unique_prop}`, `OnAPNexponentsArxiv.tex:750-763`):
  `coprime_three_pow_add_one_div_two`.

## Formalization notes

See `Papers/arxiv_2605_23224/ZhaWangAPN.lean`, `Papers/arxiv_2605_23224/ZhaWangFamilies.lean`,
and `Papers/arxiv_2605_23224/README.md` (`## Formalization Notes`) for the $n = 1$ ($\mathbb{F}_3$)
boundary cases.
-/

public section

namespace Papers.arxiv_2605_23224

open Finset FiniteField

/-! ### Standing definitions -/

/-- Standing Zha–Wang exponent condition
$(3^m + 1) r - 2 = k (3^n - 1)$ with $r$ even, $k$ odd, and $\gcd(m, n) = 1$. -/
def IsZhaWangExponent (m n r : ℕ) (k : ℤ) : Prop :=
  ((3 : ℤ) ^ m + 1) * (r : ℤ) - 2 = k * ((3 : ℤ) ^ n - 1) ∧
    Even r ∧ Odd k ∧ Nat.Coprime m n

/-- Definitional unfolding of `IsZhaWangExponent`. -/
theorem isZhaWangExponent_def (m n r : ℕ) (k : ℤ) :
    IsZhaWangExponent m n r k ↔
      ((3 : ℤ) ^ m + 1) * (r : ℤ) - 2 = k * ((3 : ℤ) ^ n - 1) ∧
        Even r ∧ Odd k ∧ Nat.Coprime m n := by
  rfl

@[simp, grind =]
theorem isZhaWangExponent_iff (m n r : ℕ) (k : ℤ) :
    IsZhaWangExponent m n r k ↔
      ((3 : ℤ) ^ m + 1) * (r : ℤ) - 2 = k * ((3 : ℤ) ^ n - 1) ∧
        Even r ∧ Odd k ∧ Nat.Coprime m n := by
  rfl

/-- Canonical positive modulo-$(3^n - 1)$ residue representing the odd-$u$ Zha–Wang exponent
$\frac{1 - 3^{(n - u)m}}{1 + 3^m} \pmod{3^n - 1}$. -/
def zwOddExponent (m n u : ℕ) : ℕ :=
  (((1 - (3 : ℤ) ^ ((n - u) * m)) / (1 + (3 : ℤ) ^ m)).emod ((3 : ℤ) ^ n - 1)).toNat

/-- Definitional unfolding of `zwOddExponent`. -/
theorem zwOddExponent_def (m n u : ℕ) :
    zwOddExponent m n u =
      (((1 - (3 : ℤ) ^ ((n - u) * m)) / (1 + (3 : ℤ) ^ m)).emod ((3 : ℤ) ^ n - 1)).toNat := by
  rfl

@[simp, grind =]
theorem zwOddExponent_apply (m n u : ℕ) :
    zwOddExponent m n u =
      (((1 - (3 : ℤ) ^ ((n - u) * m)) / (1 + (3 : ℤ) ^ m)).emod ((3 : ℤ) ^ n - 1)).toNat := by
  rfl

section ArithmeticHelpers

private lemma three_pow_mod_two (e : ℕ) : 3 ^ e % 2 = 1 := by rw [Nat.pow_mod]; norm_num
private lemma int_three_pow_mod_two (e : ℕ) : ((3 : ℤ) ^ e) % 2 = 1 :=
  mod_cast three_pow_mod_two e
private lemma three_pow_mod_four_of_odd {e : ℕ} (he : Odd e) : 3 ^ e % 4 = 3 := by
  rcases he with ⟨t, rfl⟩; rw [pow_add, pow_one, pow_mul, Nat.mul_mod, Nat.pow_mod]; norm_num
private lemma even_three_pow_sub_one (m : ℕ) : Even (3 ^ m - 1) :=
  Nat.even_iff.mpr (by have := three_pow_mod_two m; omega)
private lemma cast_three_pow_sub_one (e : ℕ) : ((3 ^ e - 1 : ℕ) : ℤ) = (3 : ℤ) ^ e - 1 := by
  rw [Nat.cast_sub (Nat.one_le_pow e 3 (by decide))]; push_cast; rfl

/-- Any dimension $n$ admitting a Zha–Wang exponent must be odd. -/
theorem odd_of_isZhaWangExponent {m n r : ℕ} {k : ℤ}
    (hzw : IsZhaWangExponent m n r k) : Odd n := by
  rcases (isZhaWangExponent_iff m n r k).mp hzw with ⟨heq, ⟨s, rfl⟩, _, _⟩; by_contra hnot
  obtain ⟨t, rfl⟩ := Nat.not_odd_iff_even.mp hnot
  have h3n : ((3 : ℤ) ^ (t + t)) % 4 = 1 := mod_cast show 3 ^ (t + t) % 4 = 1 by
    rw [← two_mul, pow_mul, Nat.pow_mod]; norm_num
  obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero (by have := int_three_pow_mod_two m; omega :
    ((3 : ℤ) ^ m + 1) % 2 = 0)
  have hrhs := Int.emod_eq_zero_of_dvd (dvd_mul_of_dvd_right
    (Int.dvd_of_emod_eq_zero (by omega : ((3 : ℤ) ^ (t + t) - 1) % 4 = 0)) k)
  rw [← heq, hq, show 2 * q * ((s + s : ℕ) : ℤ) - 2 = 4 * (q * s) - 2 by push_cast; ring] at hrhs
  omega

/-- If `IsZhaWangExponent m n r k` holds, then $\gcd(r, 3^n - 1) \mid 2$. -/
theorem gcd_dvd_two_of_isZhaWangExponent {m n r : ℕ} {k : ℤ}
    (hzw : IsZhaWangExponent m n r k) : Nat.gcd r (3 ^ n - 1) ∣ 2 := by
  rcases (isZhaWangExponent_iff m n r k).mp hzw with ⟨heq, _, _, _⟩
  refine Int.natCast_dvd_natCast.mp ?_
  rw [Nat.cast_ofNat, show (2 : ℤ) = ((3 : ℤ) ^ m + 1) * r - k * ((3 : ℤ) ^ n - 1) by omega]
  exact dvd_sub (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)) _)
    (dvd_mul_of_dvd_right (cast_three_pow_sub_one n ▸
      Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)) _)

/-- Every Zha–Wang exponent satisfies $\gcd(r, 3^n - 1) = 2$. -/
theorem gcd_eq_two_of_isZhaWangExponent {m n r : ℕ} {k : ℤ}
    (hzw : IsZhaWangExponent m n r k) : Nat.gcd r (3 ^ n - 1) = 2 :=
  Nat.dvd_antisymm (gcd_dvd_two_of_isZhaWangExponent hzw) (Nat.dvd_gcd
    (even_iff_two_dvd.mp ((isZhaWangExponent_iff m n r k).mp hzw).2.1)
    (even_iff_two_dvd.mp (even_three_pow_sub_one n)))

/-- When $n \ge 3$ and `IsZhaWangExponent m n r k` holds, $r$ is strictly positive. -/
theorem pos_of_isZhaWangExponent_of_three_le {m n r : ℕ} {k : ℤ} (hn : 3 ≤ n)
    (hzw : IsZhaWangExponent m n r k) : 0 < r := by
  rcases Nat.eq_zero_or_pos r with rfl | hrpos
  · rcases (isZhaWangExponent_iff m n 0 k).mp hzw with ⟨heq, _, _, _⟩
    have : (27 : ℤ) ≤ (3 : ℤ) ^ n := mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 3) hn
    have hle : (3 : ℤ) ^ n - 1 ≤ 2 :=
      Int.le_of_dvd (by decide) (dvd_neg.mp ⟨k, by linear_combination heq⟩)
    omega
  · exact hrpos

/-- When $n$ is odd and $\gcd(m, n) = 1$, $\gcd((3^m + 1)/2, (3^n - 1)/2) = 1$. -/
theorem coprime_three_pow_add_one_div_two {m n : ℕ} (hn : Odd n) (hcop : Nat.Coprime m n) :
    Nat.Coprime ((3 ^ m + 1) / 2) ((3 ^ n - 1) / 2) := by
  rw [Nat.coprime_iff_gcd_eq_one]; by_contra hne
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
  have hpdA := dvd_trans hpdvd (Nat.gcd_dvd_left _ _)
  have hpdB := dvd_trans hpdvd (Nat.gcd_dvd_right _ _)
  have hpne2 : p ≠ 2 := fun h ↦ by
    have := three_pow_mod_four_of_odd hn; have := Nat.one_le_pow n 3 (by decide)
    have h2 : 2 ∣ (3 ^ n - 1) / 2 := h ▸ hpdB; omega
  have hpd3m1 : p ∣ 3 ^ m + 1 := dvd_trans hpdA ⟨2, by have := three_pow_mod_two m; omega⟩
  have hpd3n1 : p ∣ 3 ^ n - 1 := dvd_trans hpdB ⟨2, by have := three_pow_mod_two n; omega⟩
  have : Fact p.Prime := ⟨hp⟩
  have hpne3 : p ≠ 3 := fun h ↦ by
    subst h; rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · norm_num at hpd3m1
    · have := (Nat.dvd_add_right (dvd_pow_self 3 hmpos.ne')).mp hpd3m1; omega
  have h3z : (3 : ZMod p) ≠ 0 := fun h0 ↦
    ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp ((ZMod.natCast_eq_zero_iff 3 p).mp h0)).elim
      hp.ne_one hpne3
  let u : (ZMod p)ˣ := Units.mk0 (3 : ZMod p) h3z
  have hum : (u : ZMod p) ^ m = -1 := by
    have h0 : ((3 ^ m + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hpd3m1
    push_cast at h0; exact eq_neg_of_add_eq_zero_left h0
  have hu2m : u ^ (2 * m) = 1 := by ext; push_cast; rw [mul_comm, pow_mul, hum, neg_one_sq]
  have hun : u ^ n = 1 := by
    ext; have h0 : ((3 ^ n - 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hpd3n1
    rw [Nat.cast_sub (Nat.one_le_pow n 3 (by decide))] at h0
    push_cast at h0 ⊢; exact sub_eq_zero.mp h0
  have hcop2m := Nat.Coprime.mul_left (Nat.prime_two.coprime_iff_not_dvd.mpr
    fun hd ↦ Nat.not_even_iff_odd.mpr hn (even_iff_two_dvd.mpr hd)) hcop
  have hu1 : u = 1 := orderOf_eq_one_iff.mp (Nat.dvd_one.mp (hcop2m.gcd_eq_one ▸ Nat.dvd_gcd
    (orderOf_dvd_iff_pow_eq_one.mpr hu2m) (orderOf_dvd_iff_pow_eq_one.mpr hun)))
  have h1m : (1 : ZMod p) ^ m = -1 := by
    have hval : (u : ZMod p) = 1 := congrArg Units.val hu1; rwa [hval] at hum
  rw [one_pow] at h1m
  exact ((Nat.dvd_prime Nat.prime_two).mp
    ((ZMod.natCast_eq_zero_iff 2 p).mp (by linear_combination h1m))).elim hp.ne_one hpne2

/-- When $n$ is odd and $\gcd(m, n) = 1$, $\gcd(3^m + 1, 3^n - 1) = 2$. -/
theorem gcd_three_pow_add_one_eq_two {m n : ℕ} (hn : Odd n) (hcop : Nat.Coprime m n) :
    Nat.gcd (3 ^ m + 1) (3 ^ n - 1) = 2 := by
  have hm := three_pow_mod_two m; have hn2 := three_pow_mod_two n
  rw [show 3 ^ m + 1 = 2 * ((3 ^ m + 1) / 2) by omega,
    show 3 ^ n - 1 = 2 * ((3 ^ n - 1) / 2) by omega, Nat.gcd_mul_left,
    (coprime_three_pow_add_one_div_two hn hcop).gcd_eq_one, mul_one]

end ArithmeticHelpers

section FiniteFieldZhaWangHelpers

variable {F : Type*} [Field F] [Fintype F] [CharP F 3]

omit [Field F] [CharP F 3] in
private lemma card_mod_four_eq_three_of_odd_n {n : ℕ} (hcard : Fintype.card F = 3 ^ n)
    (hn : Odd n) : Fintype.card F % 4 = 3 := hcard ▸ three_pow_mod_four_of_odd hn

omit [Fintype F] in
private lemma ringChar_ne_two : ringChar F ≠ 2 := by
  rw [CharP.eq F (ringChar.charP F) ‹CharP F 3›]; decide

omit [Fintype F] in
private lemma char_three_two_eq_neg_one : (2 : F) = -1 := by
  have h3 : (3 : F) = 0 := CharP.cast_eq_zero F 3; linear_combination h3

omit [Fintype F] [CharP F 3] in
private lemma neg_pow_three_pow_add_one (m : ℕ) (y : F) :
    (-y) ^ (3 ^ m + 1) = y ^ (3 ^ m + 1) := by
  have hm : Even (3 ^ m + 1) :=
    Nat.even_iff.mpr (by have := three_pow_mod_two m; omega)
  rcases hm with ⟨d, hd⟩
  rw [hd, ← two_mul, pow_mul, neg_sq, ← pow_mul, two_mul, ← hd]

omit [Fintype F] in
/-- Prime subfield membership in characteristic $3$: $b \in \mathbb{F}_3$ iff
$b \in \{0, 1, -1\}$. -/
theorem mem_bot_iff_eq_zero_or_one_or_neg_one {b : F} :
    b ∈ (⊥ : Subfield F) ↔ b = 0 ∨ b = 1 ∨ b = -1 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩; rw [Subfield.mem_bot_iff_pow_eq_self F 3]
  refine ⟨fun hb ↦ ?_, by rintro (rfl | rfl | rfl) <;> ring⟩
  rcases mul_eq_zero.mp (show b * (b - 1) * (b + 1) = 0 by
    rw [show b * (b - 1) * (b + 1) = b ^ 3 - b by ring, hb, sub_self]) with h01 | h2
  · exact (mul_eq_zero.mp h01).elim Or.inl fun h1 ↦ Or.inr (Or.inl (sub_eq_zero.mp h1))
  · exact Or.inr (Or.inr (eq_neg_of_add_eq_zero_left h2))

omit [CharP F 3] in
/-- When $\gcd(e, |F| - 1) = 2$ and $e$ is even, $z^e = 1 \iff z^2 = 1$ for $z \ne 0$. -/
theorem pow_eq_one_iff_sq_eq_one_of_gcd_eq_two {e : ℕ}
    (hgcd : Nat.gcd e (Fintype.card F - 1) = 2) (he : Even e) {z : F} (hz : z ≠ 0) :
    z ^ e = 1 ↔ z ^ 2 = 1 :=
  ⟨fun hze ↦ orderOf_dvd_iff_pow_eq_one.mp (hgcd ▸ Nat.dvd_gcd
    (orderOf_dvd_iff_pow_eq_one.mpr hze)
    (orderOf_dvd_iff_pow_eq_one.mpr (FiniteField.pow_card_sub_one_eq_one z hz))),
   fun hz2 ↦ by rcases he with ⟨t, rfl⟩; rw [← two_mul, pow_mul, hz2, one_pow]⟩

/-- When $\gcd(e, |F| - 1) = 2$ and $e$ is even over $\mathbb{F}_{3^n}$, $w \ne 0$ is an
$e$-th power iff $\chi(w) = 1$. -/
theorem exists_pow_eq_iff_quadraticChar_eq_one [DecidableEq F] {e : ℕ}
    (hgcd : Nat.gcd e (Fintype.card F - 1) = 2) (he : Even e) {w : F} (hw : w ≠ 0) :
    (∃ u : F, u ^ e = w) ↔ quadraticChar F w = 1 := by
  refine ⟨by rintro ⟨u, rfl⟩; rcases he with ⟨t, rfl⟩; rw [quadraticChar_one_iff_isSquare hw]
             exact ⟨u ^ t, by rw [← pow_add]⟩, fun hχ ↦ ?_⟩
  rcases (quadraticChar_one_iff_isSquare hw).mp hχ with ⟨y, rfl⟩
  have hy0 : y ≠ 0 := fun h ↦ hw (by simp [h])
  let m : ℕ := (Fintype.card F - 1) / 2
  have hm2 : 2 * m = Fintype.card F - 1 := by
    rcases FiniteField.card' (K := F) with ⟨p, hp, k, _, _⟩
    have := CharP.eq F hp ‹CharP F 3›; subst this; have := three_pow_mod_two k; omega
  rcases he with ⟨d, rfl⟩
  have hdm_cop : Nat.Coprime d m := Nat.coprime_iff_gcd_eq_one.mpr (by
    have : 2 * Nat.gcd d m = 2 := by rw [← Nat.gcd_mul_left, two_mul d, hm2, hgcd]
    omega)
  have hbez : (1 : ℤ) = (d : ℤ) * Nat.gcdA d m + (m : ℤ) * Nat.gcdB d m := by
    have := Nat.gcd_eq_gcd_ab d m; rwa [hdm_cop.gcd_eq_one, Nat.cast_one] at this
  let uy : Fˣ := Units.mk0 y hy0
  have huym : (uy ^ 2) ^ m = 1 := by
    ext; push_cast; rw [← pow_mul, hm2]; exact FiniteField.pow_card_sub_one_eq_one y hy0
  refine ⟨((uy ^ Nat.gcdA d m : Fˣ) : F), ?_⟩
  have hu_eq : (uy ^ 2) ^ (1 : ℤ) = (uy ^ Nat.gcdA d m) ^ (d + d) := by
    rw [hbez, zpow_add, zpow_mul (uy ^ 2) (m : ℤ), zpow_natCast (uy ^ 2) m, huym, one_zpow,
      mul_one, ← zpow_natCast uy 2, ← zpow_mul, ← zpow_natCast (uy ^ Nat.gcdA d m), ← zpow_mul]
    congr 1; push_cast; ring
  simpa [uy, sq] using congrArg Units.val hu_eq.symm

omit [CharP F 3] in
/-- When $\gcd(e, |F| - 1) = 2$ and $e$ is even, $u_1^e = u_2^e$ for nonzero $u_1, u_2$
forces $u_1 = \pm u_2$. -/
theorem eq_or_eq_neg_of_pow_eq {e : ℕ}
    (hgcd : Nat.gcd e (Fintype.card F - 1) = 2) (he : Even e)
    {u₁ u₂ : F} (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0) (heq : u₁ ^ e = u₂ ^ e) :
    u₁ = u₂ ∨ u₁ = -u₂ := by
  have hsq : (u₁ / u₂) ^ 2 = 1 := (pow_eq_one_iff_sq_eq_one_of_gcd_eq_two hgcd he
    (div_ne_zero hu₁ hu₂)).mp (by rw [div_pow, heq, div_self (pow_ne_zero _ hu₂)])
  exact (sq_eq_one_iff.mp hsq).elim (fun h ↦ Or.inl (((div_eq_iff hu₂).mp h).trans (one_mul u₂)))
    fun h ↦ Or.inr (((div_eq_iff hu₂).mp h).trans (neg_one_mul u₂))

omit [CharP F 3] in
/-- Exponent recovery identity for Zha–Wang exponents $r = 2s$: for $\sigma^2 = 1$ and $z \ne 0$,
$(\sigma z^{3^m + 1})^{2s} = z^2$. -/
theorem zw_pow_recover {m n s : ℕ} {k : ℤ}
    (hcard : Fintype.card F = 3 ^ n) (hzw : IsZhaWangExponent m n (2 * s) k)
    {σ z : F} (hσ : σ ^ 2 = 1) (hz : z ≠ 0) : (σ * z ^ (3 ^ m + 1)) ^ (2 * s) = z ^ 2 := by
  rw [mul_pow, show σ ^ (2 * s) = 1 by rw [pow_mul, hσ, one_pow], one_mul, ← pow_mul,
    ← zpow_natCast]
  have hexp : (((3 ^ m + 1) * (2 * s) : ℕ) : ℤ) = 2 + k * ((Fintype.card F - 1 : ℕ) : ℤ) := by
    have hcast : (((3 ^ m + 1) * (2 * s) : ℕ) : ℤ) =
        ((3 : ℤ) ^ m + 1) * ((2 * s : ℕ) : ℤ) := by push_cast; ring
    rw [hcard, cast_three_pow_sub_one, hcast]
    linear_combination ((isZhaWangExponent_iff m n (2 * s) k).mp hzw).1
  rw [hexp, zpow_add₀ hz, zpow_two, mul_comm k _, zpow_mul, zpow_natCast,
    FiniteField.pow_card_sub_one_eq_one z hz, one_zpow, mul_one, sq]

omit [Fintype F] in
/-- Same-sign quadratic discriminant transform in characteristic $3$ for $\sigma^2 = 1$. -/
theorem same_sign_quad_iff {m : ℕ} {b w σ : F} (hσ : σ ^ 2 = 1) :
    b * (b * w ^ 2 + σ * w + b ^ (3 ^ m)) = 0 ↔ (b * w - σ) ^ 2 = 1 - b ^ (3 ^ m + 1) := by
  have h3 : (3 : F) = 0 := CharP.cast_eq_zero F 3
  have hid : (b * w - σ) ^ 2 - (1 - b ^ (3 ^ m + 1)) =
      b * (b * w ^ 2 + σ * w + b ^ (3 ^ m)) + (σ ^ 2 - 1) - b * σ * w * (3 : F) := by
    rw [pow_succ]; ring
  rw [hσ, sub_self, add_zero, h3, mul_zero, sub_zero] at hid
  exact ⟨fun h ↦ sub_eq_zero.mp (hid.trans h), fun h ↦ hid.symm.trans (sub_eq_zero.mpr h)⟩

omit [Fintype F] in
/-- Opposite-sign quadratic discriminant transform in characteristic $3$ for $\tau^2 = 1$. -/
theorem opp_sign_quad_iff {m : ℕ} {b v : F} (τ : F) (hτ : τ ^ 2 = 1) :
    v ^ 2 - τ * v + b ^ (3 ^ m + 1) = 0 ↔ (v + τ) ^ 2 = 1 - b ^ (3 ^ m + 1) := by
  have h3 : (3 : F) = 0 := CharP.cast_eq_zero F 3
  have hid : (v + τ) ^ 2 - (1 - b ^ (3 ^ m + 1)) =
      (v ^ 2 - τ * v + b ^ (3 ^ m + 1)) + (τ ^ 2 - 1) + τ * v * (3 : F) := by ring
  rw [hτ, sub_self, add_zero, h3, mul_zero, add_zero] at hid
  exact ⟨fun h ↦ sub_eq_zero.mp (hid.trans h), fun h ↦ hid.symm.trans (sub_eq_zero.mpr h)⟩

omit [Fintype F] [CharP F 3] in
/-- Vieta root relation for a quadratic equation $a x^2 + b_1 x + c = 0$ with $a, x_0 \ne 0$. -/
theorem vieta_quad_factor {a c x x₀ b₁ : F} (ha : a ≠ 0) (hx₀ : x₀ ≠ 0)
    (hq : a * x ^ 2 + b₁ * x + c = 0) (hq₀ : a * x₀ ^ 2 + b₁ * x₀ + c = 0) :
    x = x₀ ∨ x = c / (a * x₀) := by
  have hfac : (x - x₀) * (a * x₀ * x - c) = x₀ * ((a * x ^ 2 + b₁ * x + c) -
      (a * x₀ ^ 2 + b₁ * x₀ + c)) - (x - x₀) * (a * x₀ ^ 2 + b₁ * x₀ + c) := by ring
  rw [hq, hq₀, sub_self, mul_zero, mul_zero, sub_self] at hfac
  exact (mul_eq_zero.mp hfac).elim (fun h ↦ Or.inl (sub_eq_zero.mp h))
    fun h ↦ Or.inr ((eq_div_iff (mul_ne_zero ha hx₀)).mpr (by linear_combination h))

omit [Fintype F] [CharP F 3] in
private lemma div_pow_three_pow_mul {m : ℕ} {b u : F} (hu : u ≠ 0) :
    (b / u) ^ (3 ^ m) * u = b ^ (3 ^ m) * (u ^ (3 ^ m - 1))⁻¹ := by
  rw [div_pow, div_eq_mul_inv, mul_assoc]; congr 1
  have hsub : 3 ^ m - 1 + 1 = 3 ^ m := by have := Nat.one_le_pow m 3 (by decide); omega
  conv_lhs => rw [← hsub, pow_succ, mul_inv_rev, mul_comm u⁻¹ _, mul_assoc,
    inv_mul_cancel₀ hu, mul_one]

omit [Fintype F] [CharP F 3] in
private lemma div_mul_pow_three_pow {m : ℕ} {b u : F} (hu : u ≠ 0) :
    (b / u) * u ^ (3 ^ m) = b * u ^ (3 ^ m - 1) := by
  rw [div_eq_mul_inv, mul_assoc]; congr 1
  have hsub : 3 ^ m - 1 + 1 = 3 ^ m := by have := Nat.one_le_pow m 3 (by decide); omega
  conv_lhs => rw [← hsub, pow_succ, mul_comm _ u, inv_mul_cancel_left₀ hu]

omit [Fintype F] in
private lemma pow_three_pow_add_one_add_sub {m : ℕ} (x y : F) :
    (x + y) ^ (3 ^ m + 1) - (x - y) ^ (3 ^ m + 1) = -(x ^ (3 ^ m) * y + x * y ^ (3 ^ m)) := by
  rw [pow_succ, pow_succ, add_pow_char_pow, sub_pow_char_pow,
    show (x ^ 3 ^ m + y ^ 3 ^ m) * (x + y) - (x ^ 3 ^ m - y ^ 3 ^ m) * (x - y) =
      (2 : F) * (x ^ 3 ^ m * y + x * y ^ 3 ^ m) by ring, char_three_two_eq_neg_one, neg_one_mul]

omit [Fintype F] in
private lemma pow_three_pow_add_one_add_add {m : ℕ} (x y : F) :
    (x + y) ^ (3 ^ m + 1) + (x - y) ^ (3 ^ m + 1) = -(x ^ (3 ^ m + 1) + y ^ (3 ^ m + 1)) := by
  rw [pow_succ, pow_succ, add_pow_char_pow, sub_pow_char_pow,
    show (x ^ 3 ^ m + y ^ 3 ^ m) * (x + y) + (x ^ 3 ^ m - y ^ 3 ^ m) * (x - y) =
      (2 : F) * (x ^ (3 ^ m + 1) + y ^ (3 ^ m + 1)) by rw [pow_succ, pow_succ]; ring,
    char_three_two_eq_neg_one, neg_one_mul]

/-- For any Zha–Wang exponent $r = 2s$ ($s > 0$) over $\mathbb{F}_{3^n}$ and any $z \in F$,
$(z^s)^{3^m + 1} = z \chi(z)$. -/
theorem pow_half_mul_three_pow_add_one [DecidableEq F] {m n s : ℕ} {k : ℤ}
    (hcard : Fintype.card F = 3 ^ n) (hs : 0 < s)
    (hzw : IsZhaWangExponent m n (2 * s) k) (z : F) :
    (z ^ s) ^ (3 ^ m + 1) = z * (quadraticChar F z : F) := by
  have hodd_n := odd_of_isZhaWangExponent hzw
  rcases (isZhaWangExponent_iff m n (2 * s) k).mp hzw with ⟨heq, _, ⟨t, rfl⟩, _⟩
  by_cases hz : z = 0
  · subst hz; rw [zero_pow hs.ne', zero_pow (by positivity), zero_mul]
  · have hcard2 : 2 * (Fintype.card F / 2) = Fintype.card F - 1 := by
      have := card_mod_four_eq_three_of_odd_n hcard hodd_n; omega
    have h3n : (3 : ℤ) ^ n - 1 = 2 * ((Fintype.card F / 2 : ℕ) : ℤ) := by
      have h2m : ((Fintype.card F - 1 : ℕ) : ℤ) = 2 * ((Fintype.card F / 2 : ℕ) : ℤ) := by
        exact_mod_cast hcard2.symm
      conv_lhs at h2m => rw [hcard, cast_three_pow_sub_one]
      exact h2m
    have hexpZ : ((s * (3 ^ m + 1) : ℕ) : ℤ) =
        1 + (2 * t + 1) * ((Fintype.card F / 2 : ℕ) : ℤ) := by
      have hlhs : ((3 : ℤ) ^ m + 1) * ((2 * s : ℕ) : ℤ) = 2 * ((s * (3 ^ m + 1) : ℕ) : ℤ) := by
        push_cast; ring
      have : 2 * ((s * (3 ^ m + 1) : ℕ) : ℤ) =
          2 * (1 + (2 * t + 1) * ((Fintype.card F / 2 : ℕ) : ℤ)) := by
        linear_combination heq - hlhs + (2 * t + 1) * h3n
      omega
    have hchi_pow : (z ^ (Fintype.card F / 2)) ^ (2 * t + 1) = (quadraticChar F z : F) := by
      rw [← quadraticChar_eq_pow_of_char_ne_two' ringChar_ne_two z]
      rcases quadraticChar_dichotomy hz with h | h
      · simp [h]
      · rw [h, Int.cast_neg, Int.cast_one, zpow_add₀ (by simp), zpow_one, zpow_mul,
          show ((-1 : F) ^ (2 : ℤ)) = 1 by norm_num, one_zpow, one_mul]
    rw [← pow_mul, ← zpow_natCast, hexpZ, zpow_add₀ hz, zpow_one, mul_comm (2 * t + 1) _,
      zpow_mul, zpow_natCast, hchi_pow]

/-- Zha–Wang differential equation reduction: for any nonzero $b, x \in F$ satisfying
$(x + 1)^{2s} - x^{2s} = b$, setting $u = (x + 1)^s - x^s$ yields $u \ne 0$,
$x = \chi(x) (b/u - u)^{3^m + 1}$, and the quadratic relation for $u^{3^m \mp 1}$ determined by
whether $\chi(x)$ and $\chi(x + 1)$ agree or are opposite. -/
theorem zw_sol_analysis [DecidableEq F] {m n s : ℕ} {k : ℤ}
    (hcard : Fintype.card F = 3 ^ n) (hs : 0 < s)
    (hzw : IsZhaWangExponent m n (2 * s) k) {b x : F} (hb0 : b ≠ 0) (hx0 : x ≠ 0)
    (heq : (x + 1) ^ (2 * s) - x ^ (2 * s) = b) :
    let u : F := (x + 1) ^ s - x ^ s
    u ≠ 0 ∧ x = (quadraticChar F x : F) * (b / u - u) ^ (3 ^ m + 1) ∧
    (quadraticChar F x = quadraticChar F (x + 1) →
      b * (u ^ (3 ^ m - 1)) ^ 2 + (quadraticChar F x : F) * u ^ (3 ^ m - 1) + b ^ (3 ^ m) = 0) ∧
    (quadraticChar F (x + 1) = -quadraticChar F x →
      (u ^ (3 ^ m + 1)) ^ 2 - (quadraticChar F x : F) * u ^ (3 ^ m + 1) +
        b ^ (3 ^ m + 1) = 0) := by
  set A : F := (x + 1) ^ s; set C : F := x ^ s; set u : F := A - C
  have hAC : u * (A + C) = b := by rw [← heq]; simp only [u, A, C, two_mul, pow_add]; ring
  have hu0 : u ≠ 0 := fun h ↦ hb0 (by rw [← hAC, h, zero_mul])
  have hapc : A + C = b / u := by rw [eq_div_iff hu0, mul_comm]; exact hAC
  have hA_eq : A = -(b / u + u) := by
    have h2A : (2 : F) * A = b / u + u := by rw [← hapc]; dsimp [u]; ring
    rw [char_three_two_eq_neg_one] at h2A; linear_combination -h2A
  have hC_eq : C = -(b / u - u) := by
    have h2C : (2 : F) * C = b / u - u := by rw [← hapc]; dsimp [u]; ring
    rw [char_three_two_eq_neg_one] at h2C; linear_combination -h2C
  have hA3m := pow_half_mul_three_pow_add_one hcard hs hzw (x + 1)
  have hC3m := pow_half_mul_three_pow_add_one hcard hs hzw x
  have hχx_sq : ((quadraticChar F x : ℤ) : F) ^ 2 = 1 := by
    rcases quadraticChar_dichotomy hx0 with h | h <;> simp [h]
  have hx_eq : x = (quadraticChar F x : F) * (b / u - u) ^ (3 ^ m + 1) := by
    have hmul := congrArg (· * (quadraticChar F x : F)) hC3m
    change C ^ (3 ^ m + 1) * _ = _ at hmul
    rw [mul_assoc, ← sq, hχx_sq, mul_one, hC_eq, neg_pow_three_pow_add_one, mul_comm] at hmul
    exact hmul.symm
  refine ⟨hu0, hx_eq, fun hsame ↦ ?_, fun hopp ↦ ?_⟩
  · have hdiff : (b / u + u) ^ (3 ^ m + 1) - (b / u - u) ^ (3 ^ m + 1) =
        (quadraticChar F x : F) := by
      rw [← neg_pow_three_pow_add_one m (b / u + u), ← neg_pow_three_pow_add_one m (b / u - u),
        ← hA_eq, ← hC_eq, hA3m, hC3m, ← hsame]; ring
    rw [pow_three_pow_add_one_add_sub, div_pow_three_pow_mul hu0,
      div_mul_pow_three_pow hu0] at hdiff
    set w : F := u ^ (3 ^ m - 1)
    have hmul : w * (-(b ^ (3 ^ m) * w⁻¹ + b * w) - (quadraticChar F x : F)) = 0 := by
      rw [hdiff, sub_self, mul_zero]
    rw [mul_sub, mul_neg, mul_add, mul_comm w (b ^ (3 ^ m) * w⁻¹), mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero _ hu0), mul_one] at hmul
    linear_combination -hmul
  · have hsum : (b / u + u) ^ (3 ^ m + 1) + (b / u - u) ^ (3 ^ m + 1) =
        -(quadraticChar F x : F) := by
      rw [← neg_pow_three_pow_add_one m (b / u + u), ← neg_pow_three_pow_add_one m (b / u - u),
        ← hA_eq, ← hC_eq, hA3m, hC3m, hopp, Int.cast_neg]; ring
    rw [pow_three_pow_add_one_add_add, div_pow] at hsum
    set v : F := u ^ (3 ^ m + 1)
    have hmul : v * (-(b ^ (3 ^ m + 1) / v + v) + (quadraticChar F x : F)) = 0 := by
      rw [hsum, neg_add_cancel, mul_zero]
    rw [mul_add, mul_neg, mul_add, mul_div_cancel₀ _ (pow_ne_zero _ hu0)] at hmul
    linear_combination -hmul

end FiniteFieldZhaWangHelpers

end Papers.arxiv_2605_23224
