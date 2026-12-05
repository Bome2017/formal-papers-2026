module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremy Tan, "A Lean formalisation of the
   disproof of Ramaekers's conjecture", arXiv:2610.16323 (v1), https://arxiv.org/abs/2610.16323v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode, Section 5). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2610_16323.GeneralCaseTuples

import Mathlib.FieldTheory.Finite.Basic

/-!
# Eventual Pairwise Coprimality for the General-Arity Construction ($n \ge 6$)

This module proves eventual pairwise coprimality
(`∀ᶠ h in Filter.atTop, PairwiseCoprime (tup n F h)`) for the $(n + 6)$-tuple family from
Section 4.2 of Jeremy Tan, *A Lean formalisation of the disproof of
Ramaekers's conjecture* (`arXiv:2610.16323v1`), via Euler's theorem modulo $10 Y(F) \pm 1$ and the
odd prime factors of the constant prefix.

## Main declarations

* `Papers.arxiv_2610_16323.GeneralCase.eventually_pairwiseCoprime_tup`: for sufficiently large
  $h \in \mathbb{N}$, all coordinates of `tup n F h` are pairwise coprime.

## Source correspondence

* Section 4.2 (`\label{generalcase}`, lines 552–578 of `main.tex`,
  `arXiv:2610.16323v1`):
  `Papers.arxiv_2610_16323.GeneralCase.eventually_pairwiseCoprime_tup`.

## Formalization Notes

None.
-/

public section

open DiophantineQuality UniqueFactorizationMonoid

namespace Papers.arxiv_2610_16323

namespace GeneralCase

/-! ### 1. Congruence Lifting and Pairwise Coprimality on the Polynomial Head -/

private lemma eventually_X_modEq_one (F : Finset ℕ) {m : ℕ} (hm : 0 < m)
    (hcop : (Y F + 1).Coprime m) :
    ∀ᶠ h in Filter.atTop, (X F h : ℤ) ≡ 1 [ZMOD (m : ℤ)] := by
  refine Filter.eventually_atTop.mpr ⟨m.totient, fun h hh ↦ ?_⟩
  have htot_pos : 0 < m.totient := Nat.totient_pos.mpr hm
  obtain ⟨q, hq⟩ := Nat.dvd_factorial htot_pos hh
  have hnat : X F h ≡ 1 [MOD m] := by
    rw [X_def, hq, pow_mul]
    simpa using (Nat.ModEq.pow_totient hcop).pow q
  exact Int.natCast_modEq_iff.mpr hnat

private lemma isCoprime_of_modEq {a b m : ℤ} (h : a ≡ b [ZMOD m]) (hcop : IsCoprime b m) :
    IsCoprime a m := by
  obtain ⟨q, hq⟩ := Int.ModEq.dvd h.symm
  have ha : a = b + m * q := by linarith
  rw [ha]
  exact hcop.add_mul_left_left q

private lemma isCoprime_Y_add_one_ten_mul_sub_one (F : Finset ℕ) :
    IsCoprime ((Y F : ℤ) + 1) (10 * (Y F : ℤ) - 1) := by
  obtain ⟨k, hk⟩ := eleven_dvd_Y F
  have hy : (Y F : ℤ) = 11 * (k : ℤ) := by exact_mod_cast hk
  refine ⟨1 - 10 * (k : ℤ), (k : ℤ), ?_⟩
  rw [hy]
  ring

private lemma isCoprime_Y_sub_one_ten_mul_add_one (F : Finset ℕ) :
    IsCoprime ((Y F : ℤ) - 1) (10 * (Y F : ℤ) + 1) := by
  obtain ⟨k, hk⟩ := eleven_dvd_Y F
  have hy : (Y F : ℤ) = 11 * (k : ℤ) := by exact_mod_cast hk
  refine ⟨-(1 + 10 * (k : ℤ)), (k : ℤ), ?_⟩
  rw [hy]
  ring

private lemma isCoprime_Y_add_one_ten_mul_add_one (F : Finset ℕ) :
    IsCoprime ((Y F : ℤ) + 1) (10 * (Y F : ℤ) + 1) := by
  obtain ⟨k, hk⟩ := three_dvd_Y F
  have hy : (Y F : ℤ) = 3 * (k : ℤ) := by exact_mod_cast hk
  refine ⟨10 * (k : ℤ) ^ 2 - 3 * (k : ℤ) + 1, -((k : ℤ) ^ 2), ?_⟩
  rw [hy]
  ring

private lemma isCoprime_Y_sub_one_ten_mul_sub_one (F : Finset ℕ) :
    IsCoprime ((Y F : ℤ) - 1) (10 * (Y F : ℤ) - 1) := by
  obtain ⟨k, hk⟩ := three_dvd_Y F
  have hy : (Y F : ℤ) = 3 * (k : ℤ) := by exact_mod_cast hk
  refine ⟨-(10 * (k : ℤ) ^ 2 + 3 * (k : ℤ) + 1), (k : ℤ) ^ 2, ?_⟩
  rw [hy]
  ring

private lemma isCoprime_ten_cube_add_one_ten_mul_sub_one (F : Finset ℕ) :
    IsCoprime (10 * (Y F : ℤ) ^ 3 + 1) (10 * (Y F : ℤ) - 1) := by
  obtain ⟨k, hk⟩ := oneZeroOne_dvd_Y F
  have hy : (Y F : ℤ) = 101 * (k : ℤ) := by exact_mod_cast hk
  refine ⟨1000 * (k : ℤ),
    -10 * (k : ℤ) * (100 * (101 * (k : ℤ)) ^ 2 + 10 * (101 * (k : ℤ)) + 1) - 1, ?_⟩
  rw [hy]
  ring

private lemma poly_head_coprime_of_modEq {F : Finset ℕ} {h : ℕ}
    (hmod_sub : (X F h : ℤ) ≡ 1 [ZMOD (10 * (Y F : ℤ) - 1)])
    (hmod_add : (X F h : ℤ) ≡ 1 [ZMOD (10 * (Y F : ℤ) + 1)]) :
    IsCoprime (((X F h : ℤ) - Y F) ^ 5) (-((X F h : ℤ) + Y F) ^ 5) ∧
      IsCoprime ((10 * (Y F : ℤ) - 1) * (X F h : ℤ) ^ 4) (((X F h : ℤ) - Y F) ^ 5) ∧
      IsCoprime ((10 * (Y F : ℤ) - 1) * (X F h : ℤ) ^ 4) (-((X F h : ℤ) + Y F) ^ 5) ∧
      IsCoprime (((X F h : ℤ) ^ 2 + 10 * (Y F : ℤ) ^ 3) ^ 2) (((X F h : ℤ) - Y F) ^ 5) ∧
      IsCoprime (((X F h : ℤ) ^ 2 + 10 * (Y F : ℤ) ^ 3) ^ 2) (-((X F h : ℤ) + Y F) ^ 5) ∧
      IsCoprime (((X F h : ℤ) ^ 2 + 10 * (Y F : ℤ) ^ 3) ^ 2)
        ((10 * (Y F : ℤ) - 1) * (X F h : ℤ) ^ 4) := by
  set x : ℤ := (X F h : ℤ)
  set y : ℤ := (Y F : ℤ)
  have hxy : IsCoprime x y := isCoprime_X_Y F h
  have hx_sub_x : IsCoprime x (x - y) := by
    have heq : x - y = -y + x * 1 := by ring
    rw [heq, IsCoprime.add_mul_left_right_iff]
    exact hxy.neg_right
  have hx_add_x : IsCoprime x (x + y) := by
    have heq : x + y = y + x * 1 := by ring
    rw [heq, IsCoprime.add_mul_left_right_iff]
    exact hxy
  have hy_sub : IsCoprime y (x - y) := by
    have heq : x - y = x + y * (-1) := by ring
    rw [heq, IsCoprime.add_mul_left_right_iff]
    exact hxy.symm
  have hy_add : IsCoprime y (x + y) := by
    have heq : x + y = x + y * 1 := by ring
    rw [heq, IsCoprime.add_mul_left_right_iff]
    exact hxy.symm
  have h2_add : IsCoprime (2 : ℤ) (x + y) := by
    obtain ⟨a, ha⟩ := odd_X F h
    obtain ⟨b, hb⟩ := two_dvd_Y F
    have hxy_odd : x + y = 2 * ((a : ℤ) + b) + 1 := by
      simp only [x, y]
      push_cast [ha, hb]
      ring
    exact ⟨-((a : ℤ) + b), 1, by rw [hxy_odd]; ring⟩
  have h45_base : IsCoprime (x - y) (x + y) := by
    have heq : x - y = -2 * y + (x + y) * 1 := by ring
    rw [heq, IsCoprime.add_mul_left_left_iff]
    exact (h2_add.neg_left.mul_left hy_add)
  have h10sub_xsub : IsCoprime (10 * y - 1) (x - y) := by
    have hcongr := hmod_sub.sub_right y
    have hrhs : (1 : ℤ) - y = -(y - 1) := by ring
    rw [hrhs] at hcongr
    exact (isCoprime_of_modEq hcongr (isCoprime_Y_sub_one_ten_mul_sub_one F).neg_left).symm
  have h10sub_xadd : IsCoprime (10 * y - 1) (x + y) := by
    have hcongr : x + y ≡ y + 1 [ZMOD (10 * y - 1)] := by
      simpa [add_comm] using hmod_sub.add_right y
    exact (isCoprime_of_modEq hcongr (isCoprime_Y_add_one_ten_mul_sub_one F)).symm
  have h10add_xsub : IsCoprime (10 * y + 1) (x - y) := by
    have hcongr := hmod_add.sub_right y
    have hrhs : (1 : ℤ) - y = -(y - 1) := by ring
    rw [hrhs] at hcongr
    exact (isCoprime_of_modEq hcongr (isCoprime_Y_sub_one_ten_mul_add_one F).neg_left).symm
  have h10add_xadd : IsCoprime (10 * y + 1) (x + y) := by
    have hcongr : x + y ≡ y + 1 [ZMOD (10 * y + 1)] := by
      simpa [add_comm] using hmod_add.add_right y
    exact (isCoprime_of_modEq hcongr (isCoprime_Y_add_one_ten_mul_add_one F)).symm
  have h24_25_prod : IsCoprime (x ^ 2 + 10 * y ^ 3) ((x - y) * (x + y)) := by
    have heq : x ^ 2 + 10 * y ^ 3 = (10 * y + 1) * y ^ 2 + ((x - y) * (x + y)) * 1 := by ring
    rw [heq, IsCoprime.add_mul_left_left_iff]
    exact (h10add_xsub.mul_right h10add_xadd).mul_left
      ((hy_sub.pow_left).mul_right (hy_add.pow_left))
  have h23_x : IsCoprime (x ^ 2 + 10 * y ^ 3) x := by
    have heq : x ^ 2 + 10 * y ^ 3 = 10 * y ^ 3 + x * x := by ring
    rw [heq, IsCoprime.add_mul_left_left_iff]
    obtain ⟨k, hk⟩ := ten_dvd_Y F
    have hy10 : y = 10 * (k : ℤ) := by
      change (Y F : ℤ) = 10 * (k : ℤ)
      exact_mod_cast hk
    have h10x : IsCoprime (10 : ℤ) x := hxy.symm.of_isCoprime_of_dvd_left ⟨k, hy10⟩
    exact h10x.mul_left hxy.symm.pow_left
  have h23_10sub : IsCoprime (x ^ 2 + 10 * y ^ 3) (10 * y - 1) := by
    have hcongr : x ^ 2 + 10 * y ^ 3 ≡ 10 * y ^ 3 + 1 [ZMOD (10 * y - 1)] := by
      simpa [add_comm] using (hmod_sub.pow 2).add_right (10 * y ^ 3)
    exact isCoprime_of_modEq hcongr (isCoprime_ten_cube_add_one_ten_mul_sub_one F)
  refine ⟨h45_base.pow.neg_right,
    (h10sub_xsub.mul_left hx_sub_x.pow_left).pow_right,
    ((h10sub_xadd.mul_left hx_add_x.pow_left).pow_right).neg_right,
    (h24_25_prod.of_mul_right_left).pow,
    (h24_25_prod.of_mul_right_right).pow.neg_right,
    (h23_10sub.pow_left).mul_right h23_x.pow⟩

/-! ### 2. Coprimality Against Constant Prefix Entries -/

private def outerProd (n : ℕ) (F : Finset ℕ) : ℕ :=
  (∏ j ∈ Finset.range n, primeChain (100 * Y F ^ 6) j) * (VW n F).v * (VW n F).w

private lemma outerProd_pos (n : ℕ) (F : Finset ℕ) : 0 < outerProd n F :=
  Nat.mul_pos
    (Nat.mul_pos (Finset.prod_pos fun j _ ↦ primeChain_pos _ j) (VW n F).v_pos)
    (VW n F).w_pos

private def oddOuterPrimes (n : ℕ) (F : Finset ℕ) : Finset ℕ :=
  (outerProd n F).primeFactors.filter (· ≠ 2)

private lemma headConst_lt_of_mem_oddOuterPrimes {n : ℕ} {F : Finset ℕ} {p : ℕ}
    (hp_mem : p ∈ oddOuterPrimes n F) :
    (100 * Y F - 2) * Y F ^ 5 < p := by
  obtain ⟨hpf, hp2⟩ := Finset.mem_filter.mp hp_mem
  obtain ⟨hp_prime, hp_dvd, -⟩ := Nat.mem_primeFactors.mp hpf
  have hp3 : 3 ≤ p := by
    have hge2 := hp_prime.two_le
    omega
  have hleU : (100 * Y F - 2) * Y F ^ 5 ≤ U n F := by
    rw [U_def]
    exact Nat.le_add_right _ _
  rcases hp_prime.dvd_mul.mp hp_dvd with hp_left | hp_w
  · rcases hp_prime.dvd_mul.mp hp_left with hp_prod | hp_v
    · obtain ⟨j, hj, hpj⟩ := Prime.exists_mem_finset_dvd hp_prime.prime hp_prod
      have heq : p = primeChain (100 * Y F ^ 6) j :=
        ((prime_primeChain _ j).eq_one_or_self_of_dvd p hpj).resolve_left hp_prime.ne_one
      rw [heq]
      exact lt_of_le_of_lt (headConst_le_seed F) (lt_primeChain _ j)
    · by_contra! hle
      exact (VW n F).not_dvd_v hp3 (hle.trans hleU) hp_v
  · by_contra! hle
    exact (VW n F).not_dvd_w hp3 (hle.trans hleU) hp_w

private lemma odd_int_of_poly_head (F : Finset ℕ) (h : ℕ) :
    ¬(2 : ℤ) ∣ (((X F h : ℤ) ^ 2 + 10 * (Y F : ℤ) ^ 3) ^ 2) ∧
      ¬(2 : ℤ) ∣ ((10 * (Y F : ℤ) - 1) * (X F h : ℤ) ^ 4) ∧
      ¬(2 : ℤ) ∣ (((X F h : ℤ) - Y F) ^ 5) ∧
      ¬(2 : ℤ) ∣ (-((X F h : ℤ) + Y F) ^ 5) := by
  obtain ⟨a, ha⟩ := odd_X F h
  obtain ⟨b, hb⟩ := two_dvd_Y F
  have hx_odd : Odd (X F h : ℤ) := ⟨a, by exact_mod_cast ha⟩
  have hy_even : Even (Y F : ℤ) := ⟨b, by omega⟩
  have hnot2 : ∀ {z : ℤ}, Odd z → ¬(2 : ℤ) ∣ z := by
    rintro z ⟨q, rfl⟩ ⟨r, hr⟩
    omega
  refine ⟨hnot2 ?_, hnot2 ?_, hnot2 ?_, hnot2 ?_⟩
  · exact (hx_odd.pow.add_even ⟨5 * (Y F : ℤ) ^ 3, by ring⟩).pow
  · exact Odd.mul ⟨5 * (Y F : ℤ) - 1, by ring⟩ hx_odd.pow
  · exact (hx_odd.sub_even hy_even).pow
  · exact ((hx_odd.add_even hy_even).pow).neg

private lemma not_dvd_poly_head_of_prime_modEq {n : ℕ} {F : Finset ℕ} {h p : ℕ}
    (hp_mem : p ∈ oddOuterPrimes n F) (hmod : (X F h : ℤ) ≡ 1 [ZMOD (p : ℤ)]) :
    ¬(p : ℤ) ∣ (((X F h : ℤ) ^ 2 + 10 * (Y F : ℤ) ^ 3) ^ 2) ∧
      ¬(p : ℤ) ∣ ((10 * (Y F : ℤ) - 1) * (X F h : ℤ) ^ 4) ∧
      ¬(p : ℤ) ∣ (((X F h : ℤ) - Y F) ^ 5) ∧
      ¬(p : ℤ) ∣ (-((X F h : ℤ) + Y F) ^ 5) := by
  have hp_gt := headConst_lt_of_mem_oddOuterPrimes hp_mem
  have hp_prime : p.Prime := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp_mem).1).1
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp_prime
  have hY := le_Y F
  have hY_pos : 0 < Y F := by omega
  have hbound : 1 + 10 * Y F ^ 3 < (100 * Y F - 2) * Y F ^ 5 := by
    have hY2 : 1 ≤ Y F ^ 2 := Nat.one_le_pow 2 (Y F) hY_pos
    have hY3 : 1 ≤ Y F ^ 3 := Nat.one_le_pow 3 (Y F) hY_pos
    have hsub : 99 * Y F ≤ 100 * Y F - 2 := by omega
    have h100 : 100 ≤ (100 * Y F - 2) * Y F ^ 2 := by nlinarith
    have hpow : (100 * Y F - 2) * Y F ^ 5 = ((100 * Y F - 2) * Y F ^ 2) * Y F ^ 3 := by ring
    rw [hpow]
    nlinarith
  have hp_gt1 : 1 < p := hp_prime.one_lt
  have hnot_dvd_small : ∀ m : ℕ, 0 < m → m < p → ¬(p : ℤ) ∣ (m : ℤ) := by
    intro m hm0 hmp hdvd
    exact hmp.not_ge (Nat.le_of_dvd hm0 (Int.natCast_dvd_natCast.mp hdvd))
  have hc0 : ¬(p : ℤ) ∣ ((X F h : ℤ) ^ 2 + 10 * (Y F : ℤ) ^ 3) := by
    have hcongr : (X F h : ℤ) ^ 2 + 10 * (Y F : ℤ) ^ 3 ≡
        ((1 + 10 * Y F ^ 3 : ℕ) : ℤ) [ZMOD (p : ℤ)] := by
      simpa using (hmod.pow 2).add_right (10 * (Y F : ℤ) ^ 3)
    rw [hcongr.dvd_iff]
    exact hnot_dvd_small _ (by positivity) (lt_trans hbound hp_gt)
  have hc1_left : ¬(p : ℤ) ∣ (10 * (Y F : ℤ) - 1) := by
    have hcast : (10 * (Y F : ℤ) - 1) = ((10 * Y F - 1 : ℕ) : ℤ) := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      rfl
    rw [hcast]
    have hlt10 : 10 * Y F - 1 < 1 + 10 * Y F ^ 3 := by
      have hY2 : 2 ≤ Y F ^ 2 := by nlinarith
      have hpow : Y F ^ 3 = Y F * Y F ^ 2 := by ring
      nlinarith
    exact hnot_dvd_small _ (by omega) (lt_trans hlt10 (lt_trans hbound hp_gt))
  have hc1_right : ¬(p : ℤ) ∣ (X F h : ℤ) := by
    rw [hmod.dvd_iff]
    exact hnot_dvd_small 1 (by decide) hp_gt1
  have hc2 : ¬(p : ℤ) ∣ ((X F h : ℤ) - Y F) := by
    have hcongr : (X F h : ℤ) - Y F ≡ -((Y F - 1 : ℕ) : ℤ) [ZMOD (p : ℤ)] := by
      have hsub := hmod.sub_right (Y F : ℤ)
      have hrhs : (1 : ℤ) - Y F = -((Y F - 1 : ℕ) : ℤ) := by
        rw [Nat.cast_sub (by omega)]
        ring
      rwa [hrhs] at hsub
    rw [hcongr.dvd_iff, dvd_neg]
    have hltY : Y F - 1 < 1 + 10 * Y F ^ 3 := by
      have hY_le : Y F ≤ Y F ^ 3 := Nat.le_self_pow (by decide) _
      omega
    exact hnot_dvd_small _ (by omega) (lt_trans hltY (lt_trans hbound hp_gt))
  have hc3 : ¬(p : ℤ) ∣ ((X F h : ℤ) + Y F) := by
    have hcongr : (X F h : ℤ) + Y F ≡ ((1 + Y F : ℕ) : ℤ) [ZMOD (p : ℤ)] := by
      simpa using hmod.add_right (Y F : ℤ)
    rw [hcongr.dvd_iff]
    have hltY : 1 + Y F < 1 + 10 * Y F ^ 3 := by
      have hY2 : 2 ≤ Y F ^ 2 := by nlinarith
      have hpow : Y F ^ 3 = Y F * Y F ^ 2 := by ring
      nlinarith
    exact hnot_dvd_small _ (by omega) (lt_trans hltY (lt_trans hbound hp_gt))
  exact ⟨mt hp_int.dvd_of_dvd_pow hc0,
    fun hdvd ↦ (hp_int.dvd_or_dvd hdvd).elim hc1_left (mt hp_int.dvd_of_dvd_pow hc1_right),
    mt hp_int.dvd_of_dvd_pow hc2,
    fun hdvd ↦ hc3 (hp_int.dvd_of_dvd_pow (dvd_neg.mp hdvd))⟩

private lemma isCoprime_of_dvd_outerProd {n : ℕ} {F : Finset ℕ} {z w : ℤ}
    (hz : z.natAbs ∣ outerProd n F) (hw2 : ¬(2 : ℤ) ∣ w)
    (hwp : ∀ p ∈ oddOuterPrimes n F, ¬(p : ℤ) ∣ w) :
    IsCoprime z w := by
  refine Int.isCoprime_iff_nat_coprime.mpr ?_
  rw [Nat.Coprime]
  by_contra hg1
  have hz_pos : 0 < z.natAbs :=
    Nat.pos_of_ne_zero fun h0 ↦ (outerProd_pos n F).ne' (zero_dvd_iff.mp (h0 ▸ hz))
  let p := (z.natAbs.gcd w.natAbs).minFac
  have hp : p.Prime := Nat.minFac_prime hg1
  have hpz : p ∣ z.natAbs := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left _ _)
  have hpw : (p : ℤ) ∣ w :=
    Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr
      (dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right _ _)))
  by_cases hp2 : p = 2
  · rw [hp2] at hpw
    exact hw2 hpw
  · have hp_mem : p ∈ oddOuterPrimes n F :=
      Finset.mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨hp, dvd_trans hpz hz, (outerProd_pos n F).ne'⟩, hp2⟩
    exact hwp p hp_mem hpw

private lemma outside_coprime_primeChain_vw (n : ℕ) (F : Finset ℕ) (j : Fin n) :
    IsCoprime (primeChain (100 * Y F ^ 6) j.1 : ℤ) ((VW n F).v : ℤ) ∧
      IsCoprime (primeChain (100 * Y F ^ 6) j.1 : ℤ) (-((VW n F).w : ℤ)) := by
  set p := primeChain (100 * Y F ^ 6) j.1
  have hp : p.Prime := prime_primeChain _ j.1
  have hp_gt : 100 * Y F ^ 6 < p := lt_primeChain _ j.1
  have hY := le_Y F
  have hY_pos : 0 < Y F := by omega
  have hp3 : 3 ≤ p := by
    have hpow : 1 ≤ Y F ^ 6 := Nat.one_le_pow 6 (Y F) hY_pos
    omega
  have hp_le_sum : p ≤ ∑ i ∈ Finset.range n, primeChain (100 * Y F ^ 6) i :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr j.isLt)
  have hp_le_U : p ≤ U n F := by
    rw [U_def]
    exact le_trans hp_le_sum (Nat.le_add_left _ _)
  have hcop_v : p.Coprime (VW n F).v :=
    hp.coprime_iff_not_dvd.mpr ((VW n F).not_dvd_v hp3 hp_le_U)
  have hcop_w : p.Coprime (VW n F).w :=
    hp.coprime_iff_not_dvd.mpr ((VW n F).not_dvd_w hp3 hp_le_U)
  exact ⟨hcop_v.isCoprime, hcop_w.isCoprime.neg_right⟩

private lemma eventually_forall_finset {α : Type*} (s : Finset α)
    {P : α → ℕ → Prop} (h : ∀ a ∈ s, ∀ᶠ k in Filter.atTop, P a k) :
    ∀ᶠ k in Filter.atTop, ∀ a ∈ s, P a k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    filter_upwards [h a (Finset.mem_insert_self a t),
      ih fun b hb ↦ h b (Finset.mem_insert_of_mem hb)] with k ha ht b hb
    rcases Finset.mem_insert.mp hb with rfl | hb'
    · exact ha
    · exact ht b hb'

private lemma fin6_cases (r : Fin 6) :
    r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by
  rcases r with ⟨_ | _ | _ | _ | _ | _ | r, hr⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  · omega

/-- For sufficiently large $h$, all coordinates of `tup n F h` are pairwise coprime. -/
theorem eventually_pairwiseCoprime_tup (n : ℕ) (F : Finset ℕ) :
    ∀ᶠ h in Filter.atTop, PairwiseCoprime (tup n F h) := by
  have hY := le_Y F
  have hY_pos : 0 < Y F := by omega
  have hm_sub_pos : 0 < 10 * Y F - 1 := by omega
  have hm_add_pos : 0 < 10 * Y F + 1 := by omega
  have hcop_sub : (Y F + 1).Coprime (10 * Y F - 1) := by
    have hcop_int : IsCoprime ((Y F + 1 : ℕ) : ℤ) ((10 * Y F - 1 : ℕ) : ℤ) := by
      have hcast : ((10 * Y F - 1 : ℕ) : ℤ) = 10 * (Y F : ℤ) - 1 := by
        rw [Nat.cast_sub (by omega)]
        push_cast
        rfl
      simpa [hcast] using isCoprime_Y_add_one_ten_mul_sub_one F
    simpa only [Int.natAbs_natCast] using Int.isCoprime_iff_nat_coprime.mp hcop_int
  have hcop_add : (Y F + 1).Coprime (10 * Y F + 1) := by
    have hcop_int : IsCoprime ((Y F + 1 : ℕ) : ℤ) ((10 * Y F + 1 : ℕ) : ℤ) := by
      simpa using isCoprime_Y_add_one_ten_mul_add_one F
    simpa only [Int.natAbs_natCast] using Int.isCoprime_iff_nat_coprime.mp hcop_int
  have hev_sub : ∀ᶠ h in Filter.atTop, (X F h : ℤ) ≡ 1 [ZMOD (10 * (Y F : ℤ) - 1)] := by
    have hcast : ((10 * Y F - 1 : ℕ) : ℤ) = 10 * (Y F : ℤ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      rfl
    simpa [hcast] using eventually_X_modEq_one F hm_sub_pos hcop_sub
  have hev_add : ∀ᶠ h in Filter.atTop, (X F h : ℤ) ≡ 1 [ZMOD (10 * (Y F : ℤ) + 1)] := by
    simpa using eventually_X_modEq_one F hm_add_pos hcop_add
  have hev_primes : ∀ᶠ h in Filter.atTop,
      ∀ p ∈ oddOuterPrimes n F, (X F h : ℤ) ≡ 1 [ZMOD (p : ℤ)] := by
    refine eventually_forall_finset (oddOuterPrimes n F) fun p hp_mem ↦ ?_
    have hp_prime : p.Prime := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp_mem).1).1
    have hp_gt := headConst_lt_of_mem_oddOuterPrimes hp_mem
    have hlt_p : Y F + 1 < p := by
      have hpow : 1 ≤ Y F ^ 5 := Nat.one_le_pow 5 (Y F) hY_pos
      have hsub : 99 * Y F ≤ 100 * Y F - 2 := by omega
      nlinarith
    have hcop_p : (Y F + 1).Coprime p :=
      (hp_prime.coprime_iff_not_dvd.mpr fun hdvd ↦ hlt_p.not_ge
        (Nat.le_of_dvd (by omega) hdvd)).symm
    exact eventually_X_modEq_one F hp_prime.pos hcop_p
  filter_upwards [hev_sub, hev_add, hev_primes] with h hmod_sub hmod_add hmod_p
  obtain ⟨h45, h34, h35, h24, h25, h23⟩ := poly_head_coprime_of_modEq hmod_sub hmod_add
  obtain ⟨h2_2, h2_3, h2_4, h2_5⟩ := odd_int_of_poly_head F h
  have hp_nd : ∀ p ∈ oddOuterPrimes n F,
      ¬(p : ℤ) ∣ tup n F h (Fin.natAdd n 2) ∧
        ¬(p : ℤ) ∣ tup n F h (Fin.natAdd n 3) ∧
        ¬(p : ℤ) ∣ tup n F h (Fin.natAdd n 4) ∧
        ¬(p : ℤ) ∣ tup n F h (Fin.natAdd n 5) := by
    intro p hp_mem
    simpa using not_dvd_poly_head_of_prime_modEq hp_mem (hmod_p p hp_mem)
  have hout_cop : ∀ z : ℤ, z.natAbs ∣ outerProd n F →
      IsCoprime z (tup n F h (Fin.natAdd n 2)) ∧
        IsCoprime z (tup n F h (Fin.natAdd n 3)) ∧
        IsCoprime z (tup n F h (Fin.natAdd n 4)) ∧
        IsCoprime z (tup n F h (Fin.natAdd n 5)) := fun z hz ↦
    ⟨isCoprime_of_dvd_outerProd hz (by simpa using h2_2) (fun p hp ↦ (hp_nd p hp).1),
      isCoprime_of_dvd_outerProd hz (by simpa using h2_3) (fun p hp ↦ (hp_nd p hp).2.1),
      isCoprime_of_dvd_outerProd hz (by simpa using h2_4) (fun p hp ↦ (hp_nd p hp).2.2.1),
      isCoprime_of_dvd_outerProd hz (by simpa using h2_5) (fun p hp ↦ (hp_nd p hp).2.2.2)⟩
  have hdvd_pj : ∀ j : Fin n,
      ((primeChain (100 * Y F ^ 6) j.1 : ℤ)).natAbs ∣ outerProd n F := fun j ↦ by
    rw [Int.natAbs_natCast, outerProd]
    exact dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left
        (Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr j.isLt)) _) _
  have hdvd_v : (((VW n F).v : ℤ)).natAbs ∣ outerProd n F := by
    rw [Int.natAbs_natCast, outerProd]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hdvd_w : (-((VW n F).w : ℤ)).natAbs ∣ outerProd n F := by
    rw [Int.natAbs_neg, Int.natAbs_natCast, outerProd]
    exact dvd_mul_left _ _
  have hvw_cop : IsCoprime ((VW n F).v : ℤ) (-((VW n F).w : ℤ)) :=
    (VW n F).isCoprime_int (U_pos n F) (le_refl _)
  rw [pairwiseCoprime_def]
  intro i₁ i₂ hne
  wlog hlt : i₁ < i₂ generalizing i₁ i₂
  · exact (this hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
  revert hne hlt
  refine Fin.addCases (fun j₁ ↦ ?_) (fun r₁ ↦ ?_) i₁
  · refine Fin.addCases (fun j₂ ↦ ?_) (fun r₂ ↦ ?_) i₂
    · intro hne _
      simp only [tup_castAdd]
      exact isCoprime_primeChain fun heq ↦ hne (congrArg (Fin.castAdd 6) (Fin.ext heq))
    · intro _ _
      simp only [tup_castAdd]
      rcases fin6_cases r₂ with rfl | rfl | rfl | rfl | rfl | rfl
      · simpa using (outside_coprime_primeChain_vw n F j₁).1
      · simpa using (outside_coprime_primeChain_vw n F j₁).2
      · exact (hout_cop _ (hdvd_pj j₁)).1
      · exact (hout_cop _ (hdvd_pj j₁)).2.1
      · exact (hout_cop _ (hdvd_pj j₁)).2.2.1
      · exact (hout_cop _ (hdvd_pj j₁)).2.2.2
  · refine Fin.addCases (fun j₂ ↦ ?_) (fun r₂ ↦ ?_) i₂
    · intro _ hlt
      have hv : (Fin.natAdd n r₁).val < (Fin.castAdd 6 j₂).val := hlt
      simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
      omega
    · intro _ hlt
      have hrl : r₁ < r₂ := by
        have hv : (Fin.natAdd n r₁).val < (Fin.natAdd n r₂).val := hlt
        simp only [Fin.val_natAdd] at hv
        exact Nat.lt_of_add_lt_add_left hv
      rcases fin6_cases r₁ with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases fin6_cases r₂ with rfl | rfl | rfl | rfl | rfl | rfl <;>
        try exact absurd hrl (by decide)
      · simpa using hvw_cop
      · simpa using (hout_cop _ hdvd_v).1
      · simpa using (hout_cop _ hdvd_v).2.1
      · simpa using (hout_cop _ hdvd_v).2.2.1
      · simpa using (hout_cop _ hdvd_v).2.2.2
      · simpa using (hout_cop _ hdvd_w).1
      · simpa using (hout_cop _ hdvd_w).2.1
      · simpa using (hout_cop _ hdvd_w).2.2.1
      · simpa using (hout_cop _ hdvd_w).2.2.2
      · simpa using h23
      · simpa using h24
      · simpa using h25
      · simpa using h34
      · simpa using h35
      · simpa using h45

end GeneralCase

end Papers.arxiv_2610_16323
