module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koustav Banerjee, Manosij Ghosh Dastidar,
   "Conguences for Odd Unimodal Sequences and a Problem of Bringmann And Lovejoy",
   arXiv:2610.20135v1, https://arxiv.org/abs/2610.20135v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_20135.CPsiParitySetup
public import Papers.arxiv_2610_20135.Defs

import PaperLib.NumberTheory.QSeries.RamanujanTheta
import Papers.arxiv_2610_20135.QuadraticPrelims
import Papers.arxiv_2610_20135.SquareClassSets

/-!
# Pentagonal-Divisor Shift Bijection for `c_ψ(n) (mod 2)`

Bijection identifying `((24n - 1).divisors.filter (· % 3 = 1)).card` with pairs `(s, k)` satisfying
`6s^2 - pentagonal k = n`, and the pentagonal shift decomposing
`coeff N (pentagonalSeries (ZMod 2) * divPsiSeriesZ2)` into the positive and negative shift sets
`uPosSet N` and `uNegSet N`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `coeff_lhs_eq_pos_add_neg`: decomposition of
  `coeff N (pentagonalSeries (ZMod 2) * divPsiSeriesZ2)` into `uPosSet N` and `uNegSet N`
  modulo `2`.

## Source correspondence

Supporting combinatorial bijection for Section 2 (`\label{thm:d}`) of
`UnimodalcongruenceBL.tex` (`arXiv:2610.20135`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_20135

open PowerSeries QAnalogue

private lemma card_divisors_mod_three_eq_one_eq_card_pent {N n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    ((24 * n - 1).divisors.filter fun d ↦ d % 3 = 1).card =
      (((Finset.Icc 1 N ×ˢ Finset.Icc (-2 * (N : ℤ) + 1) (2 * (N : ℤ))).filter
        fun sk : ℕ × ℤ ↦ -2 * (sk.1 : ℤ) + 1 ≤ sk.2 ∧ sk.2 ≤ 2 * (sk.1 : ℤ) ∧
          6 * sk.1 ^ 2 - pentagonal sk.2 = n).card) := by
  set M := 24 * n - 1
  refine Finset.card_nbij'
    (fun d ↦ ((d + M / d) / 24, (((M / d : ℕ) : ℤ) - (d : ℤ) + 2) / 12))
    (fun sk ↦ (12 * (sk.1 : ℤ) - (6 * sk.2 - 1)).toNat) ?_ ?_ ?_ ?_
  · intro d hd
    obtain ⟨hd_mem, hd3⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hd)
    obtain ⟨hd_dvd, _⟩ := Nat.mem_divisors.mp hd_mem
    have hM0 : M ≠ 0 := by dsimp [M]; omega
    set e := M / d
    have hde : d * e = M := Nat.mul_div_cancel' hd_dvd
    have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hd_dvd (Nat.pos_of_ne_zero hM0)
    have he1 : 1 ≤ e := by
      by_contra he0
      have : e = 0 := Nat.lt_one_iff.mp (Nat.not_le.mp he0)
      rw [this, mul_zero] at hde
      exact hM0 hde.symm
    have hM_odd : M % 2 = 1 := by dsimp [M]; omega
    have hd_odd : d % 2 = 1 := by
      by_contra h0
      have hd2 : 2 ∣ d := by omega
      have : 2 ∣ M := dvd_trans hd2 hd_dvd
      omega
    have hd6 : d % 6 = 1 := by omega
    set q := d / 6
    have hd_eq : d = 6 * q + 1 := by omega
    have hdvd24 : 24 ∣ d * (d + e) := by
      have hmul : d * (d + e) = d ^ 2 + M := by rw [mul_add, hde, ← sq]
      have hsq : d ^ 2 - 1 = 12 * q * (3 * q + 1) := by
        zify [show 1 ≤ d ^ 2 by nlinarith]
        rw [hd_eq]
        push_cast
        ring
      have h2_q : 2 ∣ q * (3 * q + 1) := by
        rcases Nat.even_or_odd q with ⟨t, ht⟩ | ⟨t, ht⟩
        · exact ⟨t * (3 * q + 1), by rw [ht]; ring⟩
        · exact ⟨q * (3 * t + 2), by rw [ht]; ring⟩
      obtain ⟨r, hr⟩ := h2_q
      have h24_sq : d ^ 2 - 1 = 24 * r := by
        calc d ^ 2 - 1 = 12 * (q * (3 * q + 1)) := by rw [hsq]; ring
          _ = 12 * (2 * r) := by rw [hr]
          _ = 24 * r := by ring
      have hd2_ge : 1 ≤ d ^ 2 := by nlinarith
      rw [hmul, show d ^ 2 + M = (d ^ 2 - 1) + 24 * n by dsimp [M]; omega, h24_sq]
      exact ⟨r + n, by ring⟩
    have hcop24 : Nat.Coprime 24 d := by
      have h2 : Nat.Coprime 2 d := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
      have h3 : Nat.Coprime 3 d := Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)
      simpa [show (24 : ℕ) = 2 ^ 3 * 3 by norm_num] using (h2.pow_left 3).mul_left h3
    have hdvd_sum : 24 ∣ d + e := hcop24.dvd_of_dvd_mul_left hdvd24
    set s := (d + e) / 24
    have hs_eq : 24 * s = d + e := Nat.mul_div_cancel' hdvd_sum
    have hs1 : 1 ≤ s := by omega
    have hsum_le : d + e ≤ 24 * n := by
      have hnonneg : 0 ≤ ((d : ℤ) - 1) * ((e : ℤ) - 1) := mul_nonneg (by omega) (by omega)
      have hM_cast : (M : ℤ) = 24 * (n : ℤ) - 1 := by dsimp [M]; omega
      have hmul_z : (d : ℤ) * (e : ℤ) = 24 * (n : ℤ) - 1 := by
        zify at hde; rw [hde, hM_cast]
      nlinarith
    have hsN : s ≤ N := by omega
    have hk_eq : (((e : ℤ) - (d : ℤ) + 2) / 12) = 2 * (s : ℤ) - (q : ℤ) := by
      have hed : (e : ℤ) - (d : ℤ) + 2 = 12 * (2 * (s : ℤ) - (q : ℤ)) := by
        have : (d : ℤ) = 6 * (q : ℤ) + 1 := by exact_mod_cast hd_eq
        have : 24 * (s : ℤ) = (d : ℤ) + (e : ℤ) := by exact_mod_cast hs_eq
        linarith
      rw [hed, Int.mul_ediv_cancel_left _ (by decide)]
    set k : ℤ := (((e : ℤ) - (d : ℤ) + 2) / 12)
    have h12_sub : 12 * (s : ℤ) - (6 * k - 1) = d := by
      rw [hk_eq]
      have : (d : ℤ) = 6 * (q : ℤ) + 1 := by exact_mod_cast hd_eq
      linarith
    have h12_add : 12 * (s : ℤ) + (6 * k - 1) = e := by
      have : 24 * (s : ℤ) = (d : ℤ) + (e : ℤ) := by exact_mod_cast hs_eq
      linarith
    have hk_lo : -2 * (s : ℤ) + 1 ≤ k := by omega
    have hk_hi : k ≤ 2 * (s : ℤ) := by omega
    have hpent_lt : pentagonal k < 6 * s ^ 2 := pentagonal_lt_six_mul_sq hs1 hk_lo hk_hi
    have hid := twenty_four_mul_six_sq_sub_pentagonal s k
    have hM_cast : (M : ℤ) = 24 * (n : ℤ) - 1 := by dsimp [M]; omega
    have hprod_eq : (d : ℤ) * (e : ℤ) = 24 * (n : ℤ) - 1 := by
      zify at hde; rw [hde, hM_cast]
    have heq_z : 6 * (s : ℤ) ^ 2 - (pentagonal k : ℤ) = (n : ℤ) := by
      rw [h12_sub, h12_add, hprod_eq] at hid
      omega
    dsimp only
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hs1, hsN⟩,
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, hk_lo, hk_hi, ?_⟩)
    change 6 * s ^ 2 - pentagonal k = n
    zify [hpent_lt.le]
    exact heq_z
  · intro sk hsk
    obtain ⟨hmem, hk_lo, hk_hi, heq⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hsk)
    obtain ⟨hs_mem, _⟩ := Finset.mem_product.mp hmem
    obtain ⟨hs1, hsN⟩ := Finset.mem_Icc.mp hs_mem
    have hpent_lt := pentagonal_lt_six_mul_sq hs1 hk_lo hk_hi
    have heq_z : 6 * (sk.1 : ℤ) ^ 2 - (pentagonal sk.2 : ℤ) = (n : ℤ) := by
      zify [hpent_lt.le] at heq
      exact heq
    have hid := twenty_four_mul_six_sq_sub_pentagonal sk.1 sk.2
    rw [heq_z] at hid
    set dz : ℤ := 12 * (sk.1 : ℤ) - (6 * sk.2 - 1)
    set ez : ℤ := 12 * (sk.1 : ℤ) + (6 * sk.2 - 1)
    have hdz1 : 1 ≤ dz := by omega
    have hez1 : 1 ≤ ez := by omega
    set d := dz.toNat
    set e := ez.toNat
    have hd_cast : (d : ℤ) = dz := Int.toNat_of_nonneg (by omega)
    have he_cast : (e : ℤ) = ez := Int.toNat_of_nonneg (by omega)
    have hM_cast : (M : ℤ) = 24 * (n : ℤ) - 1 := by dsimp [M]; omega
    have hmul : d * e = M := by
      zify
      rw [hd_cast, he_cast, hM_cast]
      exact hid.symm
    have hd3 : d % 3 = 1 := by omega
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨⟨e, hmul.symm⟩, by dsimp [M]; omega⟩, hd3⟩)
  · intro d hd
    obtain ⟨hd_mem, hd3⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hd)
    obtain ⟨hd_dvd, _⟩ := Nat.mem_divisors.mp hd_mem
    have hM0 : M ≠ 0 := by dsimp [M]; omega
    set e := M / d
    have hde : d * e = M := Nat.mul_div_cancel' hd_dvd
    have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hd_dvd (Nat.pos_of_ne_zero hM0)
    have he1 : 1 ≤ e := by
      by_contra he0
      have : e = 0 := Nat.lt_one_iff.mp (Nat.not_le.mp he0)
      rw [this, mul_zero] at hde
      exact hM0 hde.symm
    have hd_odd : d % 2 = 1 := by
      by_contra h0
      have hd2 : 2 ∣ d := by omega
      have : 2 ∣ M := dvd_trans hd2 hd_dvd
      dsimp [M] at this
      omega
    have hd6 : d % 6 = 1 := by omega
    set q := d / 6
    have hd_eq : d = 6 * q + 1 := by omega
    have hdvd24 : 24 ∣ d * (d + e) := by
      have hmul : d * (d + e) = d ^ 2 + M := by rw [mul_add, hde, ← sq]
      have hsq : d ^ 2 - 1 = 12 * q * (3 * q + 1) := by
        zify [show 1 ≤ d ^ 2 by nlinarith]
        rw [hd_eq]; push_cast; ring
      have h2_q : 2 ∣ q * (3 * q + 1) := by
        rcases Nat.even_or_odd q with ⟨t, ht⟩ | ⟨t, ht⟩
        · exact ⟨t * (3 * q + 1), by rw [ht]; ring⟩
        · exact ⟨q * (3 * t + 2), by rw [ht]; ring⟩
      obtain ⟨r, hr⟩ := h2_q
      have h24_sq : d ^ 2 - 1 = 24 * r := by
        calc d ^ 2 - 1 = 12 * (q * (3 * q + 1)) := by rw [hsq]; ring
          _ = 12 * (2 * r) := by rw [hr]
          _ = 24 * r := by ring
      have hd2_ge : 1 ≤ d ^ 2 := by nlinarith
      rw [hmul, show d ^ 2 + M = (d ^ 2 - 1) + 24 * n by dsimp [M]; omega, h24_sq]
      exact ⟨r + n, by ring⟩
    have hcop24 : Nat.Coprime 24 d := by
      have h2 : Nat.Coprime 2 d := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
      have h3 : Nat.Coprime 3 d := Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)
      simpa [show (24 : ℕ) = 2 ^ 3 * 3 by norm_num] using (h2.pow_left 3).mul_left h3
    set s := (d + e) / 24
    have hs_eq : 24 * s = d + e := Nat.mul_div_cancel' (hcop24.dvd_of_dvd_mul_left hdvd24)
    have hk_eq : (((e : ℤ) - (d : ℤ) + 2) / 12) = 2 * (s : ℤ) - (q : ℤ) := by
      have hed : (e : ℤ) - (d : ℤ) + 2 = 12 * (2 * (s : ℤ) - (q : ℤ)) := by
        have : (d : ℤ) = 6 * (q : ℤ) + 1 := by exact_mod_cast hd_eq
        have : 24 * (s : ℤ) = (d : ℤ) + (e : ℤ) := by exact_mod_cast hs_eq
        linarith
      rw [hed, Int.mul_ediv_cancel_left _ (by decide)]
    dsimp only
    rw [hk_eq]
    have hdz : 12 * (s : ℤ) - (6 * (2 * (s : ℤ) - (q : ℤ)) - 1) = (d : ℤ) := by
      have : (d : ℤ) = 6 * (q : ℤ) + 1 := by exact_mod_cast hd_eq
      linarith
    rw [hdz, Int.toNat_natCast]
  · intro sk hsk
    obtain ⟨hmem, hk_lo, hk_hi, heq⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hsk)
    obtain ⟨hs_mem, _⟩ := Finset.mem_product.mp hmem
    obtain ⟨hs1, _⟩ := Finset.mem_Icc.mp hs_mem
    have hpent_lt := pentagonal_lt_six_mul_sq hs1 hk_lo hk_hi
    have heq_z : 6 * (sk.1 : ℤ) ^ 2 - (pentagonal sk.2 : ℤ) = (n : ℤ) := by
      zify [hpent_lt.le] at heq
      exact heq
    have hid := twenty_four_mul_six_sq_sub_pentagonal sk.1 sk.2
    rw [heq_z] at hid
    set dz : ℤ := 12 * (sk.1 : ℤ) - (6 * sk.2 - 1)
    set ez : ℤ := 12 * (sk.1 : ℤ) + (6 * sk.2 - 1)
    set d := dz.toNat
    set e := ez.toNat
    have hd_cast : (d : ℤ) = dz := Int.toNat_of_nonneg (by omega)
    have he_cast : (e : ℤ) = ez := Int.toNat_of_nonneg (by omega)
    have hM_cast : (M : ℤ) = 24 * (n : ℤ) - 1 := by dsimp [M]; omega
    have hmul : d * e = M := by
      zify
      rw [hd_cast, he_cast, hM_cast]
      exact hid.symm
    have hd_pos : 0 < d := by omega
    have hdiv_eq : M / d = e := by rw [← hmul, Nat.mul_div_cancel_left _ hd_pos]
    dsimp only
    rw [hdiv_eq]
    ext
    · change (d + e) / 24 = sk.1
      have h24 : d + e = 24 * sk.1 := by
        zify; rw [hd_cast, he_cast]; ring
      rw [h24, Nat.mul_div_cancel_left _ (by decide)]
    · change (((e : ℤ) - (d : ℤ) + 2) / 12) = sk.2
      rw [hd_cast, he_cast]
      have h12 : ez - dz + 2 = 12 * sk.2 := by dsimp [dz, ez]; ring
      rw [h12, Int.mul_ediv_cancel_left _ (by decide)]

private def lhsShifts (N : ℕ) : Finset (ℤ × (ℕ × ℤ)) :=
  ((Finset.Icc (-2 * (N : ℤ)) (N : ℤ)) ×ˢ
    (Finset.Icc 1 N ×ˢ Finset.Icc (-2 * (N : ℤ) + 1) (2 * (N : ℤ)))).filter
    fun tsk ↦ -2 * (tsk.2.1 : ℤ) + 1 ≤ tsk.2.2 ∧ tsk.2.2 ≤ 2 * (tsk.2.1 : ℤ) ∧
      6 * (tsk.2.1 : ℤ) ^ 2 + 3 * tsk.1 * tsk.2.2 + (pentagonal tsk.1 : ℤ) = (N : ℤ)

/-- Modulo-`2` shift decomposition of `coeff N (pentagonalSeries (ZMod 2) * divPsiSeriesZ2)`. -/
lemma coeff_lhs_eq_pos_add_neg {N : ℕ} (hN : 1 ≤ N) :
    coeff N (pentagonalSeries (ZMod 2) * divPsiSeriesZ2) =
      (((uPosSet N).filter fun x ↦ x.2 ≤ 2 * (x.1.2 : ℤ)).card : ZMod 2) +
        (((uNegSet N).filter fun x ↦ -2 * (x.1.2 : ℤ) + 1 ≤ x.2).card : ZMod 2) := by
  set B : ℤ := 24 * (N : ℤ) + 5
  set I₁ : Finset ℤ := Finset.Icc (-B) B
  set I₂ : Finset (ℕ × ℤ) :=
    (Finset.Icc 1 N ×ˢ Finset.Icc (-2 * (N : ℤ) + 1) (2 * (N : ℤ))).filter
      fun sk ↦ -2 * (sk.1 : ℤ) + 1 ≤ sk.2 ∧ sk.2 ≤ 2 * (sk.1 : ℤ)
  set w₂ : ℕ × ℤ → ℕ := fun sk ↦ 6 * sk.1 ^ 2 - pentagonal sk.2
  have hf : ∀ m ≤ N, coeff m (pentagonalSeries (ZMod 2)) =
      ((I₁.filter fun r ↦ pentagonal r = m).card : ZMod 2) := by
    intro m hm
    have hmap : coeff m (pentagonalSeries (ZMod 2)) =
        ((coeff m (pentagonalSeries ℤ) : ℤ) : ZMod 2) := by
      rw [← map_pentagonalSeries (Int.castRingHom (ZMod 2)), coeff_map]; rfl
    rw [hmap]
    have hcard := coeff_pentagonalSeries_zmod2_card (B := B) (m := m) fun r hr ↦ by
      have habs := abs_le_of_pentagonal_le (hr ▸ hm)
      exact ⟨by omega, by omega⟩
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, ← ZMod.intCast_eq_intCast_iff] at hcard
    simpa only [Int.cast_natCast] using hcard
  have hg : ∀ m ≤ N, coeff m divPsiSeriesZ2 =
      ((I₂.filter fun sk ↦ w₂ sk = m).card : ZMod 2) := by
    intro m hm
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · rw [coeff_divPsiSeriesZ2, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      have hempty : I₂.filter (fun sk ↦ w₂ sk = 0) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro sk hsk
        obtain ⟨hmem, hk1, hk2⟩ := Finset.mem_filter.mp hsk
        have hs1 := (Finset.mem_Icc.mp (Finset.mem_product.mp hmem).1).1
        have hlt := pentagonal_lt_six_mul_sq hs1 hk1 hk2
        dsimp [w₂]
        omega
      rw [hempty, Finset.card_empty, Nat.cast_zero]
    · rw [coeff_divPsiSeriesZ2, ite_eq_right_iff.mpr fun h ↦ absurd h hm_pos.ne',
        card_divisors_mod_three_eq_one_eq_card_pent hm_pos hm]
      congr 2
      ext ⟨s, k⟩
      simp only [I₂, w₂, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      tauto
  rw [coeff_mul_zmod2_card_filter I₁ I₂ pentagonal w₂ _ _ N hf hg]
  set S_LHS := (I₁ ×ˢ I₂).filter fun msk : ℤ × (ℕ × ℤ) ↦
    pentagonal msk.1 + w₂ msk.2 = N
  have hshift : S_LHS.card = (lhsShifts N).card := by
    refine Finset.card_nbij'
      (fun msk ↦ (msk.1 - msk.2.2, msk.2))
      (fun tsk ↦ (tsk.2.2 + tsk.1, tsk.2)) ?_ ?_ ?_ ?_
    · intro msk hmsk
      obtain ⟨hmem, heq⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hmsk)
      obtain ⟨hm_mem, hsk_mem⟩ := Finset.mem_product.mp hmem
      obtain ⟨hsk_box, hk_lo, hk_hi⟩ := Finset.mem_filter.mp hsk_mem
      obtain ⟨hs_mem, hk_box⟩ := Finset.mem_product.mp hsk_box
      have hs1 := (Finset.mem_Icc.mp hs_mem).1
      have hpent_lt := pentagonal_lt_six_mul_sq hs1 hk_lo hk_hi
      set t : ℤ := msk.1 - msk.2.2
      have hm_eq : msk.1 = msk.2.2 + t := by ring
      have heq_z : 6 * (msk.2.1 : ℤ) ^ 2 + 3 * t * msk.2.2 + (pentagonal t : ℤ) = (N : ℤ) := by
        have hdiff := pentagonal_add_sub_pentagonal msk.2.2 t
        rw [← hm_eq] at hdiff
        have heq' : (pentagonal msk.1 : ℤ) + (6 * (msk.2.1 : ℤ) ^ 2 - (pentagonal msk.2.2 : ℤ)) =
            (N : ℤ) := by
          dsimp [w₂] at heq
          zify [hpent_lt.le] at heq ⊢
          exact heq
        linarith
      have ht_bounds : -2 * (N : ℤ) ≤ t ∧ t ≤ (N : ℤ) := by
        rcases lt_trichotomy t 0 with ht_neg | ht0 | ht_pos
        · set u := (-t).toNat
          have hu1 : 1 ≤ u := by omega
          have hu_eq : t = -(u : ℤ) := by omega
          rw [hu_eq] at heq_z
          have heq_u : 6 * (msk.2.1 : ℤ) ^ 2 - 3 * (u : ℤ) * msk.2.2 +
              (pentagonal (-(u : ℤ)) : ℤ) = (N : ℤ) := by
            have : 3 * -(u : ℤ) * msk.2.2 = -(3 * (u : ℤ) * msk.2.2) := by ring
            linarith
          have hb := neg_box_bounds hu1 hs1 hk_hi heq_u
          omega
        · omega
        · have hb := pos_box_bounds (t := t.toNat) (s := msk.2.1) (by omega) hs1 hk_lo (by
            simpa [Int.toNat_of_nonneg (by omega : 0 ≤ t)] using heq_z)
          omega
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ht_bounds, hsk_box⟩,
          hk_lo, hk_hi, heq_z⟩)
    · intro tsk htsk
      obtain ⟨hmem, hk_lo, hk_hi, heq⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp htsk)
      obtain ⟨ht_mem, hsk_box⟩ := Finset.mem_product.mp hmem
      obtain ⟨hs_mem, hk_box⟩ := Finset.mem_product.mp hsk_box
      have ht_icc := Finset.mem_Icc.mp ht_mem
      have hk_icc := Finset.mem_Icc.mp hk_box
      have hs1 := (Finset.mem_Icc.mp hs_mem).1
      have hpent_lt := pentagonal_lt_six_mul_sq hs1 hk_lo hk_hi
      have hdiff := pentagonal_add_sub_pentagonal tsk.2.2 tsk.1
      have hm_box : tsk.2.2 + tsk.1 ∈ I₁ := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have heq_n : pentagonal (tsk.2.2 + tsk.1) + w₂ tsk.2 = N := by
        dsimp [w₂]
        zify [hpent_lt.le]
        linarith
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hm_box, Finset.mem_filter.mpr ⟨hsk_box, hk_lo, hk_hi⟩⟩, heq_n⟩)
    · intro msk _; exact Prod.ext (by dsimp only; ring) rfl
    · intro tsk _; exact Prod.ext (by dsimp only; ring) rfl
  rw [hshift]
  set T0 := (lhsShifts N).filter fun x ↦ x.1 = 0
  set Tpos := (lhsShifts N).filter fun x ↦ 0 < x.1
  set Tneg := (lhsShifts N).filter fun x ↦ x.1 < 0
  have hpart : (lhsShifts N).card = T0.card + Tpos.card + Tneg.card := by
    have hsplit1 : lhsShifts N = (T0 ∪ Tpos) ∪ Tneg := by
      ext x
      simp only [T0, Tpos, Tneg, Finset.mem_union, Finset.mem_filter]
      refine ⟨fun hx ↦ ?_, by rintro ((h | h) | h) <;> exact h.1⟩
      rcases lt_trichotomy x.1 0 with hlt | heq | hgt
      · exact Or.inr ⟨hx, hlt⟩
      · exact Or.inl (Or.inl ⟨hx, heq⟩)
      · exact Or.inl (Or.inr ⟨hx, hgt⟩)
    have hd1 : Disjoint T0 Tpos := Finset.disjoint_left.mpr fun x h1 h2 ↦ by
      simp only [T0, Tpos, Finset.mem_filter] at h1 h2; omega
    have hd2 : Disjoint (T0 ∪ Tpos) Tneg := Finset.disjoint_left.mpr fun x h1 h2 ↦ by
      simp only [T0, Tpos, Tneg, Finset.mem_union, Finset.mem_filter] at h1 h2
      rcases h1 with h1 | h1 <;> omega
    rw [hsplit1, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
  have hT0_even : Even T0.card := by
    let f : ℤ × (ℕ × ℤ) → ℤ × (ℕ × ℤ) := fun x ↦ (x.1, (x.2.1, 1 - x.2.2))
    have hmod := even_card_of_involutive T0 f (fun x hx ↦ ?_) (fun x _ ↦ ?_)
    · have hfix : T0.filter (fun x ↦ f x = x) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro x _ hfx
        have hk : 1 - x.2.2 = x.2.2 := congrArg (fun y ↦ y.2.2) hfx
        omega
      rw [hfix, Finset.card_empty, Nat.ModEq] at hmod
      exact Nat.even_iff.mpr (by simpa using hmod)
    · obtain ⟨hx_mem, hx0⟩ := Finset.mem_filter.mp hx
      obtain ⟨hbox, hk_lo, hk_hi, heq⟩ := Finset.mem_filter.mp hx_mem
      obtain ⟨ht_box, hsk_box⟩ := Finset.mem_product.mp hbox
      obtain ⟨hs_box, _⟩ := Finset.mem_product.mp hsk_box
      have hs_icc := Finset.mem_Icc.mp hs_box
      dsimp only [f]
      have hk1 : -2 * (x.2.1 : ℤ) + 1 ≤ 1 - x.2.2 := by omega
      have hk2 : 1 - x.2.2 ≤ 2 * (x.2.1 : ℤ) := by omega
      have hk_loN : -2 * (N : ℤ) + 1 ≤ 1 - x.2.2 := by omega
      have hk_hiN : 1 - x.2.2 ≤ 2 * (N : ℤ) := by omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ht_box,
        Finset.mem_product.mpr ⟨hs_box, Finset.mem_Icc.mpr ⟨hk_loN, hk_hiN⟩⟩⟩,
        hk1, hk2, ?_⟩, hx0⟩
      rw [hx0] at heq ⊢
      dsimp only
      linarith
    · ext <;> dsimp only [f]; ring
  have hTpos_eq : Tpos.card = ((uPosSet N).filter fun x ↦ x.2 ≤ 2 * (x.1.2 : ℤ)).card := by
    refine Finset.card_nbij' (fun x ↦ ((x.1.toNat, x.2.1), x.2.2))
      (fun y ↦ ((y.1.1 : ℤ), (y.1.2, y.2))) ?_ ?_ ?_ ?_
    · intro x hx
      obtain ⟨hx_mem, hx_pos⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
      obtain ⟨hbox, hk_lo, hk_hi, heq⟩ := Finset.mem_filter.mp hx_mem
      obtain ⟨ht_box, hsk_box⟩ := Finset.mem_product.mp hbox
      obtain ⟨hs_box, _⟩ := Finset.mem_product.mp hsk_box
      have hs1 := (Finset.mem_Icc.mp hs_box).1
      have ht_cast : ((x.1.toNat : ℕ) : ℤ) = x.1 := Int.toNat_of_nonneg hx_pos.le
      rw [← ht_cast] at heq
      have ht1 : 1 ≤ x.1.toNat := by omega
      have hb := pos_box_bounds ht1 hs1 hk_lo heq
      dsimp only
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ht1, hb.1⟩,
            Finset.mem_Icc.mpr ⟨hs1, hb.2.1⟩⟩,
            Finset.mem_Icc.mpr ⟨hb.2.2.1, hb.2.2.2⟩⟩, hk_lo, heq⟩, hk_hi⟩)
    · intro y hy
      obtain ⟨hy_mem, hk_hi⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hy)
      obtain ⟨hbox, hk_lo, heq⟩ := Finset.mem_filter.mp hy_mem
      obtain ⟨hts_box, _⟩ := Finset.mem_product.mp hbox
      obtain ⟨ht_box, hs_box⟩ := Finset.mem_product.mp hts_box
      have ht_icc := Finset.mem_Icc.mp ht_box
      have hs_icc := Finset.mem_Icc.mp hs_box
      have h1 : -2 * (N : ℤ) ≤ (y.1.1 : ℤ) := by omega
      have h2 : (y.1.1 : ℤ) ≤ (N : ℤ) := by omega
      have hk1 : -2 * (N : ℤ) + 1 ≤ y.2 := by omega
      have hk2 : y.2 ≤ 2 * (N : ℤ) := by omega
      have hy1_pos : (0 : ℤ) < (y.1.1 : ℤ) := by omega
      dsimp only
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨h1, h2⟩,
          Finset.mem_product.mpr ⟨hs_box, Finset.mem_Icc.mpr ⟨hk1, hk2⟩⟩⟩,
          hk_lo, hk_hi, heq⟩, hy1_pos⟩)
    · intro x hx
      obtain ⟨_, hx_pos⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
      exact Prod.ext (Int.toNat_of_nonneg hx_pos.le) (Prod.ext rfl rfl)
    · intro y _; rfl
  have hTneg_eq : Tneg.card = ((uNegSet N).filter fun x ↦ -2 * (x.1.2 : ℤ) + 1 ≤ x.2).card := by
    refine Finset.card_nbij' (fun x ↦ (((-x.1).toNat, x.2.1), x.2.2))
      (fun y ↦ (-(y.1.1 : ℤ), (y.1.2, y.2))) ?_ ?_ ?_ ?_
    · intro x hx
      obtain ⟨hx_mem, hx_neg⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
      obtain ⟨hbox, hk_lo, hk_hi, heq⟩ := Finset.mem_filter.mp hx_mem
      obtain ⟨ht_box, hsk_box⟩ := Finset.mem_product.mp hbox
      obtain ⟨hs_box, _⟩ := Finset.mem_product.mp hsk_box
      have hs1 := (Finset.mem_Icc.mp hs_box).1
      set u := (-x.1).toNat
      have hu1 : 1 ≤ u := by omega
      have hu_eq : x.1 = -(u : ℤ) := by omega
      rw [hu_eq] at heq
      have heq_u : 6 * (x.2.1 : ℤ) ^ 2 - 3 * (u : ℤ) * x.2.2 +
          (pentagonal (-(u : ℤ)) : ℤ) = (N : ℤ) := by
        have : 3 * -(u : ℤ) * x.2.2 = -(3 * (u : ℤ) * x.2.2) := by ring
        linarith
      have hb := neg_box_bounds hu1 hs1 hk_hi heq_u
      dsimp only
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hu1, hb.1⟩,
            Finset.mem_Icc.mpr ⟨hs1, hb.2.1⟩⟩,
            Finset.mem_Icc.mpr ⟨hb.2.2.1, hb.2.2.2⟩⟩, hk_hi, heq_u⟩, hk_lo⟩)
    · intro y hy
      obtain ⟨hy_mem, hk_lo⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hy)
      obtain ⟨hbox, hk_hi, heq⟩ := Finset.mem_filter.mp hy_mem
      obtain ⟨hus_box, _⟩ := Finset.mem_product.mp hbox
      obtain ⟨hu_box, hs_box⟩ := Finset.mem_product.mp hus_box
      have hu_icc := Finset.mem_Icc.mp hu_box
      have hs_icc := Finset.mem_Icc.mp hs_box
      have hb_neg := neg_box_bounds hu_icc.1 hs_icc.1 hk_hi heq
      have hT_box : -(y.1.1 : ℤ) ∈ Finset.Icc (-2 * (N : ℤ)) (N : ℤ) :=
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hsn : y.1.2 ≤ N := by
        have hid2 := twenty_four_mul_six_sq_sub_pentagonal y.1.2 y.2
        have h1 : 1 ≤ 12 * (y.1.2 : ℤ) - (6 * y.2 - 1) := by omega
        have h2 : 1 ≤ 12 * (y.1.2 : ℤ) + (6 * y.2 - 1) := by omega
        have hlt_z : (pentagonal y.2 : ℤ) < 6 * (y.1.2 : ℤ) ^ 2 := by
          exact_mod_cast pentagonal_lt_six_mul_sq hs_icc.1 hk_lo hk_hi
        have hm1 : 1 ≤ 6 * (y.1.2 : ℤ) ^ 2 - (pentagonal y.2 : ℤ) := by omega
        have hmN : 6 * (y.1.2 : ℤ) ^ 2 - (pentagonal y.2 : ℤ) ≤ (N : ℤ) := by
          have hdiff := pentagonal_add_sub_pentagonal y.2 (-(y.1.1 : ℤ))
          have hm_nn : 0 ≤ (pentagonal (y.2 + -(y.1.1 : ℤ)) : ℤ) := Int.natCast_nonneg _
          have hmul_neg : 3 * -(y.1.1 : ℤ) * y.2 = -(3 * (y.1.1 : ℤ) * y.2) := by ring
          linarith
        have hsum24 : (12 * (y.1.2 : ℤ) - (6 * y.2 - 1)) + (12 * (y.1.2 : ℤ) + (6 * y.2 - 1)) ≤
            (12 * (y.1.2 : ℤ) - (6 * y.2 - 1)) * (12 * (y.1.2 : ℤ) + (6 * y.2 - 1)) + 1 := by
          nlinarith
        omega
      have hk1 : -2 * (N : ℤ) + 1 ≤ y.2 := by omega
      have hk2 : y.2 ≤ 2 * (N : ℤ) := by omega
      have hy_neg : -(y.1.1 : ℤ) < 0 := by omega
      dsimp only
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hT_box, Finset.mem_product.mpr
          ⟨Finset.mem_Icc.mpr ⟨hs_icc.1, hsn⟩, Finset.mem_Icc.mpr ⟨hk1, hk2⟩⟩⟩,
          hk_lo, hk_hi, ?_⟩, hy_neg⟩)
      have : 3 * -(y.1.1 : ℤ) * y.2 = -(3 * (y.1.1 : ℤ) * y.2) := by ring
      linarith
    · intro x hx
      obtain ⟨_, hx_neg⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
      exact Prod.ext (by dsimp only; omega) (Prod.ext rfl rfl)
    · intro y hy
      exact Prod.ext (Prod.ext (by dsimp only; omega) rfl) rfl
  obtain ⟨m, hm⟩ := hT0_even
  rw [hpart, hTpos_eq, hTneg_eq, Nat.cast_add, Nat.cast_add, hm, ← two_mul, Nat.cast_mul,
    ZMod.natCast_self, zero_mul, zero_add]

end Papers.arxiv_2610_20135
