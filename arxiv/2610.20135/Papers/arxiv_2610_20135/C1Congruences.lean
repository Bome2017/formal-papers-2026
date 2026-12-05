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

public import Papers.arxiv_2610_20135.Defs

import PaperLib.NumberTheory.QSeries.RamanujanTheta
import PaperLib.NumberTheory.QSeries.TwoDissection
import Papers.arxiv_2610_20135.GeneratingFunctions
import Papers.arxiv_2610_20135.QuadraticPrelims
import Papers.arxiv_2610_20135.SquareClassSets

/-!
# Modulo-$4$ Characterization for $c_1(n)$

Formalization of the modulo-$4$ classification lemma of Section 2 (`\label{L:CC}`) of
`UnimodalcongruenceBL.tex` (`arXiv:2610.20135`):

* `lemma_CC` and `c1_modEq_two_iff_mem_S2Set`: mod-4 characterization
  `c1 n ≡ 2 [ZMOD 4] ↔ 6 * n + 1 ∈ S2SetEps 1` (and `∈ S2Set`) via $2$-dissections of Ramanujan
  theta functions and Eisenstein binary quadratic forms (`D3`).

## Main declarations

* `lemma_CC`, `c1_modEq_two_iff_mem_S2Set`: mod-4 classification of `c1 n`.

## Source correspondence

Section 2 (`\label{L:CC}`) of `UnimodalcongruenceBL.tex`
(`arXiv:2610.20135`).
-/

public section

namespace Papers.arxiv_2610_20135

open PowerSeries QAnalogue
open scoped PowerSeries.WithPiTopology NumberTheorySymbols

/-! ### Mod-4 Classification of `c_1(n)` (`\label{L:CC}`) -/

private theorem chiNeg3_eq (d : ℕ) :
    chiNeg3 d = if d % 3 = 0 then 0 else if d % 3 = 1 then 1 else -1 := rfl

private theorem d3_eq (n : ℕ) : D3 n = ∑ d ∈ n.divisors, chiNeg3 d := rfl

private theorem zmod4_natCast_succ_of_mod {k r : ℕ} (hr : (k + 1) % 4 = r) :
    ((k + 1 : ℤ) : ZMod 4) = (r : ZMod 4) := by
  simpa [hr] using (ZMod.natCast_mod (k + 1) 4).symm

private theorem chiNeg3_mul (a b : ℕ) : chiNeg3 (a * b) = chiNeg3 a * chiNeg3 b := by
  have ha : a % 3 < 3 := Nat.mod_lt a (by decide)
  have hb : b % 3 < 3 := Nat.mod_lt b (by decide)
  rw [chiNeg3_eq, chiNeg3_eq, chiNeg3_eq, Nat.mul_mod]
  interval_cases h1 : a % 3 <;> interval_cases h2 : b % 3 <;> decide

private theorem D3_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    D3 (p ^ k) =
      if p % 3 = 0 then 1 else if p % 3 = 1 then (k + 1 : ℤ) else if Even k then 1 else 0 := by
  rw [d3_eq, Nat.sum_divisors_prime_pow hp]
  have hpow_val : ∀ j : ℕ, chiNeg3 (p ^ j) = chiNeg3 p ^ j := fun j ↦ by
    induction j with
    | zero => simp [chiNeg3_eq]
    | succ j ih => rw [pow_succ', pow_succ', ← ih, chiNeg3_mul]
  simp_rw [hpow_val]
  by_cases hp0 : p % 3 = 0
  · have hcp : chiNeg3 p = 0 := by simp [chiNeg3_eq, hp0]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hp0 h, Finset.sum_range_succ']; simp [hcp]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp0]
    by_cases hp1 : p % 3 = 1
    · have hcp : chiNeg3 p = 1 := by simp [chiNeg3_eq, hp1]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hp1 h]; simp [hcp]
    · have hcp : chiNeg3 p = -1 := by simp [chiNeg3_eq, hp0, hp1]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp1, hcp]; exact sum_range_neg_one_pow k

private theorem D3_modEq_two_iff_of_mod3_one_of_mod8 {N : ℕ} (hN3 : N % 3 = 1)
    (hN8 : N % 8 = 5 ∨ N % 8 = 7) :
    D3 N ≡ 2 [ZMOD 4] ↔ N ∈ S2SetEps 1 := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    have hN0 : N ≠ 0 := by omega
    have hN2 : 1 < N := by omega
    have hN_odd : Odd N := Nat.odd_iff.mpr (by omega)
    set p : ℕ := N.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hp_dvd : p ∣ N := Nat.minFac_dvd N
    have hp_odd : Odd p := hN_odd.of_dvd_nat hp_dvd
    have hp2 : p ≠ 2 := fun h ↦ by rw [h] at hp_odd; exact absurd hp_odd (by decide)
    have hp3 : p ≠ 3 := fun h ↦ by rw [h] at hp_dvd; omega
    have hp3_ne0 : p % 3 ≠ 0 := fun h ↦
      hp3 ((hp.dvd_iff_eq (by decide)).mp (Nat.dvd_of_mod_eq_zero h))
    set k : ℕ := N.factorization p
    have hk_pos : 1 ≤ k := (hp.dvd_iff_one_le_factorization hN0).mp hp_dvd
    set m : ℕ := ordCompl[p] N
    have hdecomp : N = p ^ k * m := (Nat.ordProj_mul_ordCompl_eq_self N p).symm
    have hpow0 : p ^ k ≠ 0 := pow_ne_zero k hp.ne_zero
    have hm1 : 1 ≤ m := Nat.ordCompl_pos p hN0
    have hm0 : m ≠ 0 := by omega
    have hpm : ¬ p ∣ m := Nat.not_dvd_ordCompl hp hN0
    have hcop : (p ^ k).Coprime m := (hp.coprime_iff_not_dvd.mpr hpm).pow_left k
    have hm_odd : Odd m := hN_odd.of_dvd_nat ⟨p ^ k, by linarith [hdecomp]⟩
    have hm3_ndvd : ¬ 3 ∣ m := fun h3m ↦ by
      have : 3 ∣ N := dvd_trans h3m ⟨p ^ k, by linarith [hdecomp]⟩; omega
    have hm_lt : m < N := by
      rw [hdecomp]; exact lt_mul_of_one_lt_left hm1 (Nat.one_lt_pow (by omega) hp.one_lt)
    have heven_mods : Even k → m % 3 = 1 ∧ (m % 8 = 5 ∨ m % 8 = 7) := by
      rintro ⟨t, ht⟩
      have hpk8 : (p ^ k) % 8 = 1 := by
        rw [ht, ← two_mul, pow_mul, Nat.pow_mod]; rw [Nat.odd_iff] at hp_odd
        rcases (by omega : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7) with h | h | h | h <;>
          simp [Nat.pow_mod, h]
      have hpk3 : (p ^ k) % 3 = 1 := by
        rw [ht, ← two_mul, pow_mul, Nat.pow_mod]
        rcases (by omega : p % 3 = 1 ∨ p % 3 = 2) with h | h <;> simp [Nat.pow_mod, h]
      have hmul3 : N % 3 = ((p ^ k % 3) * (m % 3)) % 3 := by rw [hdecomp, Nat.mul_mod]
      have hmul8 : N % 8 = ((p ^ k % 8) * (m % 8)) % 8 := by rw [hdecomp, Nat.mul_mod]
      rw [hpk3] at hmul3; rw [hpk8] at hmul8; exact ⟨by omega, by omega⟩
    have hD3_eq : D3 N = (if p % 3 = 1 then (k + 1 : ℤ) else if Even k then 1 else 0) * D3 m := by
      rw [d3_eq N, hdecomp, sum_divisors_mul_of_mul chiNeg3_mul hpow0 hm0 hcop,
        ← d3_eq (p ^ k), ← d3_eq m, D3_prime_pow hp k,
        ite_eq_right_iff.mpr fun h ↦ absurd h hp3_ne0]
    rw [hD3_eq, mem_S2SetEps_one_minFac_iff hN2]
    change (if p % 3 = 1 then (k + 1 : ℤ) else if Even k then 1 else 0) * D3 m ≡ 2 [ZMOD 4] ↔
      (J(-2 | p) = -1 ∧ k % 4 = 1 ∧ IsSquare m) ∨ (Even k ∧ m ∈ S2SetEps 1)
    clear_value p k m
    split_ifs with hp3_1 hk_even
    · rcases Nat.even_or_odd' k with ⟨t, hk_eq | hk_eq⟩
      · have hke : Even k := ⟨t, by omega⟩
        obtain ⟨hm3, hm8⟩ := heven_mods hke
        have hk_odd_z : ((k + 1 : ℤ) : ZMod 4) = 1 ∨ ((k + 1 : ℤ) : ZMod 4) = 3 := by
          rcases (by omega : t % 2 = 0 ∨ t % 2 = 1) with ht0 | ht1
          · exact Or.inl (zmod4_natCast_succ_of_mod (r := 1) (by omega))
          · exact Or.inr (zmod4_natCast_succ_of_mod (r := 3) (by omega))
        change (k + 1 : ℤ) * D3 m ≡ 2 [ZMOD (4 : ℕ)] ↔ _
        rw [← ZMod.intCast_eq_intCast_iff _ _ 4, Int.cast_mul, Int.cast_ofNat,
          zmod4_odd_mul_eq_two_iff hk_odd_z, show (2 : ZMod 4) = ((2 : ℤ) : ZMod 4) by decide,
          ZMod.intCast_eq_intCast_iff _ _ 4]
        change D3 m ≡ 2 [ZMOD 4] ↔ _
        rw [ih m hm_lt hm3 hm8]
        refine ⟨fun hm_mem ↦ Or.inr ⟨hke, hm_mem⟩, ?_⟩
        rintro (⟨_, hk1', _⟩ | ⟨_, hm_mem⟩)
        · omega
        · exact hm_mem
      · rcases Nat.even_or_odd' t with ⟨s, rfl | rfl⟩
        · have hk1 : k % 4 = 1 := by omega
          have hk2_z : ((k + 1 : ℤ) : ZMod 4) = 2 :=
            zmod4_natCast_succ_of_mod (r := 2) (by omega)
          change (k + 1 : ℤ) * D3 m ≡ 2 [ZMOD (4 : ℕ)] ↔ _
          rw [← ZMod.intCast_eq_intCast_iff _ _ 4, Int.cast_mul, Int.cast_ofNat, hk2_z,
            zmod4_two_mul_eq_two_iff, zmod4_eq_one_or_three_iff_odd,
            odd_D3_iff hm1 hm3_ndvd]
          refine ⟨fun hm_sq ↦ Or.inl ⟨?_, hk1, hm_sq⟩, ?_⟩
          · rcases hm_sq with ⟨r, hr⟩
            have hr_odd := Nat.Odd.of_mul_left (hr ▸ hm_odd); rw [Nat.odd_iff] at hr_odd
            have hr8 : (r * r) % 8 = 1 := by
              rcases (by omega : r % 8 = 1 ∨ r % 8 = 3 ∨ r % 8 = 5 ∨ r % 8 = 7)
                with h | h | h | h <;> simp [Nat.mul_mod, h]
            have hpk8 : (p ^ k) % 8 = p % 8 := by
              rw [show k = 4 * s + 1 by omega, pow_add, pow_one, pow_mul, Nat.mul_mod, Nat.pow_mod]
              rw [Nat.odd_iff] at hp_odd
              rcases (by omega : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7)
                with h | h | h | h <;> simp [Nat.pow_mod, h]
            have hN8' : N % 8 = p % 8 := by
              rw [hdecomp, Nat.mul_mod, hpk8, hr, hr8, mul_one, Nat.mod_mod]
            rw [jacobiSym_neg_two_prime_eq_neg_one_iff hp]; omega
          · rintro (⟨_, _, hm_sq⟩ | ⟨hk_ev, _⟩)
            · exact hm_sq
            · obtain ⟨u, hu⟩ := hk_ev; omega
        · have hk0_z : ((k + 1 : ℤ) : ZMod 4) = 0 :=
            zmod4_natCast_succ_of_mod (r := 0) (by omega)
          change (k + 1 : ℤ) * D3 m ≡ 2 [ZMOD (4 : ℕ)] ↔ _
          rw [← ZMod.intCast_eq_intCast_iff _ _ 4, Int.cast_mul, Int.cast_ofNat, hk0_z, zero_mul]
          refine ⟨fun h ↦ absurd h (by decide), ?_⟩
          rintro (⟨_, hk1', _⟩ | ⟨hk_ev, _⟩)
          · omega
          · obtain ⟨u, hu⟩ := hk_ev; omega
    · rw [one_mul]; obtain ⟨hm3, hm8⟩ := heven_mods hk_even
      rw [ih m hm_lt hm3 hm8]
      refine ⟨fun hm_mem ↦ Or.inr ⟨hk_even, hm_mem⟩, ?_⟩
      rintro (⟨_, hk1, _⟩ | ⟨_, hm_mem⟩)
      · obtain ⟨t, ht⟩ := hk_even; omega
      · exact hm_mem
    · rw [zero_mul]
      refine ⟨fun h ↦ absurd ((ZMod.intCast_eq_intCast_iff _ _ 4).mpr h) (by decide), ?_⟩
      rintro (⟨_, hk1, hm_sq⟩ | ⟨hk_ev, _⟩)
      · exfalso; rcases hm_sq with ⟨r, hr⟩
        have hr3 : r % 3 = 1 ∨ r % 3 = 2 := by
          have : ¬ 3 ∣ r := fun h3r ↦ hm3_ndvd (hr ▸ dvd_mul_of_dvd_left h3r r); omega
        have hm3 : m % 3 = 1 := by
          rw [hr, Nat.mul_mod]; rcases hr3 with h | h <;> simp [h]
        have hpk3 : (p ^ k) % 3 = 2 := by
          obtain ⟨t, ht⟩ := Nat.odd_iff.mpr (by omega : k % 2 = 1)
          have hp3' : p % 3 = 2 := by omega
          have hp2_3 : p ^ 2 % 3 = 1 := by rw [Nat.pow_mod, hp3']
          rw [ht, pow_add, pow_one, pow_mul, Nat.mul_mod, Nat.pow_mod (p ^ 2), hp2_3, hp3']
          norm_num
        have hN3' : N % 3 = 2 := by rw [hdecomp, Nat.mul_mod, hpk3, hm3]
        omega
      · exact absurd hk_ev hk_even

private theorem zmod4_ramanujanPhi_sq : ramanujanPhi (ZMod 4) ^ 2 = 1 := by
  set f : (ZMod 4)⟦X⟧ := ramanujanPhi (ZMod 4) - 1
  have hf_coeff : ∀ n : ℕ, coeff n f = 0 ∨ coeff n f = 2 := fun n ↦ by
    rw [map_sub, coeff_ramanujanPhi, coeff_one]
    by_cases hn0 : n = 0
    · simp [hn0]
    · simp only [hn0, ↓reduceIte, sub_zero]; split_ifs <;> simp
  have h2f : (2 : ℕ) • f = 0 := by
    ext n; rw [map_nsmul, map_zero]; rcases hf_coeff n with h | h <;> rw [h] <;> decide
  have hf2 : f ^ 2 = 0 := by
    ext n; rw [sq, coeff_mul, map_zero]
    refine Finset.sum_eq_zero fun ij _ ↦ ?_
    rcases hf_coeff ij.1 with h1 | h1 <;> rcases hf_coeff ij.2 with h2 | h2 <;>
      rw [h1, h2] <;> decide
  have hphi : ramanujanPhi (ZMod 4) = 1 + f := by simp [f]
  rw [hphi]
  calc (1 + f) ^ 2 = 1 + (2 : ℕ) • f + f ^ 2 := by rw [add_sq, two_nsmul]; ring
    _ = 1 := by rw [h2f, hf2, add_zero, add_zero]

private theorem zmod4_two_nsmul_ramanujanPhi :
    (2 : ℕ) • ramanujanPhi (ZMod 4) = (2 : ℕ) • (1 : (ZMod 4)⟦X⟧) := by
  refine two_nsmul_eq_of_map_zmod2_zmod4 ?_
  rw [map_ramanujanPhi, map_one]; ext n; rw [coeff_ramanujanPhi, coeff_one]
  by_cases hn0 : n = 0
  · simp [hn0]
  · simp only [hn0, ↓reduceIte]; split_ifs <;> decide

private theorem ring_helper_zmod4 {R : Type*} [CommRing R]
    (h4 : (4 : R) = 0) (E2 E4 P4 P8 S8 S16 X : R)
    (hP4_sq : P4 ^ 2 = 1) (h2P4 : 2 * P4 = 2) (h2P8 : 2 * P8 = 2) :
    (P8 - 2 * (X ^ 2 * S16)) * E4 * E2 =
      (E4 * P4 * P8 + 2 * (X * E4 * S8) - 2 * (X ^ 2 * E4 * S16)) *
        ((P4 - 2 * (X * S8)) * E2) := by
  calc (P8 - 2 * (X ^ 2 * S16)) * E4 * E2
      = E4 * E2 * P8 * 1 - 2 * E4 * E2 * X ^ 2 * S16 := by ring
    _ = E4 * E2 * P8 * P4 ^ 2 - (2 * P4) * E4 * E2 * X ^ 2 * S16 +
          (2 - 2 * P8) * E4 * E2 * X * P4 * S8 -
          4 * E4 * E2 * X ^ 2 * S8 ^ 2 + 4 * E4 * E2 * X ^ 3 * S8 * S16 := by
        rw [hP4_sq, h2P4, h2P8, h4]; ring
    _ = (E4 * P4 * P8 + 2 * (X * E4 * S8) - 2 * (X ^ 2 * E4 * S16)) *
          ((P4 - 2 * (X * S8)) * E2) := by ring

private theorem zmod4_c1_series :
    expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 4)) ^ 3 *
        Ring.inverse (pentagonalSeries (ZMod 4) ^ 2) =
      expand 4 (NeZero.ne 4)
          (pentagonalSeries (ZMod 4) * ramanujanPhi (ZMod 4) *
            expand 2 (NeZero.ne 2) (ramanujanPhi (ZMod 4))) +
        (2 : ℕ) • (X * expand 4 (NeZero.ne 4)
          (pentagonalSeries (ZMod 4) * expand 2 (NeZero.ne 2) (ramanujanPsi (ZMod 4)))) -
        (2 : ℕ) • (X ^ 2 * expand 4 (NeZero.ne 4)
          (pentagonalSeries (ZMod 4) * expand 4 (NeZero.ne 4) (ramanujanPsi (ZMod 4)))) := by
  set E1 := pentagonalSeries (ZMod 4)
  set E2 := expand 2 (NeZero.ne 2) E1
  set E4 := expand 4 (NeZero.ne 4) E1
  set P1 := ramanujanPhi (ZMod 4)
  set P4 := expand 4 (NeZero.ne 4) P1
  set P8 := expand 8 (NeZero.ne 8) P1
  set S1 := ramanujanPsi (ZMod 4)
  set S8 := expand 8 (NeZero.ne 8) S1
  set S16 := expand 16 (NeZero.ne 16) S1
  have hP4_sq : P4 ^ 2 = 1 := by rw [← map_pow, zmod4_ramanujanPhi_sq, map_one]
  have h2P4 : (2 : ℕ) • P4 = (2 : ℕ) • (1 : (ZMod 4)⟦X⟧) := by
    rw [← map_nsmul, zmod4_two_nsmul_ramanujanPhi, map_nsmul, map_one]
  have h2P8 : (2 : ℕ) • P8 = (2 : ℕ) • (1 : (ZMod 4)⟦X⟧) := by
    rw [← map_nsmul, zmod4_two_nsmul_ramanujanPhi, map_nsmul, map_one]
  have h4 : (4 : (ZMod 4)⟦X⟧) = 0 := by
    rw [show (4 : (ZMod 4)⟦X⟧) = ((4 : ℕ) : (ZMod 4)⟦X⟧) by norm_num,
      ← map_natCast (PowerSeries.C (R := ZMod 4)), CharP.cast_eq_zero (ZMod 4) 4, map_zero]
  have h2P4_num : (2 : (ZMod 4)⟦X⟧) * P4 = 2 := by simpa [nsmul_eq_mul] using h2P4
  have h2P8_num : (2 : (ZMod 4)⟦X⟧) * P8 = 2 := by simpa [nsmul_eq_mul] using h2P8
  have hphi_mul : rescale (-1) P1 * E2 = E1 ^ 2 := rescale_neg_one_ramanujanPhi_mul
  have hphi_dis : rescale (-1) P1 = P4 - (2 : ℕ) • (X * S8) :=
    rescale_neg_one_ramanujanPhi_eq_expand_four_sub
  have hE2_sq : E2 ^ 2 = (P8 - (2 : ℕ) • (X ^ 2 * S16)) * E4 := by
    have h := congrArg (expand 2 (NeZero.ne 2)) hphi_mul
    rw [map_mul, map_pow, ← expand_mul, hphi_dis, map_sub, map_nsmul, map_mul, expand_X,
      ← expand_mul, ← expand_mul] at h
    exact h.symm
  have hLHS : E2 ^ 3 * Ring.inverse (E1 ^ 2) =
      E4 * P4 * P8 + (2 : ℕ) • (X * E4 * S8) - (2 : ℕ) • (X ^ 2 * E4 * S16) := by
    have huE1 : IsUnit (E1 ^ 2) := (isUnit_pentagonalSeries (ZMod 4)).pow 2
    refine huE1.mul_right_cancel ?_
    rw [mul_assoc, Ring.inverse_mul_cancel _ huE1, mul_one, ← hphi_mul, hphi_dis,
      pow_succ E2 2, hE2_sq]
    simp only [nsmul_eq_mul]
    exact ring_helper_zmod4 h4 E2 E4 P4 P8 S8 S16 X hP4_sq h2P4_num h2P8_num
  rw [hLHS]; simp only [E4, P4, P8, S8, S16, E1, P1, S1, map_mul, ← expand_mul, mul_assoc]

private theorem zmod4_E1_mul_P1_mul_P2 :
    pentagonalSeries (ZMod 4) * ramanujanPhi (ZMod 4) *
        expand 2 (NeZero.ne 2) (ramanujanPhi (ZMod 4)) =
      signedPentagonalSeries (ZMod 4) := by
  set E1 := pentagonalSeries (ZMod 4)
  set E2 := expand 2 (NeZero.ne 2) E1
  set E4 := expand 4 (NeZero.ne 4) E1
  set E8 := expand 8 (NeZero.ne 8) E1
  set P1 := ramanujanPhi (ZMod 4)
  set P2 := expand 2 (NeZero.ne 2) P1
  have hphi1 : P1 * E1 ^ 2 * E4 ^ 2 = E2 ^ 5 :=
    ramanujanPhi_mul_pentagonalSeries_sq_mul_expand_four_sq
  have hphi2 : P2 * E2 ^ 2 * E8 ^ 2 = E4 ^ 5 := by
    have h := congrArg (expand 2 (NeZero.ne 2)) hphi1
    rw [map_mul, map_mul, map_pow, map_pow, map_pow, ← expand_mul, ← expand_mul] at h; exact h
  have hE2_4 : E2 ^ 4 = E4 ^ 2 := by
    simpa [one_mul, mul_one] using expand_pentagonalSeries_pow_four_zmod4 (NeZero.ne 2) 1
  have hE4_4 : E4 ^ 4 = E8 ^ 2 := by
    have h := congrArg (expand 2 (NeZero.ne 2)) hE2_4
    rw [map_pow, map_pow, ← expand_mul, ← expand_mul] at h; exact h
  have hneg : rescale (-1) E1 * E1 * E4 = E2 ^ 3 := rescale_neg_one_pentagonalSeries_mul
  have hu : IsUnit (E1 ^ 2 * E2 ^ 2 * E4 ^ 2 * E8 ^ 2) :=
    ((((isUnit_pentagonalSeries (ZMod 4)).pow 2).mul
      ((isUnit_expand_pentagonalSeries (ZMod 4) (NeZero.ne 2)).pow 2)).mul
      ((isUnit_expand_pentagonalSeries (ZMod 4) (NeZero.ne 4)).pow 2)).mul
      ((isUnit_expand_pentagonalSeries (ZMod 4) (NeZero.ne 8)).pow 2)
  refine hu.mul_right_cancel ?_
  calc (E1 * P1 * P2) * (E1 ^ 2 * E2 ^ 2 * E4 ^ 2 * E8 ^ 2)
      = E1 * (P1 * E1 ^ 2 * E4 ^ 2) * (P2 * E2 ^ 2 * E8 ^ 2) := by ring
    _ = E1 * E2 ^ 5 * E4 ^ 5 := by rw [hphi1, hphi2]
    _ = E1 * (E2 ^ 3 * E2 ^ 2) * (E4 * E4 ^ 4) := by ring
    _ = E1 * ((rescale (-1) E1 * E1 * E4) * E2 ^ 2) * (E4 * E8 ^ 2) := by rw [hneg, hE4_4]
    _ = signedPentagonalSeries (ZMod 4) * (E1 ^ 2 * E2 ^ 2 * E4 ^ 2 * E8 ^ 2) := by
          rw [signedPentagonalSeries_def]; ring

private theorem zmod2_E1_mul_S2 :
    pentagonalSeries (ZMod 2) * expand 2 (NeZero.ne 2) (ramanujanPsi (ZMod 2)) =
      expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 2)) * ramanujanPsi (ZMod 2) := by
  set E1 := pentagonalSeries (ZMod 2)
  set E2 := expand 2 (NeZero.ne 2) E1
  set E4 := expand 4 (NeZero.ne 4) E1
  set E8 := expand 8 (NeZero.ne 8) E1
  set S1 := ramanujanPsi (ZMod 2)
  set S2 := expand 2 (NeZero.ne 2) S1
  have h1 : E1 * S1 = E2 ^ 2 := pentagonalSeries_mul_ramanujanPsi
  have h2 : E2 * S2 = E4 ^ 2 := by
    have h := congrArg (expand 2 (NeZero.ne 2)) h1
    rw [map_mul, map_pow, ← expand_mul] at h; exact h
  have hE1_2 : E1 ^ 2 = E2 := by
    simpa [one_mul, mul_one] using expand_pentagonalSeries_sq_zmod2 (NeZero.ne 1) 1
  have hE2_2 : E2 ^ 2 = E4 := by
    simpa [one_mul, mul_one] using expand_pentagonalSeries_sq_zmod2 (NeZero.ne 2) 1
  have hE4_2 : E4 ^ 2 = E8 := by
    simpa [one_mul, mul_one] using expand_pentagonalSeries_sq_zmod2 (NeZero.ne 4) 1
  refine (isUnit_expand_pentagonalSeries (ZMod 2) (NeZero.ne 2)).mul_right_cancel ?_
  calc (E1 * S2) * E2 = E1 * (E2 * S2) := by ring
    _ = E1 * E8 := by rw [h2, hE4_2]
    _ = E1 * E4 ^ 2 := by rw [← hE4_2]
    _ = (E1 * S1) * E4 * E1 := by rw [h1, hE2_2]; ring
    _ = (E4 * S1) * E1 ^ 2 := by ring
    _ = (E4 * S1) * E2 := by rw [hE1_2]

private theorem abs_le_of_sq_add_three_sq {B x y : ℤ} (hB : 1 ≤ B)
    (hxy : x ^ 2 + 3 * y ^ 2 = B) :
    (-B ≤ x ∧ x ≤ B) ∧ (-B ≤ y ∧ y ≤ B) := by
  have hx2 : x ^ 2 ≤ B ^ 2 := by nlinarith [sq_nonneg y]
  have hy2 : y ^ 2 ≤ B ^ 2 := by nlinarith [sq_nonneg x]
  exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩

private noncomputable def Q3Set (M : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(M : ℤ)) M ×ˢ Finset.Icc (-(M : ℤ)) M).filter fun p : ℤ × ℤ ↦
    p.1 ^ 2 + 3 * p.2 ^ 2 = (M : ℤ)

private theorem mem_Q3Set_of_sq_add_three_sq {M : ℕ} (hM : 1 ≤ M) {x y : ℤ}
    (hxy : x ^ 2 + 3 * y ^ 2 = (M : ℤ)) : (x, y) ∈ Q3Set M := by
  have hM1 : (1 : ℤ) ≤ (M : ℤ) := by exact_mod_cast hM
  simp only [Q3Set, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  exact ⟨abs_le_of_sq_add_three_sq hM1 hxy, hxy⟩

private theorem card_Q3Set_eq_two_mul_D3_of_mod3_one {M : ℕ} (hM : Odd M) (hM3 : M % 3 = 1) :
    ((Q3Set M).card : ℤ) = 2 * D3 M := by
  classical
  have hM1 : 1 ≤ M := hM.pos
  have h4M3 : ¬ 3 ∣ 4 * M := by omega
  have h4M8 : (4 * M) % 8 = 4 := by obtain ⟨t, rfl⟩ := hM; omega
  have h4M4 : (4 * M) / 4 = M := by omega
  have hX3 := card_X3_eq h4M3
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd h4M8 h), h4M4] at hX3
  set X3Set := (Finset.Icc 1 (4 * M) ×ˢ Finset.Icc 1 (4 * M)).filter fun p : ℕ × ℕ ↦
    Odd p.1 ∧ Nat.Coprime p.2 6 ∧ p.2 ^ 2 + 3 * p.1 ^ 2 = 4 * M
  have hfib2 : ∀ ab ∈ X3Set,
      ((Q3Set M).filter fun p : ℤ × ℤ ↦
        ((p.1 + p.2).natAbs, (p.1 - 3 * p.2).natAbs) = ab).card = 2 := by
    rintro ⟨a, b⟩ hab
    simp only [X3Set, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hab
    obtain ⟨⟨⟨ha1, _⟩, ⟨hb1, _⟩⟩, ha_odd, hb_cop, heq⟩ := hab
    have ha_pos : (1 : ℤ) ≤ a := by exact_mod_cast ha1
    have hb_pos : (1 : ℤ) ≤ b := by exact_mod_cast hb1
    have hb_odd : Odd b := Nat.odd_iff.mpr <| by
      by_contra h2; have : 2 ∣ Nat.gcd b 6 := Nat.dvd_gcd (by omega) (by decide)
      rw [hb_cop.gcd_eq_one] at this; omega
    have h4 : ((a : ℤ) + b) % 4 = 0 ∨ ((a : ℤ) - b) % 4 = 0 := by
      obtain ⟨u, rfl⟩ := ha_odd; obtain ⟨v, rfl⟩ := hb_odd; push_cast; omega
    have habz : (b : ℤ) ^ 2 + 3 * (a : ℤ) ^ 2 = 4 * (M : ℤ) := by exact_mod_cast heq
    have hfib_sign : ∀ s : ℤ, s ^ 2 = (b : ℤ) ^ 2 → ((a : ℤ) + s) % 4 = 0 →
        ((Q3Set M).filter fun p : ℤ × ℤ ↦
          ((p.1 + p.2).natAbs, (p.1 - 3 * p.2).natAbs) = (a, b)).card = 2 := by
      intro s hs_sq hs4
      set y₀ : ℤ := ((a : ℤ) + s) / 4; set x₀ : ℤ := (a : ℤ) - y₀
      have hy₀ : 4 * y₀ = (a : ℤ) + s := by dsimp only [y₀]; omega
      have hx₀ : x₀ = (a : ℤ) - y₀ := rfl
      have hquad₀ : x₀ ^ 2 + 3 * y₀ ^ 2 = (M : ℤ) := by
        have h1 : 4 * (x₀ ^ 2 + 3 * y₀ ^ 2) = (x₀ - 3 * y₀) ^ 2 + 3 * (x₀ + y₀) ^ 2 := by ring
        have h2 : x₀ - 3 * y₀ = -s := by omega
        have h3 : x₀ + y₀ = (a : ℤ) := by omega
        rw [h2, h3, neg_sq, hs_sq] at h1; linarith
      have hsol₀ : (x₀, y₀) ∈ Q3Set M := mem_Q3Set_of_sq_add_three_sq hM1 hquad₀
      have hsol₁ : (-x₀, -y₀) ∈ Q3Set M :=
        mem_Q3Set_of_sq_add_three_sq hM1 (by rw [neg_sq, neg_sq]; exact hquad₀)
      have hs_abs : s.natAbs = b := by
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs_sq with rfl | rfl
        · exact Int.natAbs_natCast b
        · rw [Int.natAbs_neg]; exact Int.natAbs_natCast b
      have hset : (Q3Set M).filter (fun p : ℤ × ℤ ↦
          ((p.1 + p.2).natAbs, (p.1 - 3 * p.2).natAbs) = (a, b)) = {(x₀, y₀), (-x₀, -y₀)} := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
        refine ⟨fun ⟨_, h1, h2⟩ ↦ ?_, fun h ↦ ?_⟩
        · have ha' : x + y = (a : ℤ) ∨ x + y = -(a : ℤ) := by
            rcases Int.natAbs_eq (x + y) with h | h <;> [left; right] <;> omega
          have hb' : x - 3 * y = -s ∨ x - 3 * y = s := by
            have h2' : (x - 3 * y) ^ 2 = s ^ 2 := by
              rw [← Int.natAbs_sq (x - 3 * y), h2, ← hs_abs, Int.natAbs_sq]
            rcases sq_eq_sq_iff_eq_or_eq_neg.mp h2' with h | h <;> [right; left] <;> exact h
          rcases ha' with ha' | ha' <;> rcases hb' with hb' | hb'
          · left; exact ⟨by omega, by omega⟩
          · exfalso
            have hs1 : s = 2 * (y₀ - y) := by omega
            have hs2 : s ^ 2 = 4 * (y₀ - y) ^ 2 := by rw [hs1]; ring
            rw [hs_sq] at hs2; obtain ⟨t, ht⟩ := hb_odd
            have : (b : ℤ) ^ 2 = (2 * (t : ℤ) + 1) ^ 2 := by rw [ht]; push_cast; ring
            omega
          · exfalso
            have hs1 : s = 2 * (y + y₀) := by omega
            have hs2 : s ^ 2 = 4 * (y + y₀) ^ 2 := by rw [hs1]; ring
            rw [hs_sq] at hs2; obtain ⟨t, ht⟩ := hb_odd
            have : (b : ℤ) ^ 2 = (2 * (t : ℤ) + 1) ^ 2 := by rw [ht]; push_cast; ring
            omega
          · right; exact ⟨by omega, by omega⟩
        · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨hsol₀, by rw [show x₀ + y₀ = (a : ℤ) by omega]; exact Int.natAbs_natCast a,
              by rw [show x₀ - 3 * y₀ = -s by omega, Int.natAbs_neg]; exact hs_abs⟩
          · exact ⟨hsol₁,
              by rw [show -x₀ + -y₀ = -(a : ℤ) by omega, Int.natAbs_neg]
                 exact Int.natAbs_natCast a,
              by rw [show -x₀ - 3 * -y₀ = s by omega]; exact hs_abs⟩
      rw [hset, Finset.card_pair]; intro heq'
      have hx_zero : x₀ = 0 := by have h1 := (Prod.mk.inj heq').1; omega
      rw [hx_zero] at hquad₀; omega
    rcases h4 with hmod | hmod
    · exact hfib_sign b rfl hmod
    · exact hfib_sign (-b) (neg_sq _) (by omega)
  have hmaps : ∀ p ∈ Q3Set M, ((p.1 + p.2).natAbs, (p.1 - 3 * p.2).natAbs) ∈ X3Set := by
    intro ⟨x, y⟩ hp
    simp only [Q3Set, X3Set, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
    have hid : (x - 3 * y) ^ 2 + 3 * (x + y) ^ 2 = 4 * (M : ℤ) := by linarith [hp.2]
    have hpar : Odd (x + y) ∧ Odd (x - 3 * y) := by
      have hoddM : Odd (x ^ 2 + 3 * y ^ 2) := by rw [hp.2]; exact_mod_cast hM
      by_cases hx : Even x <;> by_cases hy : Even y
      · exfalso; obtain ⟨u, rfl⟩ := hx; obtain ⟨v, rfl⟩ := hy; obtain ⟨t, ht⟩ := hoddM
        have hev : Even ((u + u) ^ 2 + 3 * (v + v) ^ 2) := ⟨2 * u ^ 2 + 6 * v ^ 2, by ring⟩
        obtain ⟨w, hw⟩ := hev; omega
      · rw [Int.not_even_iff_odd] at hy; obtain ⟨u, rfl⟩ := hx; obtain ⟨v, rfl⟩ := hy
        exact ⟨⟨u + v, by ring⟩, ⟨u - 3 * v - 2, by ring⟩⟩
      · rw [Int.not_even_iff_odd] at hx; obtain ⟨u, rfl⟩ := hx; obtain ⟨v, rfl⟩ := hy
        exact ⟨⟨u + v, by ring⟩, ⟨u - 3 * v, by ring⟩⟩
      · exfalso; rw [Int.not_even_iff_odd] at hx hy; obtain ⟨u, rfl⟩ := hx; obtain ⟨v, rfl⟩ := hy
        obtain ⟨t, ht⟩ := hoddM
        have hev : Even ((2 * u + 1) ^ 2 + 3 * (2 * v + 1) ^ 2) :=
          ⟨2 * u ^ 2 + 2 * u + 6 * v ^ 2 + 6 * v + 2, by ring⟩
        obtain ⟨w, hw⟩ := hev; omega
    set a := (x + y).natAbs; set b := (x - 3 * y).natAbs
    have ha_odd : Odd a := Int.natAbs_odd.mpr hpar.1
    have hb_odd : Odd b := Int.natAbs_odd.mpr hpar.2
    have heq_nat : b ^ 2 + 3 * a ^ 2 = 4 * M := by
      zify; simp only [a, b, Int.natAbs_sq]; exact hid
    have hb_cop : Nat.Coprime b 6 := by
      rw [Nat.coprime_iff_gcd_eq_one]; by_contra hne1
      obtain ⟨q, hq_pr, hqd⟩ := Nat.exists_prime_and_dvd hne1
      have hqb := dvd_trans hqd (Nat.gcd_dvd_left b 6)
      have hq6 := dvd_trans hqd (Nat.gcd_dvd_right b 6)
      have hq_le : q ≤ 6 := Nat.le_of_dvd (by decide) hq6
      interval_cases q
      · exact absurd hq_pr (by decide)
      · exact absurd hq_pr (by decide)
      · obtain ⟨t, ht⟩ := hb_odd; omega
      · have h3M : 3 ∣ 4 * M := by
          rw [← heq_nat]; exact dvd_add (dvd_pow hqb two_ne_zero) (dvd_mul_right 3 _)
        omega
      · exact absurd hq_pr (by decide)
      · norm_num at hq6
      · exact absurd hq_pr (by decide)
    exact ⟨⟨⟨ha_odd.pos, by nlinarith [hb_odd.pos]⟩, ⟨hb_odd.pos, by nlinarith [ha_odd.pos]⟩⟩,
      ha_odd, hb_cop, heq_nat⟩
  have hcard : (Q3Set M).card = 2 * X3Set.card := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_congr rfl hfib2,
      Finset.sum_const, smul_eq_mul, mul_comm]
  have hcast : ((Q3Set M).card : ℤ) = 2 * (X3Set.card : ℤ) := by exact_mod_cast hcard
  dsimp only [X3Set] at hcast hX3; linarith

private theorem mod_props_of_sq_add_three_sq_seven {x y : ℤ} {k : ℕ}
    (hxy : x ^ 2 + 3 * y ^ 2 = 24 * (k : ℤ) + 7) :
    x % 2 = 0 ∧ ((x / 2) % 6 = 1 ∨ (x / 2) % 6 = 5) ∧ y % 2 = 1 := by
  have hk0 : (0 : ℤ) ≤ (k : ℤ) := Nat.cast_nonneg k
  have hx4 := int_sq_mod_four x; have hy4 := int_sq_mod_four y
  have hx_even : x % 2 = 0 := int_even_of_sq_mod_four_eq_zero (by omega)
  have hy_odd : y % 2 = 1 := int_odd_of_sq_mod_four_eq_one (by omega)
  have hx3 := int_sq_mod_three x
  have hx_nd3 : x % 3 = 1 ∨ x % 3 = 2 := int_not_dvd_three_of_sq_mod_three_eq_one (by omega)
  have hx8 := int_sq_mod_eight_of_even hx_even
  have hy8 := int_sq_mod_eight_of_odd hy_odd
  have hx2_sq : x ^ 2 = 4 * (x / 2) ^ 2 := by
    have : x = 2 * (x / 2) := by omega
    calc x ^ 2 = (2 * (x / 2)) ^ 2 := by rw [← this]
      _ = 4 * (x / 2) ^ 2 := by ring
  have hx2_4 := int_sq_mod_four (x / 2)
  have hx2_odd : (x / 2) % 2 = 1 := int_odd_of_sq_mod_four_eq_one (by omega)
  exact ⟨hx_even, by omega, hy_odd⟩

private theorem mod_props_of_sq_add_three_sq_thirteen {x y : ℤ} {k : ℕ}
    (hxy : x ^ 2 + 3 * y ^ 2 = 24 * (k : ℤ) + 13) :
    (x % 6 = 1 ∨ x % 6 = 5) ∧ y % 2 = 0 ∧ (y / 2) % 2 = 1 := by
  have hk0 : (0 : ℤ) ≤ (k : ℤ) := Nat.cast_nonneg k
  have hx4 := int_sq_mod_four x; have hy4 := int_sq_mod_four y
  have hx_odd : x % 2 = 1 := int_odd_of_sq_mod_four_eq_one (by omega)
  have hy_even : y % 2 = 0 := int_even_of_sq_mod_four_eq_zero (by omega)
  have hx3 := int_sq_mod_three x
  have hx_nd3 : x % 3 = 1 ∨ x % 3 = 2 := int_not_dvd_three_of_sq_mod_three_eq_one (by omega)
  have hx8 := int_sq_mod_eight_of_odd hx_odd
  have hy8 := int_sq_mod_eight_of_even hy_even
  have hy2_sq : y ^ 2 = 4 * (y / 2) ^ 2 := by
    have : y = 2 * (y / 2) := by omega
    calc y ^ 2 = (2 * (y / 2)) ^ 2 := by rw [← this]
      _ = 4 * (y / 2) ^ 2 := by ring
  have hy2_4 := int_sq_mod_four (y / 2)
  have hy2_odd : (y / 2) % 2 = 1 := int_odd_of_sq_mod_four_eq_one (by omega)
  exact ⟨by omega, hy_even, hy2_odd⟩

private theorem coeff_E4_mul_S1_modEq_two (k : ℕ) :
    (2 : ℕ) • coeff k (expand 4 (NeZero.ne 4) (pentagonalSeries ℤ) * ramanujanPsi ℤ) ≡
      D3 (24 * k + 7) [ZMOD 4] := by
  classical
  set M : ℕ := 24 * k + 7
  let B : ℤ := (M : ℕ)
  set PSet := (Finset.Icc (-B) B ×ˢ Finset.range (k + 1)).filter fun mj : ℤ × ℕ ↦
    4 * pentagonal mj.1 + mj.2 * (mj.2 + 1) / 2 = k
  have hmod2 : coeff k (expand 4 (NeZero.ne 4) (pentagonalSeries ℤ) * ramanujanPsi ℤ) ≡
      (PSet.card : ℤ) [ZMOD 2] :=
    zmod2_coeff_mul_eq_card_filter (Finset.Icc (-B) B) (Finset.range (k + 1))
      (fun m ↦ 4 * pentagonal m) (fun j ↦ j * (j + 1) / 2) _ _ k
      (fun m _ ↦ coeff_expand4_zmod2_card (Finset.Icc (-B) B) pentagonal (pentagonalSeries ℤ)
        fun r hr ↦ coeff_pentagonalSeries_zmod2_card fun s hs ↦ by
          have hbd := abs_le_of_pentagonal_le (show pentagonal s ≤ k by omega)
          dsimp only [B, M]; omega)
      (fun m hm ↦ coeff_ramanujanPsi_zmod2_card (by omega))
  have hQ_eq : (Q3Set M).card = 4 * PSet.card := by
    refine card_eq_four_mul_of_pm_fibers (Q3Set M) PSet
      (fun xy ↦ (toPentIdx (xy.1 / 2), (xy.2.natAbs - 1) / 2))
      (fun mj ↦ 2 * (6 * mj.1 - 1)) (fun mj ↦ 2 * (mj.2 : ℤ) + 1)
      ?_ (fun _ _ ↦ by omega) (fun _ _ ↦ by omega) ?_ ?_
    · intro ⟨x, y⟩ hxy
      simp only [Q3Set, PSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
        Finset.mem_range] at hxy ⊢
      obtain ⟨_, hquad⟩ := hxy; dsimp only [M] at hquad; push_cast at hquad
      obtain ⟨hx_even, hu6, hy_odd⟩ := mod_props_of_sq_add_three_sq_seven hquad
      set j' : ℕ := (y.natAbs - 1) / 2
      have h1 := twenty_four_mul_pentagonal_add_one (toPentIdx (x / 2))
      have h2 := twenty_four_mul_tri_add_three j'
      rw [six_mul_toPentIdx_sub_one_sq hu6] at h1
      have hx_sq : x ^ 2 = 4 * (x / 2) ^ 2 := by
        have hx' : x = 2 * (x / 2) := by omega
        calc x ^ 2 = (2 * (x / 2)) ^ 2 := by rw [← hx']
          _ = 4 * (x / 2) ^ 2 := by ring
      have hy_sq : (2 * (j' : ℤ) + 1) ^ 2 = y ^ 2 := by
        have h2y : 2 * (j' : ℤ) + 1 = (y.natAbs : ℤ) := by dsimp only [j']; omega
        rw [h2y, Int.natAbs_sq]
      rw [hy_sq] at h2
      have hsum : 4 * (pentagonal (toPentIdx (x / 2)) : ℤ) +
          ((j' * (j' + 1) / 2 : ℕ) : ℤ) = (k : ℤ) := by
        rw [Int.natCast_ediv, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]; linarith
      have heq : 4 * pentagonal (toPentIdx (x / 2)) + j' * (j' + 1) / 2 = k := by
        exact_mod_cast hsum
      have hm_bd : -B ≤ toPentIdx (x / 2) ∧ toPentIdx (x / 2) ≤ B := by
        have hbd := abs_le_of_pentagonal_le (show pentagonal (toPentIdx (x / 2)) ≤ k by omega)
        dsimp only [B, M]; omega
      exact ⟨⟨hm_bd, Nat.lt_succ_of_le ((tri_le_tri_nat j').trans (by omega))⟩, heq⟩
    · rintro ⟨m, j⟩ hmj
      simp only [PSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
        Finset.mem_range] at hmj
      set x₀ : ℤ := 2 * (6 * m - 1); set y₀ : ℤ := 2 * (j : ℤ) + 1
      have hquad : x₀ ^ 2 + 3 * y₀ ^ 2 = B := by
        have h1 := twenty_four_mul_pentagonal_add_one m
        have h2 := twenty_four_mul_tri_add_three j
        have hmj' : 4 * (pentagonal m : ℤ) + (j * (j + 1) / 2 : ℤ) = (k : ℤ) := by
          exact_mod_cast hmj.2
        dsimp only [x₀, y₀, B, M]; push_cast; linarith
      have hB1 : (1 : ℤ) ≤ B := by dsimp only [B, M]; omega
      have hbounds := abs_le_of_sq_add_three_sq hB1 hquad
      have hx_bd : -B ≤ x₀ ∧ x₀ ≤ B := hbounds.1
      have hy_bd : -B ≤ y₀ ∧ y₀ ≤ B := hbounds.2
      have hmem : ∀ {x y : ℤ}, x ^ 2 = x₀ ^ 2 → y ^ 2 = y₀ ^ 2 →
          -B ≤ x ∧ x ≤ B → -B ≤ y ∧ y ≤ B → (x, y) ∈ Q3Set M := fun hx hy hbx hby ↦ by
        simp only [Q3Set, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        exact ⟨⟨hbx, hby⟩, by dsimp only [B] at hquad; linarith⟩
      have hxp : toPentIdx (x₀ / 2) = m := by
        have hdiv : x₀ / 2 = 6 * m - 1 := by dsimp only [x₀]; omega
        rw [hdiv, toPentIdx_apply, ite_eq_left_iff.mpr (by omega)]; omega
      have hxn : toPentIdx ((-x₀) / 2) = m := by
        have hdiv : (-x₀) / 2 = -(6 * m - 1) := by dsimp only [x₀]; omega
        rw [hdiv, toPentIdx_apply, ite_eq_right_iff.mpr (by omega)]; omega
      have hyp : (y₀.natAbs - 1) / 2 = j := by dsimp only [y₀]; omega
      have hyn : ((-y₀).natAbs - 1) / 2 = j := by dsimp only [y₀]; omega
      refine ⟨hmem rfl rfl hx_bd hy_bd, Prod.ext hxp hyp,
        hmem rfl (by ring) hx_bd ⟨by omega, by omega⟩, Prod.ext hxp hyn,
        hmem (by ring) rfl ⟨by omega, by omega⟩ hy_bd, Prod.ext hxn hyp,
        hmem (by ring) (by ring) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩, Prod.ext hxn hyn⟩
    · rintro ⟨m, j⟩ _ ⟨x, y⟩ hxy hπ
      simp only [Q3Set, Finset.mem_filter] at hxy
      have hquad := hxy.2; dsimp only [M] at hquad; push_cast at hquad
      obtain ⟨_, hu6, _⟩ := mod_props_of_sq_add_three_sq_seven hquad
      have h1 := congrArg Prod.fst hπ; have h2 := congrArg Prod.snd hπ
      rw [toPentIdx_apply] at h1
      refine ⟨?_, ?_⟩
      · rcases hu6 with h | h
        · right; rw [ite_eq_right_iff.mpr (by omega)] at h1; omega
        · left; rw [ite_eq_left_iff.mpr (fun h' ↦ absurd h h')] at h1; omega
      · rcases le_or_gt 0 y with hy0 | hy0 <;> [left; right] <;> omega
  have hD3_eq : D3 (24 * k + 7) = 2 * (PSet.card : ℤ) := by
    have h1 := card_Q3Set_eq_two_mul_D3_of_mod3_one
      (show Odd M by dsimp only [M]; exact ⟨12 * k + 3, by omega⟩) (by dsimp only [M]; omega)
    have h2 : ((Q3Set M).card : ℤ) = 4 * (PSet.card : ℤ) := by exact_mod_cast hQ_eq
    dsimp only [M] at h1 h2; linarith
  rw [hD3_eq, Int.modEq_iff_dvd]
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hmod2
  rw [nsmul_eq_mul, Nat.cast_ofNat]; exact ⟨t, by linarith⟩

private theorem coeff_E1_mul_S4_modEq_two (k : ℕ) :
    (2 : ℕ) • coeff k (pentagonalSeries ℤ * expand 4 (NeZero.ne 4) (ramanujanPsi ℤ)) ≡
      D3 (24 * k + 13) [ZMOD 4] := by
  classical
  set M : ℕ := 24 * k + 13
  let B : ℤ := (M : ℕ)
  set PSet := (Finset.Icc (-B) B ×ˢ Finset.range (k + 1)).filter fun mj : ℤ × ℕ ↦
    pentagonal mj.1 + 4 * (mj.2 * (mj.2 + 1) / 2) = k
  have hmod2 : coeff k (pentagonalSeries ℤ * expand 4 (NeZero.ne 4) (ramanujanPsi ℤ)) ≡
      (PSet.card : ℤ) [ZMOD 2] :=
    zmod2_coeff_mul_eq_card_filter (Finset.Icc (-B) B) (Finset.range (k + 1))
      pentagonal (fun j ↦ 4 * (j * (j + 1) / 2)) _ _ k
      (fun m _ ↦ coeff_pentagonalSeries_zmod2_card fun r hr ↦ by
        have hbd := abs_le_of_pentagonal_le (show pentagonal r ≤ k by omega)
        dsimp only [B, M]; omega)
      (fun m hm ↦ coeff_expand4_zmod2_card (Finset.range (k + 1))
        (fun j ↦ j * (j + 1) / 2) (ramanujanPsi ℤ)
        fun q hq ↦ coeff_ramanujanPsi_zmod2_card (by omega))
  have hQ_eq : (Q3Set M).card = 4 * PSet.card := by
    refine card_eq_four_mul_of_pm_fibers (Q3Set M) PSet
      (fun xy ↦ (toPentIdx xy.1, ((xy.2 / 2).natAbs - 1) / 2))
      (fun mj ↦ 6 * mj.1 - 1) (fun mj ↦ 2 * (2 * (mj.2 : ℤ) + 1))
      ?_ (fun _ _ ↦ by omega) (fun _ _ ↦ by omega) ?_ ?_
    · intro ⟨x, y⟩ hxy
      simp only [Q3Set, PSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
        Finset.mem_range] at hxy ⊢
      obtain ⟨_, hquad⟩ := hxy; dsimp only [M] at hquad; push_cast at hquad
      obtain ⟨hx6, hy_even, hy_div_odd⟩ := mod_props_of_sq_add_three_sq_thirteen hquad
      set j' : ℕ := ((y / 2).natAbs - 1) / 2
      have h1 := twenty_four_mul_pentagonal_add_one (toPentIdx x)
      have h2 := twenty_four_mul_tri_add_three j'
      rw [six_mul_toPentIdx_sub_one_sq hx6] at h1
      have hy_sq : 4 * (2 * (j' : ℤ) + 1) ^ 2 = y ^ 2 := by
        have h2y : 2 * (j' : ℤ) + 1 = ((y / 2).natAbs : ℤ) := by dsimp only [j']; omega
        have hy_eq : y = 2 * (y / 2) := by omega
        calc 4 * (2 * (j' : ℤ) + 1) ^ 2 = 4 * ((y / 2).natAbs : ℤ) ^ 2 := by rw [h2y]
          _ = (2 * (y / 2)) ^ 2 := by rw [Int.natAbs_sq]; ring
          _ = y ^ 2 := by rw [← hy_eq]
      have hsum : (pentagonal (toPentIdx x) : ℤ) +
          4 * ((j' * (j' + 1) / 2 : ℕ) : ℤ) = (k : ℤ) := by
        rw [Int.natCast_ediv, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]; linarith
      have heq : pentagonal (toPentIdx x) + 4 * (j' * (j' + 1) / 2) = k := by
        exact_mod_cast hsum
      have hm_bd : -B ≤ toPentIdx x ∧ toPentIdx x ≤ B := by
        have hbd := abs_le_of_pentagonal_le (show pentagonal (toPentIdx x) ≤ k by omega)
        dsimp only [B, M]; omega
      exact ⟨⟨hm_bd, Nat.lt_succ_of_le ((tri_le_tri_nat j').trans (by omega))⟩, heq⟩
    · rintro ⟨m, j⟩ hmj
      simp only [PSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
        Finset.mem_range] at hmj
      set x₀ : ℤ := 6 * m - 1; set y₀ : ℤ := 2 * (2 * (j : ℤ) + 1)
      have hquad : x₀ ^ 2 + 3 * y₀ ^ 2 = B := by
        have h1 := twenty_four_mul_pentagonal_add_one m
        have h2 := twenty_four_mul_tri_add_three j
        have hmj' : (pentagonal m : ℤ) + 4 * (j * (j + 1) / 2 : ℤ) = (k : ℤ) := by
          exact_mod_cast hmj.2
        dsimp only [x₀, y₀, B, M]; push_cast; linarith
      have hB1 : (1 : ℤ) ≤ B := by dsimp only [B, M]; omega
      have hbounds := abs_le_of_sq_add_three_sq hB1 hquad
      have hx_bd : -B ≤ x₀ ∧ x₀ ≤ B := hbounds.1
      have hy_bd : -B ≤ y₀ ∧ y₀ ≤ B := hbounds.2
      have hmem : ∀ {x y : ℤ}, x ^ 2 = x₀ ^ 2 → y ^ 2 = y₀ ^ 2 →
          -B ≤ x ∧ x ≤ B → -B ≤ y ∧ y ≤ B → (x, y) ∈ Q3Set M := fun hx hy hbx hby ↦ by
        simp only [Q3Set, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        exact ⟨⟨hbx, hby⟩, by dsimp only [B] at hquad; linarith⟩
      have hxp : toPentIdx x₀ = m := by
        rw [toPentIdx_apply]; dsimp only [x₀]; rw [ite_eq_left_iff.mpr (by omega)]; omega
      have hxn : toPentIdx (-x₀) = m := by
        rw [toPentIdx_apply]; dsimp only [x₀]; rw [ite_eq_right_iff.mpr (by omega)]; omega
      have hyp : ((y₀ / 2).natAbs - 1) / 2 = j := by dsimp only [y₀]; omega
      have hyn : (((-y₀) / 2).natAbs - 1) / 2 = j := by dsimp only [y₀]; omega
      refine ⟨hmem rfl rfl hx_bd hy_bd, Prod.ext hxp hyp,
        hmem rfl (by ring) hx_bd ⟨by omega, by omega⟩, Prod.ext hxp hyn,
        hmem (by ring) rfl ⟨by omega, by omega⟩ hy_bd, Prod.ext hxn hyp,
        hmem (by ring) (by ring) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩, Prod.ext hxn hyn⟩
    · rintro ⟨m, j⟩ _ ⟨x, y⟩ hxy hπ
      simp only [Q3Set, Finset.mem_filter] at hxy
      have hquad := hxy.2; dsimp only [M] at hquad; push_cast at hquad
      obtain ⟨hx6, _, _⟩ := mod_props_of_sq_add_three_sq_thirteen hquad
      have h1 : toPentIdx x = m := congrArg Prod.fst hπ
      have h2 : ((y / 2).natAbs - 1) / 2 = j := congrArg Prod.snd hπ
      rw [toPentIdx_apply] at h1
      refine ⟨?_, ?_⟩
      · rcases hx6 with h | h
        · right; rw [ite_eq_right_iff.mpr (by omega)] at h1; omega
        · left; rw [ite_eq_left_iff.mpr (fun h' ↦ absurd h h')] at h1; omega
      · rcases le_or_gt 0 (y / 2) with hy0 | hy0 <;> [left; right] <;> omega
  have hD3_eq : D3 (24 * k + 13) = 2 * (PSet.card : ℤ) := by
    have h1 := card_Q3Set_eq_two_mul_D3_of_mod3_one
      (show Odd M by dsimp only [M]; exact ⟨12 * k + 6, by omega⟩) (by dsimp only [M]; omega)
    have h2 : ((Q3Set M).card : ℤ) = 4 * (PSet.card : ℤ) := by exact_mod_cast hQ_eq
    dsimp only [M] at h1 h2; linarith
  rw [hD3_eq, Int.modEq_iff_dvd]
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hmod2
  rw [nsmul_eq_mul, Nat.cast_ofNat]; exact ⟨t, by linarith⟩

private theorem mod_eight_of_mem_S2SetEps_one {N : ℕ} (hN_odd : Odd N) (hN : N ∈ S2SetEps 1) :
    N % 8 = 5 ∨ N % 8 = 7 := by
  rcases hN with ⟨p, k, m, hp, hJ, _, _, rfl⟩
  rw [one_mul] at hN_odd ⊢
  have hp8 := (jacobiSym_neg_two_prime_eq_neg_one_iff hp).mp hJ
  have hm2_odd : Odd (m ^ 2) := hN_odd.of_dvd_nat (dvd_mul_left (m ^ 2) _)
  have hm_odd : Odd m := Nat.Odd.of_mul_left (by simpa [sq] using hm2_odd)
  have hm2_8 : m ^ 2 % 8 = 1 := by
    rw [Nat.odd_iff] at hm_odd
    rcases (by omega : m % 8 = 1 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 7) with h | h | h | h <;>
      simp [sq, Nat.mul_mod, h]
  have hp4_8 : p ^ 4 % 8 = 1 := by
    rcases hp8 with h | h <;> simp [Nat.pow_mod, h]
  have hpk8 : p ^ (4 * k + 1) % 8 = p % 8 := by
    rw [pow_add, pow_one, pow_mul, Nat.mul_mod, Nat.pow_mod, hp4_8]; simp
  rw [Nat.mul_mod, hpk8, hm2_8, mul_one, Nat.mod_mod]
  exact hp8

private theorem intCast_coeff_zmod4 (k : ℕ) (f : ℤ⟦X⟧) :
    ((coeff k f : ℤ) : ZMod 4) = coeff k (f.map (Int.castRingHom (ZMod 4))) := by
  rw [coeff_map]; rfl

private theorem coeff_X_pow_mul_expand4_eq_zero {R : Type*} [CommRing R]
    {m j : ℕ} (hj : j ≤ m) (hndvd : ¬ 4 ∣ (m - j)) (f : R⟦X⟧) :
    coeff m (X ^ j * expand 4 (NeZero.ne 4) f) = 0 := by
  rw [coeff_X_pow_mul', ite_eq_left_iff.mpr (fun h ↦ absurd hj h),
    coeff_expand_of_not_dvd 4 (NeZero.ne 4) f hndvd]

/-- Lemma `L:CC` (`\label{L:CC}`, lines 430–433): for every `n : ℕ`, `c_1(n) ≡ 2 (mod 4)` if and
only if `6n + 1 ∈ S_2^{[1]}`. -/
theorem lemma_CC (n : ℕ) : c1 n ≡ 2 [ZMOD 4] ↔ 6 * n + 1 ∈ S2SetEps 1 := by
  have hu : IsUnit (pentagonalSeries ℤ ^ 2) := (isUnit_pentagonalSeries ℤ).pow 2
  have hc1_z4 : ((c1 n : ℤ) : ZMod 4) =
      coeff n (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 4)) ^ 3 *
        Ring.inverse (pentagonalSeries (ZMod 4) ^ 2)) := by
    rw [c1_def, intCast_coeff_zmod4, _root_.map_mul (PowerSeries.map _), map_pow, map_expand,
      map_pentagonalSeries, map_ringInverse_of_isUnit _ hu, map_pow, map_pentagonalSeries]
  change c1 n ≡ 2 [ZMOD (4 : ℕ)] ↔ 6 * n + 1 ∈ S2SetEps 1
  rw [← ZMod.intCast_eq_intCast_iff (c1 n) 2 4, hc1_z4, zmod4_c1_series,
    show ((2 : ℤ) : ZMod 4) = (2 : ZMod 4) by decide]
  set k : ℕ := n / 4
  have hr4 : n % 4 < 4 := Nat.mod_lt n (by decide)
  interval_cases hr : n % 4
  · have hn_eq : n = 4 * k := by omega
    rw [hn_eq, map_sub, map_add, map_nsmul, map_nsmul, coeff_expand_mul,
      zmod4_E1_mul_P1_mul_P2]
    by_cases hk0 : k = 0
    · rw [hk0]; simp only [mul_zero]
      have hc1 : coeff 0 (signedPentagonalSeries (ZMod 4)) = 1 := by
        rw [coeff_zero_eq_constantCoeff, constantCoeff_signedPentagonalSeries]
      have hc2 : coeff 0 (X * expand 4 (NeZero.ne 4)
          (pentagonalSeries (ZMod 4) * expand 2 (NeZero.ne 2) (ramanujanPsi (ZMod 4)))) = 0 := by
        simp
      have hc3 : coeff 0 (X ^ 2 * expand 4 (NeZero.ne 4)
          (pentagonalSeries (ZMod 4) * expand 4 (NeZero.ne 4) (ramanujanPsi (ZMod 4)))) = 0 := by
        simp [sq, mul_assoc]
      rw [hc1, hc2, hc3, nsmul_zero, add_zero, sub_zero]
      refine ⟨fun h ↦ absurd h (by decide), fun hmem ↦ ?_⟩
      exfalso; have hmod8 := mod_eight_of_mem_S2SetEps_one ⟨0, by omega⟩ hmem; omega
    · have hc2 : coeff (4 * k) (X * expand 4 (NeZero.ne 4)
          (pentagonalSeries (ZMod 4) * expand 2 (NeZero.ne 2) (ramanujanPsi (ZMod 4)))) = 0 := by
        rw [← pow_one (X : (ZMod 4)⟦X⟧)]
        exact coeff_X_pow_mul_expand4_eq_zero (j := 1) (by omega) (by omega) _
      have hc3 : coeff (4 * k) (X ^ 2 * expand 4 (NeZero.ne 4)
          (pentagonalSeries (ZMod 4) * expand 4 (NeZero.ne 4) (ramanujanPsi (ZMod 4)))) = 0 :=
        coeff_X_pow_mul_expand4_eq_zero (j := 2) (by omega) (by omega) _
      rw [hc2, hc3, nsmul_zero, add_zero, sub_zero]
      refine ⟨fun h ↦ absurd h ?_, fun hmem ↦ ?_⟩
      · by_cases hmem : k ∈ Set.range pentagonal
        · obtain ⟨r, hr'⟩ := hmem; rw [← hr', coeff_signedPentagonalSeries_pentagonal]
          rcases Int.units_eq_one_or (Int.ceilHalf (-r)).negOnePow with hu' | hu' <;>
            rw [hu'] <;> decide
        · rw [coeff_signedPentagonalSeries_eq_zero (ZMod 4) hmem]; decide
      · exfalso; have hmod8 := mod_eight_of_mem_S2SetEps_one ⟨3 * (4 * k), by omega⟩ hmem; omega
  · have hn_eq : n = 4 * k + 1 := by omega
    rw [hn_eq, map_sub, map_add, map_nsmul, map_nsmul]
    have hc1' := coeff_expand_of_not_dvd 4 (NeZero.ne 4)
      (pentagonalSeries (ZMod 4) * ramanujanPhi (ZMod 4) *
        expand 2 (NeZero.ne 2) (ramanujanPhi (ZMod 4))) (by omega : ¬ 4 ∣ 4 * k + 1)
    have hc2' : coeff (4 * k + 1) (X * expand 4 (NeZero.ne 4)
        (pentagonalSeries (ZMod 4) * expand 2 (NeZero.ne 2) (ramanujanPsi (ZMod 4)))) =
        coeff k (pentagonalSeries (ZMod 4) * expand 2 (NeZero.ne 2) (ramanujanPsi (ZMod 4))) := by
      rw [← pow_one (X : (ZMod 4)⟦X⟧), coeff_X_pow_mul, coeff_expand_mul]
    have hc3' : coeff (4 * k + 1) (X ^ 2 * expand 4 (NeZero.ne 4)
        (pentagonalSeries (ZMod 4) * expand 4 (NeZero.ne 4) (ramanujanPsi (ZMod 4)))) = 0 := by
      by_cases hk0 : k = 0
      · rw [hk0]; simp [sq, mul_assoc]
      · exact coeff_X_pow_mul_expand4_eq_zero (j := 2) (by omega) (by omega) _
    rw [hc1', hc2', hc3', nsmul_zero, zero_add, sub_zero]
    have hred2 : (2 : ℕ) • coeff k (pentagonalSeries (ZMod 4) *
          expand 2 (NeZero.ne 2) (ramanujanPsi (ZMod 4))) =
        (2 : ℕ) • coeff k (expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 4)) *
          ramanujanPsi (ZMod 4)) := by
      have hmap := congrArg (coeff k)
        (two_nsmul_eq_of_map_zmod2_zmod4 (f := pentagonalSeries (ZMod 4) *
          expand 2 (NeZero.ne 2) (ramanujanPsi (ZMod 4)))
          (g := expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 4)) * ramanujanPsi (ZMod 4))
          (by
            simp only [_root_.map_mul (PowerSeries.map _), map_expand, map_pentagonalSeries,
              map_ramanujanPsi]
            exact zmod2_E1_mul_S2))
      simpa only [map_nsmul] using hmap
    rw [hred2]
    have hcast_eq : (2 : ℕ) • coeff k (expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 4)) *
          ramanujanPsi (ZMod 4)) =
        (((2 : ℕ) • coeff k (expand 4 (NeZero.ne 4) (pentagonalSeries ℤ) *
          ramanujanPsi ℤ) : ℤ) : ZMod 4) := by
      rw [nsmul_eq_mul, nsmul_eq_mul, Int.cast_mul,
        show (((2 : ℕ) : ℤ) : ZMod 4) = ((2 : ℕ) : ZMod 4) by decide,
        intCast_coeff_zmod4, _root_.map_mul (PowerSeries.map _), map_expand,
        map_pentagonalSeries, map_ramanujanPsi]
    rw [hcast_eq, show (2 : ZMod 4) = ((2 : ℤ) : ZMod 4) by decide,
      ZMod.intCast_eq_intCast_iff _ _ 4]
    have hcongr1 : (2 : ℕ) • coeff k (expand 4 (NeZero.ne 4) (pentagonalSeries ℤ) *
          ramanujanPsi ℤ) ≡ 2 [ZMOD (4 : ℕ)] ↔ D3 (24 * k + 7) ≡ 2 [ZMOD (4 : ℕ)] :=
      ⟨fun h ↦ (coeff_E4_mul_S1_modEq_two k).symm.trans h,
       fun h ↦ (coeff_E4_mul_S1_modEq_two k).trans h⟩
    rw [hcongr1, show 6 * (4 * k + 1) + 1 = 24 * k + 7 by omega]
    exact D3_modEq_two_iff_of_mod3_one_of_mod8 (by omega) (Or.inr (by omega))
  · have hn_eq : n = 4 * k + 2 := by omega
    rw [hn_eq, map_sub, map_add, map_nsmul, map_nsmul]
    have hc1' := coeff_expand_of_not_dvd 4 (NeZero.ne 4)
      (pentagonalSeries (ZMod 4) * ramanujanPhi (ZMod 4) *
        expand 2 (NeZero.ne 2) (ramanujanPhi (ZMod 4))) (by omega : ¬ 4 ∣ 4 * k + 2)
    have hc2' : coeff (4 * k + 2) (X * expand 4 (NeZero.ne 4)
        (pentagonalSeries (ZMod 4) * expand 2 (NeZero.ne 2) (ramanujanPsi (ZMod 4)))) = 0 := by
      rw [← pow_one (X : (ZMod 4)⟦X⟧)]
      exact coeff_X_pow_mul_expand4_eq_zero (j := 1) (by omega) (by omega) _
    have hc3' : coeff (4 * k + 2) (X ^ 2 * expand 4 (NeZero.ne 4)
        (pentagonalSeries (ZMod 4) * expand 4 (NeZero.ne 4) (ramanujanPsi (ZMod 4)))) =
        coeff k (pentagonalSeries (ZMod 4) * expand 4 (NeZero.ne 4) (ramanujanPsi (ZMod 4))) := by
      rw [coeff_X_pow_mul, coeff_expand_mul]
    rw [hc1', hc2', hc3', nsmul_zero, zero_add, zero_sub]
    have hneg2 : ∀ c : ZMod 4, -((2 : ℕ) • c) = (2 : ℕ) • c := by decide
    rw [hneg2]
    have hcast_eq : (2 : ℕ) • coeff k (pentagonalSeries (ZMod 4) *
          expand 4 (NeZero.ne 4) (ramanujanPsi (ZMod 4))) =
        (((2 : ℕ) • coeff k (pentagonalSeries ℤ *
          expand 4 (NeZero.ne 4) (ramanujanPsi ℤ)) : ℤ) : ZMod 4) := by
      rw [nsmul_eq_mul, nsmul_eq_mul, Int.cast_mul,
        show (((2 : ℕ) : ℤ) : ZMod 4) = ((2 : ℕ) : ZMod 4) by decide,
        intCast_coeff_zmod4, _root_.map_mul (PowerSeries.map _), map_pentagonalSeries,
        map_expand, map_ramanujanPsi]
    rw [hcast_eq, show (2 : ZMod 4) = ((2 : ℤ) : ZMod 4) by decide,
      ZMod.intCast_eq_intCast_iff _ _ 4]
    have hcongr2 : (2 : ℕ) • coeff k (pentagonalSeries ℤ *
          expand 4 (NeZero.ne 4) (ramanujanPsi ℤ)) ≡ 2 [ZMOD (4 : ℕ)] ↔
        D3 (24 * k + 13) ≡ 2 [ZMOD (4 : ℕ)] :=
      ⟨fun h ↦ (coeff_E1_mul_S4_modEq_two k).symm.trans h,
       fun h ↦ (coeff_E1_mul_S4_modEq_two k).trans h⟩
    rw [hcongr2, show 6 * (4 * k + 2) + 1 = 24 * k + 13 by omega]
    exact D3_modEq_two_iff_of_mod3_one_of_mod8 (by omega) (Or.inl (by omega))
  · have hn_eq : n = 4 * k + 3 := by omega
    rw [hn_eq, map_sub, map_add, map_nsmul, map_nsmul]
    have hc1' := coeff_expand_of_not_dvd 4 (NeZero.ne 4)
      (pentagonalSeries (ZMod 4) * ramanujanPhi (ZMod 4) *
        expand 2 (NeZero.ne 2) (ramanujanPhi (ZMod 4))) (by omega : ¬ 4 ∣ 4 * k + 3)
    have hc2' : coeff (4 * k + 3) (X * expand 4 (NeZero.ne 4)
        (pentagonalSeries (ZMod 4) * expand 2 (NeZero.ne 2) (ramanujanPsi (ZMod 4)))) = 0 := by
      rw [← pow_one (X : (ZMod 4)⟦X⟧)]
      exact coeff_X_pow_mul_expand4_eq_zero (j := 1) (by omega) (by omega) _
    have hc3' : coeff (4 * k + 3) (X ^ 2 * expand 4 (NeZero.ne 4)
        (pentagonalSeries (ZMod 4) * expand 4 (NeZero.ne 4) (ramanujanPsi (ZMod 4)))) = 0 :=
      coeff_X_pow_mul_expand4_eq_zero (j := 2) (by omega) (by omega) _
    rw [hc1', hc2', hc3', nsmul_zero, add_zero, sub_zero]
    refine ⟨fun h ↦ absurd h (by decide), fun hmem ↦ ?_⟩
    exfalso; have hmod8 := mod_eight_of_mem_S2SetEps_one ⟨3 * (4 * k + 3), by omega⟩ hmem; omega

/-- Equivalent `S_2` formulation of Lemma `L:CC` (`6n + 1` is odd, so `6n + 1 ∉ S_2^{[2]}`). -/
lemma c1_modEq_two_iff_mem_S2Set (n : ℕ) : c1 n ≡ 2 [ZMOD 4] ↔ 6 * n + 1 ∈ S2Set := by
  rw [lemma_CC n, mem_S2Set_iff_mem_S2SetEps_one ⟨3 * n, by omega⟩]

end Papers.arxiv_2610_20135
