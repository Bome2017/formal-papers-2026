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

import Papers.arxiv_2610_20135.ApsyCongruences
import Papers.arxiv_2610_20135.C1Congruences
import Papers.arxiv_2610_20135.C2Parity
import Papers.arxiv_2610_20135.CPsiParity
import Papers.arxiv_2610_20135.SquareClassSets
import Papers.arxiv_2610_20135.StronglyUnimodalCongruences

/-!
# Modulo-$4$ Classification for $c_\omega(n)$

Formalization of Auxiliary Lemma 1 (`\label{assistlem1}`, lines 699–754) of
`UnimodalcongruenceBL.tex` (`arXiv:2610.20135`):

* `assistlem1`: for every integer `n ≥ 1`, `c_ω(n) ≡ 2 (mod 4)` if and only if `3n - 1 ∈ S_2`,
  proved by strong induction on `n` splitting by residue modulo `8` and `4` via `assistlem0`,
  `thm_d` (`odd_cPsi_iff_mem_S2Set`), `lemma_CC` (`c1_modEq_two_iff_mem_S2Set`),
  `lem_h` (`odd_c2_iff_mem_S2Set`), and `thm_apsy`.

## Main declarations

* `assistlem1`: modulo-$4$ classification `cOmega n ≡ 2 [ZMOD 4] ↔ 3 * n - 1 ∈ S2Set`
  (`\label{assistlem1}`).

## Source correspondence

Section 3 (`\label{assistlem1}`) of `UnimodalcongruenceBL.tex`
(`arXiv:2610.20135`).
-/

public section

namespace Papers.arxiv_2610_20135

open scoped NumberTheorySymbols

/-! ### Square-Class Set Scaling and Residue-Class Helpers -/

private lemma two_mul_int_modEq_two_zmod4_iff (x : ℤ) :
    2 * x ≡ 2 [ZMOD 4] ↔ Odd x.natAbs := by
  change 2 * x ≡ 2 [ZMOD (4 : ℕ)] ↔ Odd x.natAbs
  rw [← ZMod.intCast_eq_intCast_iff _ _ 4, Int.cast_mul,
    show ((2 : ℤ) : ZMod 4) = (2 : ZMod 4) by decide,
    zmod4_two_mul_eq_two_iff, zmod4_eq_one_or_three_iff_odd]

private lemma modEq_two_zmod4_iff_neg_left (x : ℤ) :
    x ≡ 2 [ZMOD 4] ↔ -x ≡ 2 [ZMOD 4] := by
  simp only [Int.modEq_iff_dvd]
  constructor <;> rintro ⟨k, hk⟩ <;> exact ⟨1 - k, by linarith⟩

private lemma jacobiSym_neg_two_two : J(-2 | 2) = 0 := by
  rw [jacobiSym.mod_left]
  have hmod : (-2 : ℤ) % (2 : ℕ) = 0 := by decide
  rw [hmod, jacobiSym.zero_left (by decide : 1 < 2)]

private lemma not_mem_S2SetEps_one_of_two_mul_odd {N : ℕ} (hN : Odd N) :
    2 * N ∉ S2SetEps 1 := by
  rintro ⟨p, k, m, hp, hJ, _, _, hNeq⟩
  rw [one_mul] at hNeq
  rcases hp.eq_two_or_odd with rfl | hp_odd
  · rw [jacobiSym_neg_two_two] at hJ
    omega
  · have h2_dvd : 2 ∣ p ^ (4 * k + 1) * m ^ 2 := ⟨N, hNeq.symm⟩
    have h2_m2 : 2 ∣ m ^ 2 := ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr
      (fun h2p ↦ by
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2p
        omega)).pow_right (4 * k + 1)
      |>.dvd_of_dvd_mul_left h2_dvd
    have h2_m : 2 ∣ m := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2_m2
    obtain ⟨s, rfl⟩ := h2_m
    have hmul4 : (p ^ (4 * k + 1) * (2 * s) ^ 2) % 4 = 0 := by
      rw [show (2 * s) ^ 2 = 4 * s ^ 2 by ring, ← mul_assoc, Nat.mul_comm (p ^ _) 4,
        mul_assoc, Nat.mul_mod_right]
    obtain ⟨t, rfl⟩ := hN
    omega

private lemma two_mul_mem_S2Set_iff {N : ℕ} (hN : Odd N) :
    2 * N ∈ S2Set ↔ N ∈ S2Set := by
  rw [mem_S2Set_iff_mem_S2SetEps_one hN, S2Set_def, Set.mem_union,
    or_iff_right (not_mem_S2SetEps_one_of_two_mul_odd hN)]
  constructor
  · rintro ⟨p, k, m, hp, hJ, hp_ndvd, hm_pos, hNeq⟩
    have hNeq' : N = 1 * p ^ (4 * k + 1) * m ^ 2 := by linarith
    exact ⟨p, k, m, hp, hJ, hp_ndvd, hm_pos, hNeq'⟩
  · rintro ⟨p, k, m, hp, hJ, hp_ndvd, hm_pos, hNeq⟩
    exact ⟨p, k, m, hp, hJ, hp_ndvd, hm_pos, by linarith⟩

private lemma four_mul_mem_S2SetEps_iff (ε : ℕ) (hε : ε = 1 ∨ ε = 2) {k : ℕ} :
    4 * k ∈ S2SetEps ε ↔ k ∈ S2SetEps ε := by
  constructor
  · rintro ⟨p, j, m, hp, hJ, hp_ndvd, hm_pos, hNeq⟩
    have hp2 : p ≠ 2 := by
      rintro rfl
      rw [jacobiSym_neg_two_two] at hJ
      omega
    have hp_odd : Odd p := hp.odd_of_ne_two hp2
    have h2_ndvd_p : ¬ 2 ∣ p := fun h2p ↦
      hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2p).symm
    have hcop : (2 : ℕ).Coprime (p ^ (4 * j + 1)) :=
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2_ndvd_p).pow_right (4 * j + 1)
    have h2_dvd_m : 2 ∣ m := by
      rcases hε with rfl | rfl
      · rw [one_mul] at hNeq
        have h4_dvd : 4 ∣ p ^ (4 * j + 1) * m ^ 2 := ⟨k, by linarith⟩
        have h2_dvd_m2 : 2 ∣ m ^ 2 :=
          hcop.dvd_of_dvd_mul_left (dvd_trans (by decide : 2 ∣ 4) h4_dvd)
        exact Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2_dvd_m2
      · have h2_dvd : 2 ∣ p ^ (4 * j + 1) * m ^ 2 := ⟨k, by linarith⟩
        have h2_dvd_m2 : 2 ∣ m ^ 2 := hcop.dvd_of_dvd_mul_left h2_dvd
        exact Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2_dvd_m2
    obtain ⟨m', rfl⟩ := h2_dvd_m
    refine ⟨p, j, m', hp, hJ, fun hdvd ↦ hp_ndvd (dvd_mul_of_dvd_right hdvd 2),
      by omega, ?_⟩
    have hsq : (2 * m') ^ 2 = 4 * m' ^ 2 := by ring
    rw [hsq] at hNeq
    linarith [show ε * p ^ (4 * j + 1) * (4 * m' ^ 2) =
      4 * (ε * p ^ (4 * j + 1) * m' ^ 2) by ring]
  · rintro ⟨p, j, m, hp, hJ, hp_ndvd, hm_pos, hNeq⟩
    have hp2 : p ≠ 2 := by
      rintro rfl
      rw [jacobiSym_neg_two_two] at hJ
      omega
    have hp_ndvd2 : ¬ p ∣ 2 := fun hp_2 ↦
      hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp_2)
    refine ⟨p, j, 2 * m, hp, hJ, fun hdvd ↦ ?_, by omega, ?_⟩
    · rcases hp.dvd_mul.mp hdvd with h1 | h2
      · exact hp_ndvd2 h1
      · exact hp_ndvd h2
    · calc 4 * k = 4 * (ε * p ^ (4 * j + 1) * m ^ 2) := by rw [hNeq]
        _ = ε * p ^ (4 * j + 1) * (2 * m) ^ 2 := by ring

private lemma four_mul_mem_S2Set_iff {k : ℕ} : 4 * k ∈ S2Set ↔ k ∈ S2Set := by
  rw [S2Set_def, Set.mem_union, Set.mem_union,
    four_mul_mem_S2SetEps_iff 1 (Or.inl rfl),
    four_mul_mem_S2SetEps_iff 2 (Or.inr rfl)]

private lemma mod_eight_of_odd_mem_S2Set {N : ℕ} (hN : Odd N) (hmem : N ∈ S2Set) :
    N % 8 = 5 ∨ N % 8 = 7 := by
  rw [mem_S2Set_iff_mem_S2SetEps_one hN] at hmem
  obtain ⟨p, k, m, hp, hJ, _, _, hNeq⟩ := hmem
  rw [one_mul] at hNeq
  have hp_odd : p % 2 = 1 := by
    have hdvd : p ∣ N := hNeq ▸ dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _
    exact Nat.odd_iff.mp (hN.of_dvd_nat hdvd)
  have hm_odd : m % 2 = 1 := by
    have hdvd : m ∣ N := hNeq ▸ dvd_mul_of_dvd_right (dvd_pow_self m (by decide)) _
    exact Nat.odd_iff.mp (hN.of_dvd_nat hdvd)
  have hm2_8 : (m ^ 2) % 8 = 1 := by
    rw [sq, Nat.mul_mod]
    rcases (by omega : m % 8 = 1 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 7) with h | h | h | h <;>
      rw [h]
  have hp4_8 : (p ^ 4) % 8 = 1 := by
    rw [show p ^ 4 = (p * p) * (p * p) by ring, Nat.mul_mod, Nat.mul_mod p p]
    rcases (by omega : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7) with h | h | h | h <;>
      rw [h]
  have hp4k_8 : (p ^ (4 * k)) % 8 = 1 := by
    rw [pow_mul, Nat.pow_mod, hp4_8, one_pow]; decide
  have hN_mod8 : N % 8 = p % 8 := by
    rw [hNeq, Nat.mul_mod, pow_add, pow_one, Nat.mul_mod (p ^ (4 * k)) p, hp4k_8, hm2_8,
      one_mul, mul_one, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 8)]
    omega
  rw [hN_mod8]
  exact (jacobiSym_neg_two_prime_eq_neg_one_iff hp).mp hJ

/-! ### Auxiliary Lemma 1 (`\label{assistlem1}`) -/

/-- **Auxiliary Lemma 1** (`\label{assistlem1}`, lines 699–705): for every `n ≥ 1`,
`c_ω(n) ≡ 2 (mod 4)` if and only if `3n - 1 ∈ S_2`. -/
theorem assistlem1 {n : ℕ} (hn : 1 ≤ n) :
    cOmega n ≡ 2 [ZMOD 4] ↔ 3 * n - 1 ∈ S2Set := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hn8 : n % 8 < 8 := Nat.mod_lt n (by decide)
    interval_cases hmod : n % 8
    · set m := n / 8
      have hm : 1 ≤ m := by omega
      have hn_eq : n = 8 * m := by omega
      have hcongr := (assistlem0 (by omega : 1 ≤ m + 1)).2.2.1
      rw [show 8 * (m + 1) - 8 = 8 * m by omega, show m + 1 - 1 = m by omega] at hcongr
      rw [hn_eq, show 3 * (8 * m) - 1 = 24 * m - 1 by omega]
      have hiff : cOmega (8 * m) ≡ 2 [ZMOD 4] ↔ 2 * cPsi m ≡ 2 [ZMOD 4] :=
        ⟨fun h ↦ hcongr.symm.trans h, fun h ↦ hcongr.trans h⟩
      rw [hiff, two_mul_int_modEq_two_zmod4_iff, odd_cPsi_iff_mem_S2Set hm]
    · set m := n / 4
      have hn_eq : n = 4 * m + 1 := by omega
      have hcongr := (assistlem0 (by omega : 1 ≤ m + 1)).1
      rw [show 4 * (m + 1) - 3 = 4 * m + 1 by omega, show m + 1 - 1 = m by omega] at hcongr
      rw [hn_eq, show 3 * (4 * m + 1) - 1 = 2 * (6 * m + 1) by omega]
      have hiff : cOmega (4 * m + 1) ≡ 2 [ZMOD 4] ↔ c1 m ≡ 2 [ZMOD 4] :=
        ⟨fun h ↦ hcongr.symm.trans h, fun h ↦ hcongr.trans h⟩
      rw [hiff, c1_modEq_two_iff_mem_S2Set m, two_mul_mem_S2Set_iff ⟨3 * m, by omega⟩]
    · set m := n / 8
      have hn_eq : n = 8 * m + 2 := by omega
      have hcongr := (assistlem0 (by omega : 1 ≤ m + 1)).2.1
      rw [show 8 * (m + 1) - 6 = 8 * m + 2 by omega, show m + 1 - 1 = m by omega] at hcongr
      rw [hn_eq, show 3 * (8 * m + 2) - 1 = 24 * m + 5 by omega]
      have hiff : cOmega (8 * m + 2) ≡ 2 [ZMOD 4] ↔ 2 * c2 m ≡ 2 [ZMOD 4] :=
        ⟨fun h ↦ hcongr.symm.trans h, fun h ↦ hcongr.trans h⟩
      rw [hiff, two_mul_int_modEq_two_zmod4_iff, odd_c2_iff_mem_S2Set m]
    · set m := (n + 1) / 4
      have hm : 1 ≤ m := by omega
      have hm_lt : m < n := by omega
      have hn_eq : n = 4 * m - 1 := by omega
      have hcongr := (assistlem0 hm).2.2.2
      rw [hn_eq, show 3 * (4 * m - 1) - 1 = 4 * (3 * m - 1) by omega]
      have hiff : cOmega (4 * m - 1) ≡ 2 [ZMOD 4] ↔ cOmega m ≡ 2 [ZMOD 4] := by
        have h1 : cOmega (4 * m - 1) ≡ 2 [ZMOD 4] ↔
            (Int.negOnePow (m : ℤ) : ℤ) * cOmega m ≡ 2 [ZMOD 4] :=
          ⟨fun h ↦ hcongr.symm.trans h, fun h ↦ hcongr.trans h⟩
        rw [h1]
        rcases Int.units_eq_one_or (Int.negOnePow (m : ℤ)) with hu | hu
        · simp [hu]
        · simp only [hu, Units.val_neg, Units.val_one, neg_one_mul]
          exact (modEq_two_zmod4_iff_neg_left (cOmega m)).symm
      rw [hiff, ih m hm_lt hm, four_mul_mem_S2Set_iff]
    · set m := n / 8
      have hn_eq : n = 8 * m + 4 := by omega
      rw [hn_eq]
      refine ⟨fun hcongr ↦ ?_, fun hmem ↦ ?_⟩
      · exfalso
        obtain ⟨k, hk⟩ := (thm_apsy m).1
        obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hcongr
        omega
      · exfalso
        have h8 := mod_eight_of_odd_mem_S2Set ⟨12 * m + 5, by omega⟩ hmem
        omega
    · set m := n / 4
      have hn_eq : n = 4 * m + 1 := by omega
      have hcongr := (assistlem0 (by omega : 1 ≤ m + 1)).1
      rw [show 4 * (m + 1) - 3 = 4 * m + 1 by omega, show m + 1 - 1 = m by omega] at hcongr
      rw [hn_eq, show 3 * (4 * m + 1) - 1 = 2 * (6 * m + 1) by omega]
      have hiff : cOmega (4 * m + 1) ≡ 2 [ZMOD 4] ↔ c1 m ≡ 2 [ZMOD 4] :=
        ⟨fun h ↦ hcongr.symm.trans h, fun h ↦ hcongr.trans h⟩
      rw [hiff, c1_modEq_two_iff_mem_S2Set m, two_mul_mem_S2Set_iff ⟨3 * m, by omega⟩]
    · set m := n / 8
      have hn_eq : n = 8 * m + 6 := by omega
      rw [hn_eq]
      refine ⟨fun hcongr ↦ ?_, fun hmem ↦ ?_⟩
      · exfalso
        obtain ⟨k, hk⟩ := (thm_apsy m).2
        obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hcongr
        omega
      · exfalso
        have h8 := mod_eight_of_odd_mem_S2Set ⟨12 * m + 8, by omega⟩ hmem
        omega
    · set m := (n + 1) / 4
      have hm : 1 ≤ m := by omega
      have hm_lt : m < n := by omega
      have hn_eq : n = 4 * m - 1 := by omega
      have hcongr := (assistlem0 hm).2.2.2
      rw [hn_eq, show 3 * (4 * m - 1) - 1 = 4 * (3 * m - 1) by omega]
      have hiff : cOmega (4 * m - 1) ≡ 2 [ZMOD 4] ↔ cOmega m ≡ 2 [ZMOD 4] := by
        have h1 : cOmega (4 * m - 1) ≡ 2 [ZMOD 4] ↔
            (Int.negOnePow (m : ℤ) : ℤ) * cOmega m ≡ 2 [ZMOD 4] :=
          ⟨fun h ↦ hcongr.symm.trans h, fun h ↦ hcongr.trans h⟩
        rw [h1]
        rcases Int.units_eq_one_or (Int.negOnePow (m : ℤ)) with hu | hu
        · simp [hu]
        · simp only [hu, Units.val_neg, Units.val_one, neg_one_mul]
          exact (modEq_two_zmod4_iff_neg_left (cOmega m)).symm
      rw [hiff, ih m hm_lt hm, four_mul_mem_S2Set_iff]

end Papers.arxiv_2610_20135
