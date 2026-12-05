module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaurab Bardhan, Nipen Saikia, "Analytic
   proofs of Andrews-Bachraoui identities related to two-color partitions with evens in one
   color", arXiv:2607.07079, https://arxiv.org/abs/2607.07079. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_07079.CongruencesModTwoFour

import Mathlib.Data.Nat.Factorization.Basic

/-!
# Congruences Modulo 8 on Even Arguments for Two-Color Partitions

Formalization of the modulo-$8$ characterizations and infinite families of congruences on even
arguments in Section 4 of Gaurab Bardhan and Nipen Saikia, *"Analytic proofs of Andrews-Bachraoui
identities related to two-color partitions with evens in one color"* (`arXiv:2607.07079`), for
the two-color partition functions $F_0(2n)$ (`evenRedCount`) and $F_1(2n)$ (`oddRedCount`).

## Main declarations

* Even-indexed generating series and odd-square series: `evenIdxEvenRedSeries`,
  `evenIdxOddRedSeries`, `posOddSqSeries`, `posOddSqSeries_eq_sub_expand_four`.
* Dissections and modulo-$16$ / modulo-$8$ generating-function identities:
  `two_smul_evenIdxEvenRedSeries_mul_pentagonalSeries`,
  `two_smul_evenIdxEvenRedSeries_dissection_mul`,
  `two_smul_evenIdxEvenRedSeries_zmod_sixteen_theta`,
  `two_smul_evenIdxEvenRedSeries_zmod_sixteen`, `evenIdxEvenRedSeries_zmod_eight_eq_sub`,
  `evenIdxEvenRedSeries_zmod_eight`, `evenIdxEvenRedSeries_add_evenIdxOddRedSeries_zmod_eight`,
  `evenIdxOddRedSeries_zmod_eight`.
* Complete four-case modulo-$8$ characterizations on even arguments:
  `evenRedCount_two_mul_mod_eight_of_odd_sq`, `evenRedCount_two_mul_mod_eight_of_even_sq`,
  `evenRedCount_two_mul_mod_eight_of_two_mul_sq`, `evenRedCount_two_mul_mod_eight_of_not`,
  `evenRedCount_two_mul_mod_eight`, `evenRedCount_two_mul_mod_eight_iff_zero`,
  `oddRedCount_two_mul_mod_eight_of_odd_sq`, `oddRedCount_two_mul_mod_eight_of_even_sq`,
  `oddRedCount_two_mul_mod_eight_of_two_mul_sq`, `oddRedCount_two_mul_mod_eight_of_not`,
  `oddRedCount_two_mul_mod_eight`, `oddRedCount_two_mul_mod_eight_iff_zero`,
  `twoColorParityCount_two_mul_mod_eight_iff_zero`.
* Arithmetic-progression characterization modulo $8$:
  `forall_evenRedCount_two_mul_mod_eight_iff`, `forall_oddRedCount_two_mul_mod_eight_iff`,
  `forall_twoColorParityCount_two_mul_mod_eight_iff`.
* Explicit modulo-$8$ congruences in nine modulus families:
  `twoColorParityCount_mod_eight_eight` through `twoColorParityCount_mod_eight_thirty`.
* Concrete four-case witnesses at $n = 1, 2, 3, 4$: `even_twoColorParityCount_witnesses`,
  `mod_eight_four_cases_witness`.

## Source correspondence

`2-color-ident.tex` (`arXiv:2607.07079`), Section 4:
* Generating-function steps -- and --:
  `two_smul_evenIdxEvenRedSeries_mul_pentagonalSeries`,
  `two_smul_evenIdxEvenRedSeries_dissection_mul`,
  `two_smul_evenIdxEvenRedSeries_zmod_sixteen_theta`,
  `two_smul_evenIdxEvenRedSeries_zmod_sixteen`, `evenIdxEvenRedSeries_zmod_eight`,
  `evenIdxEvenRedSeries_add_evenIdxOddRedSeries_zmod_eight`, `evenIdxOddRedSeries_zmod_eight`.
* Theorem , : `evenRedCount_two_mul_mod_eight*`,
  `oddRedCount_two_mul_mod_eight*`, `twoColorParityCount_two_mul_mod_eight_iff_zero`.
* Corollary : `forall_evenRedCount_two_mul_mod_eight_iff`,
  `forall_oddRedCount_two_mul_mod_eight_iff`, `forall_twoColorParityCount_two_mul_mod_eight_iff`.
* Remark following  (all 28 explicit mod-$8$ congruences across moduli $8, 12, 14, 16,
  18, 20, 24, 28, 30$): `twoColorParityCount_mod_eight_eight` through
  `twoColorParityCount_mod_eight_thirty`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_07079

open PowerSeries PaperLib.PowerSeries
open scoped PowerSeries

/-! ### Even-Indexed Generating Series and Odd-Square Series -/

/-- Ordinary generating series $\sum_{n \ge 0} F_0(2n) X^n$ of even-indexed `evenRedCount`. -/
@[expose] noncomputable def evenIdxEvenRedSeries (R : Type*) [Semiring R] : R⟦X⟧ :=
  dissect 2 0 (evenRedSeries R)

theorem evenIdxEvenRedSeries_def (R : Type*) [Semiring R] :
    evenIdxEvenRedSeries R = dissect 2 0 (evenRedSeries R) := rfl

@[simp, grind =] theorem coeff_evenIdxEvenRedSeries (R : Type*) [Semiring R] (n : ℕ) :
    coeff n (evenIdxEvenRedSeries R) = (evenRedCount (2 * n) : R) := by
  rw [evenIdxEvenRedSeries_def, coeff_dissect, add_zero, coeff_evenRedSeries]

@[simp] theorem map_evenIdxEvenRedSeries {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) :
    PowerSeries.map φ (evenIdxEvenRedSeries R) = evenIdxEvenRedSeries S := by
  ext n; simp

/-- Ordinary generating series $\sum_{n \ge 0} F_1(2n) X^n$ of even-indexed `oddRedCount`. -/
@[expose] noncomputable def evenIdxOddRedSeries (R : Type*) [Semiring R] : R⟦X⟧ :=
  dissect 2 0 (oddRedSeries R)

theorem evenIdxOddRedSeries_def (R : Type*) [Semiring R] :
    evenIdxOddRedSeries R = dissect 2 0 (oddRedSeries R) := rfl

@[simp, grind =] theorem coeff_evenIdxOddRedSeries (R : Type*) [Semiring R] (n : ℕ) :
    coeff n (evenIdxOddRedSeries R) = (oddRedCount (2 * n) : R) := by
  rw [evenIdxOddRedSeries_def, coeff_dissect, add_zero, coeff_oddRedSeries]

@[simp] theorem map_evenIdxOddRedSeries {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) :
    PowerSeries.map φ (evenIdxOddRedSeries R) = evenIdxOddRedSeries S := by
  ext n; simp

/-- Formal power series $\sum_{r \ge 1,\ r \text{ odd}} X^{r^2}$ over a semiring `R`. -/
@[expose] noncomputable def posOddSqSeries (R : Type*) [Semiring R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ if Odd (Nat.sqrt n) ∧ Nat.sqrt n ^ 2 = n then 1 else 0

theorem posOddSqSeries_def (R : Type*) [Semiring R] :
    posOddSqSeries R =
      PowerSeries.mk fun n ↦ if Odd (Nat.sqrt n) ∧ Nat.sqrt n ^ 2 = n then 1 else 0 := rfl

@[simp, grind =] theorem coeff_posOddSqSeries (R : Type*) [Semiring R] (n : ℕ) :
    coeff n (posOddSqSeries R) = if Odd (Nat.sqrt n) ∧ Nat.sqrt n ^ 2 = n then 1 else 0 :=
  coeff_mk n _

@[simp] theorem map_posOddSqSeries {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) :
    PowerSeries.map φ (posOddSqSeries R) = posOddSqSeries S := by
  ext n; rw [coeff_map, coeff_posOddSqSeries, coeff_posOddSqSeries]; split_ifs <;> simp

/-! ### Private Arithmetic and Power-Series Helpers -/

private lemma expand_expand_eq {R : Type*} [CommRing R] {a b c : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) (hab : a * b = c) (f : R⟦X⟧) :
    expand a ha (expand b hb f) = expand c hc f := by
  subst hab; exact (expand_mul a ha b hb f).symm

private lemma map_expand_eq {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {m : ℕ}
    (hm : m ≠ 0) (f : R⟦X⟧) :
    PowerSeries.map φ (expand m hm f) = expand m hm (PowerSeries.map φ f) := by
  ext n; rw [coeff_map, coeff_expand, coeff_expand]
  split_ifs
  · rw [coeff_map]
  · exact map_zero φ

private lemma map_pentagonalSeries_eq {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (pentagonalSeries R) = pentagonalSeries S := by
  ext n; rw [coeff_map]
  by_cases hn : n ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := hn
    rw [coeff_pentagonalSeries_pentagonal, coeff_pentagonalSeries_pentagonal, map_intCast]
  · rw [coeff_pentagonalSeries_eq_zero R hn, coeff_pentagonalSeries_eq_zero S hn, map_zero]

private lemma map_posSqSeries_eq {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) :
    PowerSeries.map φ (posSqSeries R) = posSqSeries S := by ext n; simp

private lemma ramanujanPhi_eq_one_add_two_mul_posSqSeries (R : Type*) [Semiring R] :
    ramanujanPhi R = 1 + 2 * posSqSeries R := by
  ext n
  rw [coeff_ramanujanPhi, map_add, coeff_one,
    show (2 : R⟦X⟧) = C (2 : R) from (map_ofNat C 2).symm, coeff_C_mul, coeff_posSqSeries]
  rcases eq_or_ne n 0 with rfl | hn <;> simp [*, Nat.one_le_iff_ne_zero]

private lemma dissect_two_smul {R : Type*} [Semiring R] (m r : ℕ) (f : R⟦X⟧) :
    dissect m r ((2 : ℕ) • f) = (2 : ℕ) • dissect m r f := by
  rw [two_smul, two_smul, dissect_add]

private lemma series_eq_zmod_of_two_smul {m : ℕ} (S : (ZMod (2 * m))⟦X⟧) (S' : (ZMod m)⟦X⟧)
    (c : ℕ → ℕ) (hS : ∀ n, coeff n S = (c n : ZMod (2 * m)))
    (hS' : ∀ n, coeff n S' = (c n : ZMod m))
    (T : ℤ⟦X⟧) (h : 2 • S = 2 * PowerSeries.map (Int.castRingHom (ZMod (2 * m))) T) :
    S' = PowerSeries.map (Int.castRingHom (ZMod m)) T := by
  ext n
  have hn := congrArg (coeff n) h
  rw [map_nsmul, hS, nsmul_eq_mul,
    show (2 : (ZMod (2 * m))⟦X⟧) = C (2 : ZMod (2 * m)) from (map_ofNat C 2).symm,
    coeff_C_mul, coeff_map] at hn
  have hsub : ((2 * (c n : ℤ) - 2 * coeff n T : ℤ) : ZMod (2 * m)) = 0 := by
    push_cast; exact sub_eq_zero.mpr (by simpa using hn)
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hsub
  have hdvd : (m : ℤ) ∣ (c n : ℤ) - coeff n T :=
    Int.dvd_of_mul_dvd_mul_left (by decide : (2 : ℤ) ≠ 0)
      (by simpa [Nat.cast_mul, mul_sub] using hsub)
  have hzero : (((c n : ℤ) - coeff n T : ℤ) : ZMod m) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
  push_cast at hzero
  rw [hS', sub_eq_zero.mp hzero, coeff_map]; rfl

private lemma exists_expand_two_eq_sq_add_two_mul (g : ℤ⟦X⟧) :
    ∃ h : ℤ⟦X⟧, expand 2 (NeZero.ne 2) g = g ^ 2 + (2 : ℤ) • h := by
  have hdvd : ∀ n : ℕ, ((2 : ℕ) : ℤ) ∣ coeff n (expand 2 (NeZero.ne 2) g - g ^ 2) := fun n ↦ by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    change (Int.castRingHom (ZMod 2)) (coeff n (expand 2 (NeZero.ne 2) g - g ^ 2)) = 0
    rw [← coeff_map, map_sub, map_expand_eq, map_pow, expand_two_eq_sq_zmod_two, sub_self,
      map_zero]
  refine ⟨PowerSeries.mk fun n ↦ coeff n (expand 2 (NeZero.ne 2) g - g ^ 2) / 2, ?_⟩
  ext n
  have h := Int.mul_ediv_cancel' (hdvd n)
  rw [map_add, map_zsmul, coeff_mk, zsmul_eq_mul, map_sub, Int.cast_ofNat]
  rw [map_sub, Nat.cast_ofNat] at h
  linarith

private lemma sq_ne_two_mul_sq {x y : ℕ} (hy : y ≠ 0) : x ^ 2 ≠ 2 * y ^ 2 := by
  intro h
  have hx : x ≠ 0 := by rintro rfl; simp [hy] at h
  have h2 := congrArg (fun k ↦ k.factorization 2) h
  simp only [Nat.factorization_mul two_ne_zero (pow_ne_zero 2 hy), Nat.factorization_pow,
    Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Nat.Prime.factorization_self Nat.prime_two] at h2
  omega

private lemma pos_and_sqrt_sq_iff {n : ℕ} :
    (1 ≤ n ∧ Nat.sqrt n ^ 2 = n) ↔ ∃ x : ℕ, 1 ≤ x ∧ n = x ^ 2 :=
  ⟨fun ⟨hn, hsq⟩ ↦ ⟨Nat.sqrt n, Nat.one_le_iff_ne_zero.mpr (by
      intro h0; rw [h0] at hsq; simp at hsq; omega), hsq.symm⟩,
   fun ⟨x, hx, hx'⟩ ↦ ⟨by rw [hx']; nlinarith, by rw [hx', Nat.sqrt_eq']⟩⟩

private lemma two_dvd_and_pos_sq_iff {n : ℕ} :
    (2 ∣ n ∧ 1 ≤ n / 2 ∧ Nat.sqrt (n / 2) ^ 2 = n / 2) ↔ ∃ x : ℕ, 1 ≤ x ∧ n = 2 * x ^ 2 := by
  rw [pos_and_sqrt_sq_iff]
  exact ⟨fun ⟨hd, x, hx, hdiv⟩ ↦ ⟨x, hx, by rw [← hdiv, Nat.mul_div_cancel' hd]⟩,
    fun ⟨x, hx, hx'⟩ ↦
      ⟨hx' ▸ dvd_mul_right 2 _, x, hx, by rw [hx', Nat.mul_div_cancel_left _ two_pos]⟩⟩

private lemma four_dvd_and_pos_sq_iff {n : ℕ} :
    (4 ∣ n ∧ 1 ≤ n / 4 ∧ Nat.sqrt (n / 4) ^ 2 = n / 4) ↔
      ∃ x : ℕ, 1 ≤ x ∧ Even x ∧ n = x ^ 2 := by
  rw [pos_and_sqrt_sq_iff]
  constructor
  · rintro ⟨hd, z, hz, hdiv⟩
    refine ⟨2 * z, by omega, ⟨z, by omega⟩, ?_⟩
    rw [← Nat.mul_div_cancel' hd, hdiv]; ring
  · rintro ⟨x, hx, ⟨z, rfl⟩, rfl⟩
    have h4 : (z + z) ^ 2 = 4 * z ^ 2 := by ring
    exact ⟨⟨z ^ 2, h4⟩, z, by omega, by rw [h4, Nat.mul_div_cancel_left _ (by decide : 0 < 4)]⟩

private lemma odd_sqrt_and_sq_iff {n : ℕ} :
    (Odd (Nat.sqrt n) ∧ Nat.sqrt n ^ 2 = n) ↔ ∃ x : ℕ, Odd x ∧ n = x ^ 2 :=
  ⟨fun ⟨ho, hsq⟩ ↦ ⟨Nat.sqrt n, ho, hsq.symm⟩,
   fun ⟨x, ho, hx⟩ ↦ by rw [hx, Nat.sqrt_eq']; exact ⟨ho, rfl⟩⟩

private lemma coeff_expand_posSq {R : Type*} [CommRing R] {m : ℕ} (hm : m ≠ 0) (n : ℕ) :
    coeff n (expand m hm (posSqSeries R)) =
      if m ∣ n ∧ 1 ≤ n / m ∧ Nat.sqrt (n / m) ^ 2 = n / m then 1 else 0 := by
  rw [coeff_expand, coeff_posSqSeries]
  by_cases h1 : m ∣ n <;> by_cases h2 : 1 ≤ n / m ∧ Nat.sqrt (n / m) ^ 2 = n / m <;> simp [h1, h2]

/-- The odd-square series equals `posSqSeries R - expand 4 _ (posSqSeries R)`. -/
theorem posOddSqSeries_eq_sub_expand_four (R : Type*) [CommRing R] :
    posOddSqSeries R = posSqSeries R - expand 4 (NeZero.ne 4) (posSqSeries R) := by
  ext n
  rw [coeff_posOddSqSeries, map_sub, coeff_posSqSeries, coeff_expand_posSq]
  by_cases hsq : ∃ x : ℕ, 1 ≤ x ∧ n = x ^ 2
  · obtain ⟨x, hx, rfl⟩ := hsq
    have h1 := pos_and_sqrt_sq_iff.mpr ⟨x, hx, rfl⟩
    rcases Nat.even_or_odd x with hev | hodd
    · have h4 := four_dvd_and_pos_sq_iff.mpr ⟨x, hx, hev, rfl⟩
      have ho : ¬ (Odd (Nat.sqrt (x ^ 2)) ∧ Nat.sqrt (x ^ 2) ^ 2 = x ^ 2) := by
        rw [odd_sqrt_and_sq_iff]; rintro ⟨y, hy, heq⟩
        exact Nat.not_odd_iff_even.mpr hev (Nat.pow_left_injective two_ne_zero heq ▸ hy)
      rw [ite_eq_right ho, ite_eq_left h1, ite_eq_left h4, sub_self]
    · have ho := odd_sqrt_and_sq_iff.mpr ⟨x, hodd, rfl⟩
      have h4 : ¬ (4 ∣ x ^ 2 ∧ 1 ≤ x ^ 2 / 4 ∧ Nat.sqrt (x ^ 2 / 4) ^ 2 = x ^ 2 / 4) := by
        rw [four_dvd_and_pos_sq_iff]; rintro ⟨y, _, hy, heq⟩
        exact Nat.not_even_iff_odd.mpr hodd (Nat.pow_left_injective two_ne_zero heq ▸ hy)
      rw [ite_eq_left ho, ite_eq_left h1, ite_eq_right h4, sub_zero]
  · have h1 : ¬ (1 ≤ n ∧ Nat.sqrt n ^ 2 = n) := by rw [pos_and_sqrt_sq_iff]; exact hsq
    have h4 : ¬ (4 ∣ n ∧ 1 ≤ n / 4 ∧ Nat.sqrt (n / 4) ^ 2 = n / 4) := by
      rw [four_dvd_and_pos_sq_iff]; rintro ⟨x, hx, _, heq⟩; exact hsq ⟨x, hx, heq⟩
    have ho : ¬ (Odd (Nat.sqrt n) ∧ Nat.sqrt n ^ 2 = n) := by
      rw [odd_sqrt_and_sq_iff]; rintro ⟨x, hodd, heq⟩
      exact hsq ⟨x, by obtain ⟨k, rfl⟩ := hodd; omega, heq⟩
    rw [ite_eq_right ho, ite_eq_right h1, ite_eq_right h4, sub_self]

private lemma dissect_two_zero_rescale_neg_one_posSqSeries (R : Type*) [CommRing R] :
    dissect 2 0 (rescale (-1) (posSqSeries R)) = expand 2 (NeZero.ne 2) (posSqSeries R) := by
  ext n
  rw [coeff_dissect, add_zero, coeff_rescale, coeff_posSqSeries, coeff_expand_posSq,
    show (-1 : R) ^ (2 * n) = 1 from (even_two_mul n).neg_one_pow, one_mul]
  have hiff : (1 ≤ 2 * n ∧ Nat.sqrt (2 * n) ^ 2 = 2 * n) ↔
      (2 ∣ n ∧ 1 ≤ n / 2 ∧ Nat.sqrt (n / 2) ^ 2 = n / 2) := by
    rw [pos_and_sqrt_sq_iff, two_dvd_and_pos_sq_iff]
    constructor
    · rintro ⟨x, hx, h2n⟩
      have hev : Even x := by
        by_contra hnot
        obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp hnot
        have : (2 * k + 1) ^ 2 = 2 * (2 * k ^ 2 + 2 * k) + 1 := by ring
        omega
      obtain ⟨k, rfl⟩ := hev
      refine ⟨k, by omega, ?_⟩
      have : (k + k) ^ 2 = 2 * (2 * k ^ 2) := by ring
      omega
    · rintro ⟨k, hk, rfl⟩; exact ⟨2 * k, by omega, by ring⟩
  simp [hiff]

private lemma mod_sixteen_even_poly {A : Type*} [CommRing A] {a b c d x y z v : A}
    (h16 : (16 : A) = 0) (hb : b = a + 2 * x) (hc : c = a ^ 2 - 2 * y) (hd : d = c ^ 2 - 2 * v)
    (hy : y = x ^ 2 + 2 * z) :
    a ^ 7 * d ^ 2 * (a ^ 14 - b ^ 6 * c ^ 4) + b ^ 5 * c ^ 11 * (a ^ 2 - b ^ 2) = 0 := by
  have h4b2 : 4 * b ^ 2 = 4 * a ^ 2 := by rw [hb]; linear_combination (a * x + x ^ 2) * h16
  have h4c2 : 4 * c ^ 2 = 4 * a ^ 4 := by rw [hc]; linear_combination (-a ^ 2 * y + y ^ 2) * h16
  have h4d2 : 4 * d ^ 2 = 4 * a ^ 8 := by
    rw [hd]; linear_combination (c ^ 2 + a ^ 4) * h4c2 + (-c ^ 2 * v + v ^ 2) * h16
  have h8y : 8 * y = 8 * x ^ 2 := by rw [hy]; linear_combination z * h16
  have h8y2 : 8 * y ^ 2 = 8 * x ^ 4 := by
    rw [hy]; linear_combination (2 * x ^ 2 * z + 2 * z ^ 2) * h16
  have hb6 : b ^ 6 = a ^ 6 - 4 * a ^ 5 * x - 4 * a ^ 4 * x ^ 2 := by
    rw [hb]
    linear_combination (a ^ 5 * x + 4 * a ^ 4 * x ^ 2 + 10 * a ^ 3 * x ^ 3 +
      15 * a ^ 2 * x ^ 4 + 12 * a * x ^ 5 + 4 * x ^ 6) * h16
  have hc4 : c ^ 4 = a ^ 8 + 8 * a ^ 6 * x ^ 2 + 8 * a ^ 4 * x ^ 4 := by
    rw [hc]
    linear_combination a ^ 6 * h8y + a ^ 4 * h8y2 +
      (-a ^ 6 * y + a ^ 4 * y ^ 2 - 2 * a ^ 2 * y ^ 3 + y ^ 4) * h16
  have hdiff : a ^ 14 - b ^ 6 * c ^ 4 =
      4 * (a ^ 13 * x - a ^ 12 * x ^ 2 - 2 * a ^ 10 * x ^ 4) := by
    rw [hb6, hc4]
    linear_combination (2 * a ^ 11 * x ^ 3 + 2 * a ^ 10 * x ^ 4 +
      2 * a ^ 9 * x ^ 5 + 2 * a ^ 8 * x ^ 6) * h16
  have hT1 : a ^ 7 * d ^ 2 * (a ^ 14 - b ^ 6 * c ^ 4) =
      4 * a ^ 28 * x - 4 * a ^ 27 * x ^ 2 - 8 * a ^ 25 * x ^ 4 := by
    rw [hdiff]
    linear_combination (a ^ 20 * x - a ^ 19 * x ^ 2 - 2 * a ^ 17 * x ^ 4) * h4d2
  have hb4 : 4 * b ^ 4 = 4 * a ^ 4 := by linear_combination (b ^ 2 + a ^ 2) * h4b2
  have hc10 : 4 * c ^ 10 = 4 * a ^ 20 := by
    linear_combination (c ^ 8 + c ^ 6 * a ^ 4 + c ^ 4 * a ^ 8 + c ^ 2 * a ^ 12 + a ^ 16) * h4c2
  have h4bc : 4 * b ^ 4 * c ^ 10 = 4 * a ^ 24 := by
    linear_combination c ^ 10 * hb4 + a ^ 4 * hc10
  have hT2 : b ^ 5 * c ^ 11 * (a ^ 2 - b ^ 2) =
      -4 * a ^ 28 * x + 4 * a ^ 27 * x ^ 2 + 8 * a ^ 25 * x ^ 4 := by
    have hab : a ^ 2 - b ^ 2 = 4 * (-x * (a + x)) := by rw [hb]; ring
    calc b ^ 5 * c ^ 11 * (a ^ 2 - b ^ 2)
        = (4 * b ^ 4 * c ^ 10) * (-x * (a + x) * b * c) := by rw [hab]; ring
      _ = 4 * a ^ 24 * (-x * (a + x) * (a + 2 * x) * (a ^ 2 - 2 * y)) := by rw [h4bc, hb, hc]
      _ = -4 * a ^ 28 * x + 4 * a ^ 27 * x ^ 2 + 8 * a ^ 25 * x ^ 4 := by
          linear_combination (a ^ 26 * x + 3 * a ^ 25 * x ^ 2) * h8y +
            (-a ^ 27 * x ^ 2 + a ^ 25 * x ^ 4 + a ^ 24 * x ^ 3 * y) * h16
  rw [hT1, hT2]; ring

private lemma mod_sixteen_odd_poly {A : Type*} [CommRing A] {a b c d x y z v : A}
    (h16 : (16 : A) = 0) (hb : b = a + 2 * x) (hc : c = a ^ 2 - 2 * y) (hd : d = c ^ 2 - 2 * v)
    (hy : y = x ^ 2 + 2 * z) :
    4 * a ^ 7 * c ^ 3 + 2 * b ^ 3 * a ^ 2 * d ^ 2 - 6 * b ^ 5 * d ^ 2 = 0 := by
  have h4c2 : 4 * c ^ 2 = 4 * a ^ 4 := by rw [hc]; linear_combination (-a ^ 2 * y + y ^ 2) * h16
  have h4d2 : 4 * d ^ 2 = 4 * a ^ 8 := by
    rw [hd]; linear_combination (c ^ 2 + a ^ 4) * h4c2 + (-c ^ 2 * v + v ^ 2) * h16
  have h8y : 8 * y = 8 * x ^ 2 := by rw [hy]; linear_combination z * h16
  have hT1 : 4 * a ^ 7 * c ^ 3 = 4 * a ^ 13 - 8 * a ^ 11 * x ^ 2 := by
    calc 4 * a ^ 7 * c ^ 3 = a ^ 7 * c * (4 * c ^ 2) := by ring
      _ = 4 * a ^ 13 - a ^ 11 * (8 * y) := by rw [h4c2, hc]; ring
      _ = 4 * a ^ 13 - 8 * a ^ 11 * x ^ 2 := by rw [h8y]; ring
  have hT2 : 2 * b ^ 3 * a ^ 2 * d ^ 2 - 6 * b ^ 5 * d ^ 2 =
      -4 * a ^ 13 + 8 * a ^ 11 * x ^ 2 := by
    have hfac : 2 * a ^ 2 - 6 * b ^ 2 = 4 * (-a ^ 2 - 6 * a * x - 6 * x ^ 2) := by rw [hb]; ring
    calc 2 * b ^ 3 * a ^ 2 * d ^ 2 - 6 * b ^ 5 * d ^ 2
        = (4 * d ^ 2) * (a + 2 * x) ^ 3 * (-a ^ 2 - 6 * a * x - 6 * x ^ 2) := by
          linear_combination b ^ 3 * d ^ 2 * hfac +
            4 * d ^ 2 * (-a ^ 2 - 6 * a * x - 6 * x ^ 2) * (b ^ 2 + b * (a + 2 * x) +
              (a + 2 * x) ^ 2) * hb
      _ = 4 * a ^ 8 * (a + 2 * x) ^ 3 * (-a ^ 2 - 6 * a * x - 6 * x ^ 2) := by rw [h4d2]
      _ = -4 * a ^ 13 + 8 * a ^ 11 * x ^ 2 := by
          linear_combination (-3 * a ^ 12 * x - 14 * a ^ 11 * x ^ 2 - 29 * a ^ 10 * x ^ 3 -
            30 * a ^ 9 * x ^ 4 - 12 * a ^ 8 * x ^ 5) * h16
  rw [add_sub_assoc, hT1, hT2]; ring

/-! ### Even-Indexed Dissections and Modulo-16 / Modulo-8 Generating-Function Identities -/

/-- Denominator-free generating-function identity for `2 • evenIdxEvenRedSeries R`:
$2 \bigl(\sum_{n \ge 0} F_0(2n) X^n\bigr) f_1^4 f_8^2 = f_4^5 + f_1^2 f_2 f_8^2$ in `R⟦X⟧`. -/
theorem two_smul_evenIdxEvenRedSeries_mul_pentagonalSeries (R : Type*) [CommRing R] :
    2 • evenIdxEvenRedSeries R * pentagonalSeries R ^ 4 *
        expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 2 =
      expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 5 +
        pentagonalSeries R ^ 2 * expand 2 (NeZero.ne 2) (pentagonalSeries R) *
          expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 2 := by
  set f1 := pentagonalSeries R
  set f2 := expand 2 (NeZero.ne 2) f1; set f4 := expand 4 (NeZero.ne 4) f1
  set f8 := expand 8 (NeZero.ne 8) f1; set f16 := expand 16 (NeZero.ne 16) f1
  have h14 : 2 • evenRedSeries R * (f2 ^ 4 * f8 * f16 ^ 2) =
      (f8 ^ 6 + f2 ^ 2 * f4 * f8 * f16 ^ 2) + 2 * X * f4 ^ 2 * f16 ^ 4 := by
    refine ((isUnit_pentagonalSeries R).pow 2).mul_left_cancel ?_
    have hbase := two_smul_evenRedSeries_mul_pentagonalSeries R
    have hdis := inv_f1_sq_dissection R
    calc f1 ^ 2 * (2 • evenRedSeries R * (f2 ^ 4 * f8 * f16 ^ 2))
        = (2 • evenRedSeries R * f1 ^ 2 * f2 ^ 2) * (f2 ^ 2 * f8 * f16 ^ 2) := by ring
      _ = (f2 ^ 5 * f8 * f16 ^ 2) + f1 ^ 2 * (f2 ^ 2 * f4 * f8 * f16 ^ 2) := by rw [hbase]; ring
      _ = f1 ^ 2 * ((f8 ^ 6 + f2 ^ 2 * f4 * f8 * f16 ^ 2) + 2 * X * f4 ^ 2 * f16 ^ 4) := by
            rw [hdis]; ring
  have hL : 2 • evenRedSeries R * (f2 ^ 4 * f8 * f16 ^ 2) =
      2 • evenRedSeries R * expand 2 (NeZero.ne 2) (f1 ^ 4 * f4 * f8 ^ 2) := by
    simp only [map_mul, map_pow, f2, f4, f8, f16,
      expand_expand_eq (NeZero.ne 2) (NeZero.ne 4) (NeZero.ne 8) rfl,
      expand_expand_eq (NeZero.ne 2) (NeZero.ne 8) (NeZero.ne 16) rfl]
  have hR : (f8 ^ 6 + f2 ^ 2 * f4 * f8 * f16 ^ 2) + 2 * X * f4 ^ 2 * f16 ^ 4 =
      expand 2 (NeZero.ne 2) (f4 ^ 6 + f1 ^ 2 * f2 * f4 * f8 ^ 2) +
        X * expand 2 (NeZero.ne 2) (2 * f2 ^ 2 * f8 ^ 4) := by
    simp only [map_add, map_mul, map_pow, map_ofNat, f2, f4, f8, f16,
      expand_expand_eq (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) rfl,
      expand_expand_eq (NeZero.ne 2) (NeZero.ne 4) (NeZero.ne 8) rfl,
      expand_expand_eq (NeZero.ne 2) (NeZero.ne 8) (NeZero.ne 16) rfl]
    ring
  have hdis0 : dissect 2 0 (2 • evenRedSeries R * (f2 ^ 4 * f8 * f16 ^ 2)) =
      f4 ^ 6 + f1 ^ 2 * f2 * f4 * f8 ^ 2 :=
    dissect_two_zero_of_eq (h14.trans hR)
  rw [hL, dissect_mul_expand (NeZero.ne 2) (by decide : 0 < 2), dissect_two_smul,
    ← evenIdxEvenRedSeries_def] at hdis0
  refine (isUnit_expand_pentagonalSeries R (NeZero.ne 4)).mul_right_cancel ?_
  calc (2 • evenIdxEvenRedSeries R * f1 ^ 4 * f8 ^ 2) * f4
      = 2 • evenIdxEvenRedSeries R * (f1 ^ 4 * f4 * f8 ^ 2) := by ring
    _ = (f4 ^ 5 + f1 ^ 2 * f2 * f8 ^ 2) * f4 := by rw [hdis0]; ring

/-- Denominator-free $2$-dissection of `2 • evenIdxEvenRedSeries R` obtained by substituting the
$2$-dissections of $1 / f_1^4$ and $1 / f_1^2$ in `R⟦X⟧`. -/
theorem two_smul_evenIdxEvenRedSeries_dissection_mul (R : Type*) [CommRing R] :
    2 • evenIdxEvenRedSeries R *
        (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 14 *
          expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 6 *
          expand 16 (NeZero.ne 16) (pentagonalSeries R) ^ 2) =
      expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 19 *
          expand 16 (NeZero.ne 16) (pentagonalSeries R) ^ 2 +
        expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 10 *
          expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 11 +
        X * (4 * expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 4 *
            expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 7 *
            expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 8 *
            expand 16 (NeZero.ne 16) (pentagonalSeries R) ^ 2 +
          2 * expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 10 *
            expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 *
            expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 5 *
            expand 16 (NeZero.ne 16) (pentagonalSeries R) ^ 4) := by
  set f1 := pentagonalSeries R
  set f2 := expand 2 (NeZero.ne 2) f1; set f4 := expand 4 (NeZero.ne 4) f1
  set f8 := expand 8 (NeZero.ne 8) f1; set f16 := expand 16 (NeZero.ne 16) f1
  refine ((isUnit_pentagonalSeries R).pow 4).mul_left_cancel ?_
  have h15 := two_smul_evenIdxEvenRedSeries_mul_pentagonalSeries R
  have hd4 := inv_f1_pow_four_dissection R
  have hd2 := inv_f1_sq_dissection R
  calc f1 ^ 4 * (2 • evenIdxEvenRedSeries R * (f2 ^ 14 * f8 ^ 6 * f16 ^ 2))
      = (2 • evenIdxEvenRedSeries R * f1 ^ 4 * f8 ^ 2) * (f2 ^ 14 * f8 ^ 4 * f16 ^ 2) := by ring
    _ = f4 ^ 5 * (f2 ^ 14 * f8 ^ 4) * f16 ^ 2 +
          f1 ^ 2 * f2 ^ 10 * f8 ^ 5 * (f2 ^ 5 * f8 * f16 ^ 2) := by rw [h15]; ring
    _ = f1 ^ 4 * (f4 ^ 19 * f16 ^ 2 + f2 ^ 10 * f8 ^ 11 +
          X * (4 * f2 ^ 4 * f4 ^ 7 * f8 ^ 8 * f16 ^ 2 +
            2 * f2 ^ 10 * f4 ^ 2 * f8 ^ 5 * f16 ^ 4)) := by rw [hd4, hd2]; ring

/-- Modulo-$16$ theta representation of `2 • evenIdxEvenRedSeries (ZMod 16)`:
$2 \sum_{n \ge 0} F_0(2n) X^n \equiv \varphi(X^2) + \varphi(X^4) + 6 X \psi(X^8) \pmod{16}$. -/
theorem two_smul_evenIdxEvenRedSeries_zmod_sixteen_theta :
    2 • evenIdxEvenRedSeries (ZMod 16) =
      expand 2 (NeZero.ne 2) (ramanujanPhi (ZMod 16)) +
        expand 4 (NeZero.ne 4) (ramanujanPhi (ZMod 16)) +
        6 * X * expand 8 (NeZero.ne 8) (ramanujanPsi (ZMod 16)) := by
  set f1 := pentagonalSeries (ZMod 16)
  set f2 := expand 2 (NeZero.ne 2) f1; set f4 := expand 4 (NeZero.ne 4) f1
  set f8 := expand 8 (NeZero.ne 8) f1; set f16 := expand 16 (NeZero.ne 16) f1
  have hu : IsUnit (f2 ^ 14 * f4 ^ 2 * f8 ^ 6 * f16 ^ 2) :=
    ((((isUnit_expand_pentagonalSeries (ZMod 16) (NeZero.ne 2)).pow 14).mul
      ((isUnit_expand_pentagonalSeries (ZMod 16) (NeZero.ne 4)).pow 2)).mul
      ((isUnit_expand_pentagonalSeries (ZMod 16) (NeZero.ne 8)).pow 6)).mul
      ((isUnit_expand_pentagonalSeries (ZMod 16) (NeZero.ne 16)).pow 2)
  refine hu.mul_right_cancel ?_
  have hphi2 : expand 2 (NeZero.ne 2) (ramanujanPhi (ZMod 16)) * f2 ^ 2 * f8 ^ 2 = f4 ^ 5 := by
    have h := congrArg (expand 2 (NeZero.ne 2))
      (ramanujanPhi_mul_pentagonalSeries_sq_mul_expand_four_sq (R := ZMod 16))
    simpa only [map_mul, map_pow, f1, f2, f4, f8,
      expand_expand_eq (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) rfl,
      expand_expand_eq (NeZero.ne 2) (NeZero.ne 4) (NeZero.ne 8) rfl] using h
  have hphi4 : expand 4 (NeZero.ne 4) (ramanujanPhi (ZMod 16)) * f4 ^ 2 * f16 ^ 2 = f8 ^ 5 := by
    have h := congrArg (expand 4 (NeZero.ne 4))
      (ramanujanPhi_mul_pentagonalSeries_sq_mul_expand_four_sq (R := ZMod 16))
    simpa only [map_mul, map_pow, f1, f4, f8, f16,
      expand_expand_eq (NeZero.ne 4) (NeZero.ne 2) (NeZero.ne 8) rfl,
      expand_expand_eq (NeZero.ne 4) (NeZero.ne 4) (NeZero.ne 16) rfl] using h
  have hpsi8 : f8 * expand 8 (NeZero.ne 8) (ramanujanPsi (ZMod 16)) = f16 ^ 2 := by
    have h := congrArg (expand 8 (NeZero.ne 8)) (pentagonalSeries_mul_ramanujanPsi (R := ZMod 16))
    simpa only [map_mul, map_pow, f1, f8, f16,
      expand_expand_eq (NeZero.ne 8) (NeZero.ne 2) (NeZero.ne 16) rfl] using h
  obtain ⟨Q, hQ⟩ := exists_pentagonalSeries_sq_eq_expand_two_add_two_mul
  set xZ := expand 2 (NeZero.ne 2) Q
  set yZ := expand 4 (NeZero.ne 4) Q
  set vZ := expand 8 (NeZero.ne 8) Q
  obtain ⟨zZ, hzZ⟩ := exists_expand_two_eq_sq_add_two_mul xZ
  let φ16 : ℤ⟦X⟧ →+* (ZMod 16)⟦X⟧ := PowerSeries.map (Int.castRingHom (ZMod 16))
  have h16 : (16 : (ZMod 16)⟦X⟧) = 0 := by
    rw [show (16 : (ZMod 16)⟦X⟧) = C ((16 : ℕ) : ZMod 16) from (map_ofNat C 16).symm,
      ZMod.natCast_self, map_zero]
  have hexp : ∀ {m k : ℕ} (hm : m ≠ 0) (hk : k ≠ 0), m * 2 = k →
      expand m hm f1 ^ 2 = expand k hk f1 + 2 * φ16 (expand m hm Q) := fun {m k} hm hk hmk ↦ by
    have h := congrArg (fun g ↦ φ16 (expand m hm g)) hQ
    simpa only [φ16, f1, map_pow, map_add, map_zsmul, zsmul_eq_mul, Int.cast_ofNat, map_mul,
      map_ofNat, map_expand_eq, map_pentagonalSeries_eq,
      expand_expand_eq hm (NeZero.ne 2) hk hmk] using h
  have hf2sq : f2 ^ 2 = f4 + 2 * φ16 xZ := hexp (NeZero.ne 2) (NeZero.ne 4) rfl
  have hf8eq : f8 = f4 ^ 2 - 2 * φ16 yZ := by
    linear_combination -(hexp (NeZero.ne 4) (NeZero.ne 8) rfl)
  have hf16eq : f16 = f8 ^ 2 - 2 * φ16 vZ := by
    linear_combination -(hexp (NeZero.ne 8) (NeZero.ne 16) rfl)
  have hyeq : φ16 yZ = φ16 xZ ^ 2 + 2 * φ16 zZ := by
    have h := congrArg φ16 hzZ
    rw [expand_expand_eq (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) rfl Q,
      map_add, map_pow, map_zsmul, zsmul_eq_mul] at h
    simpa only [Int.cast_ofNat] using h
  have heven := mod_sixteen_even_poly h16 hf2sq hf8eq hf16eq hyeq
  have hodd := mod_sixteen_odd_poly h16 hf2sq hf8eq hf16eq hyeq
  have hL : 2 • evenIdxEvenRedSeries (ZMod 16) * (f2 ^ 14 * f4 ^ 2 * f8 ^ 6 * f16 ^ 2) =
      f4 ^ 21 * f16 ^ 2 + f2 ^ 10 * f4 ^ 2 * f8 ^ 11 +
        X * (4 * f2 ^ 4 * f4 ^ 9 * f8 ^ 8 * f16 ^ 2 +
          2 * f2 ^ 10 * f4 ^ 4 * f8 ^ 5 * f16 ^ 4) := by
    calc _ = (2 • evenIdxEvenRedSeries (ZMod 16) * (f2 ^ 14 * f8 ^ 6 * f16 ^ 2)) * f4 ^ 2 := by
            ring
      _ = _ := by rw [two_smul_evenIdxEvenRedSeries_dissection_mul (ZMod 16)]; ring
  have hR : (expand 2 (NeZero.ne 2) (ramanujanPhi (ZMod 16)) +
        expand 4 (NeZero.ne 4) (ramanujanPhi (ZMod 16)) +
        6 * X * expand 8 (NeZero.ne 8) (ramanujanPsi (ZMod 16))) *
        (f2 ^ 14 * f4 ^ 2 * f8 ^ 6 * f16 ^ 2) =
      f2 ^ 12 * f4 ^ 7 * f8 ^ 4 * f16 ^ 2 + f2 ^ 14 * f8 ^ 11 +
        X * (6 * f2 ^ 14 * f4 ^ 2 * f8 ^ 5 * f16 ^ 4) := by
    calc _ = (expand 2 (NeZero.ne 2) (ramanujanPhi (ZMod 16)) * f2 ^ 2 * f8 ^ 2) *
              (f2 ^ 12 * f4 ^ 2 * f8 ^ 4 * f16 ^ 2) +
            (expand 4 (NeZero.ne 4) (ramanujanPhi (ZMod 16)) * f4 ^ 2 * f16 ^ 2) *
              (f2 ^ 14 * f8 ^ 6) +
            6 * X * (f8 * expand 8 (NeZero.ne 8) (ramanujanPsi (ZMod 16))) *
              (f2 ^ 14 * f4 ^ 2 * f8 ^ 5 * f16 ^ 2) := by ring
      _ = _ := by rw [hphi2, hphi4, hpsi8]; ring
  rw [hL, hR]
  linear_combination heven + X * f2 ^ 4 * f4 ^ 2 * f8 ^ 5 * f16 ^ 2 * hodd

/-- Modulo-$16$ generating-function congruence for `2 • evenIdxEvenRedSeries (ZMod 16)`:
$2 \sum_{n \ge 0} F_0(2n) X^n \equiv 3 \varphi(X) + \varphi(X^2) - 2 \varphi(X^4) \pmod{16}$. -/
theorem two_smul_evenIdxEvenRedSeries_zmod_sixteen :
    2 • evenIdxEvenRedSeries (ZMod 16) =
      3 * ramanujanPhi (ZMod 16) + expand 2 (NeZero.ne 2) (ramanujanPhi (ZMod 16)) -
        2 * expand 4 (NeZero.ne 4) (ramanujanPhi (ZMod 16)) := by
  have hphi := ramanujanPhi_two_dissection (ZMod 16)
  rw [two_smul_evenIdxEvenRedSeries_zmod_sixteen_theta]
  linear_combination -3 * hphi

/-- Modulo-$8$ generating series for `evenRedCount` on even arguments in `expand 4` form:
$\sum_{n \ge 0} F_0(2n) X^n \equiv 1 + 3 \sum_{r \ge 1} X^{r^2} + \sum_{r \ge 1} X^{2 r^2}
- 2 \sum_{r \ge 1} X^{4 r^2} \pmod 8$. -/
theorem evenIdxEvenRedSeries_zmod_eight_eq_sub :
    evenIdxEvenRedSeries (ZMod 8) =
      1 + 3 * posSqSeries (ZMod 8) + expand 2 (NeZero.ne 2) (posSqSeries (ZMod 8)) -
        2 * expand 4 (NeZero.ne 4) (posSqSeries (ZMod 8)) := by
  have h16 := two_smul_evenIdxEvenRedSeries_zmod_sixteen
  rw [ramanujanPhi_eq_one_add_two_mul_posSqSeries, map_add, map_one, map_mul, map_ofNat,
    map_add, map_one, map_mul, map_ofNat] at h16
  have h8 := series_eq_zmod_of_two_smul (m := 8)
    (evenIdxEvenRedSeries (ZMod 16)) (evenIdxEvenRedSeries (ZMod 8))
    (fun n ↦ evenRedCount (2 * n)) (coeff_evenIdxEvenRedSeries (ZMod 16))
    (coeff_evenIdxEvenRedSeries (ZMod 8))
    (1 + 3 * posSqSeries ℤ + expand 2 (NeZero.ne 2) (posSqSeries ℤ) -
      2 * expand 4 (NeZero.ne 4) (posSqSeries ℤ)) <| by
    rw [h16]
    simp only [map_sub, map_add, map_mul, map_one, map_ofNat, map_expand_eq, map_posSqSeries_eq]
    ring
  simpa only [map_sub, map_add, map_mul, map_one, map_ofNat, map_expand_eq,
    map_posSqSeries_eq] using h8

/-- Modulo-$8$ generating series for `evenRedCount` on even arguments:
$\sum_{n \ge 0} F_0(2n) X^n \equiv 1 + \sum_{r \ge 1} X^{r^2} + \sum_{r \ge 1} X^{2 r^2}
+ 2 \sum_{r \ge 1,\ r \text{ odd}} X^{r^2} \pmod 8$. -/
theorem evenIdxEvenRedSeries_zmod_eight :
    evenIdxEvenRedSeries (ZMod 8) =
      1 + posSqSeries (ZMod 8) + expand 2 (NeZero.ne 2) (posSqSeries (ZMod 8)) +
        2 * posOddSqSeries (ZMod 8) := by
  rw [evenIdxEvenRedSeries_zmod_eight_eq_sub, posOddSqSeries_eq_sub_expand_four]; ring

/-- Modulo-$8$ sum of even-indexed generating series:
$\sum_{n \ge 0} (F_0(2n) + F_1(2n)) X^n \equiv 1 + 6 \sum_{r \ge 1} X^{2 r^2}
+ 4 \sum_{r \ge 1} X^{r^2} \pmod 8$. -/
theorem evenIdxEvenRedSeries_add_evenIdxOddRedSeries_zmod_eight :
    evenIdxEvenRedSeries (ZMod 8) + evenIdxOddRedSeries (ZMod 8) =
      1 + 6 * expand 2 (NeZero.ne 2) (posSqSeries (ZMod 8)) + 4 * posSqSeries (ZMod 8) := by
  have hsum : evenRedSeries (ZMod 8) + oddRedSeries (ZMod 8) =
      1 + 6 * rescale (-1) (posSqSeries (ZMod 8)) +
        4 * expand 2 (NeZero.ne 2) (posSqSeries (ZMod 8)) := by
    rw [evenRedSeries_add_oddRedSeries, twoColorSeries_eq_overpartitionSeries,
      overpartitionSeries_zmod_eight, ramanujanPhi_eq_one_add_two_mul_posSqSeries,
      map_add, map_one, map_mul, map_ofNat, map_add, map_one, map_mul, map_ofNat]
    ring
  have hdis := congrArg (dissect 2 0) hsum
  rw [dissect_add, ← evenIdxEvenRedSeries_def, ← evenIdxOddRedSeries_def,
    dissect_add, dissect_add, dissect_one_zero (NeZero.ne 2),
    show (6 : (ZMod 8)⟦X⟧) = C (6 : ZMod 8) from (map_ofNat C 6).symm,
    show (4 : (ZMod 8)⟦X⟧) = C (4 : ZMod 8) from (map_ofNat C 4).symm,
    dissect_C_mul, dissect_C_mul, dissect_two_zero_rescale_neg_one_posSqSeries,
    dissect_expand_zero (NeZero.ne 2)] at hdis
  simpa only [map_ofNat] using hdis

/-- Modulo-$8$ generating series for `oddRedCount` on even arguments:
$\sum_{n \ge 0} F_1(2n) X^n \equiv \sum_{r \ge 1} X^{r^2} + 5 \sum_{r \ge 1} X^{2 r^2}
+ 2 \sum_{r \ge 1} X^{4 r^2} \pmod 8$. -/
theorem evenIdxOddRedSeries_zmod_eight :
    evenIdxOddRedSeries (ZMod 8) =
      posSqSeries (ZMod 8) + 5 * expand 2 (NeZero.ne 2) (posSqSeries (ZMod 8)) +
        2 * expand 4 (NeZero.ne 4) (posSqSeries (ZMod 8)) := by
  linear_combination evenIdxEvenRedSeries_add_evenIdxOddRedSeries_zmod_eight -
    evenIdxEvenRedSeries_zmod_eight_eq_sub

/-! ### Four-Case Characterizations Modulo 8 on Even Arguments -/

private lemma coeff_evenRed_two_mul_zmod_eight_pos {n : ℕ} (hn : 1 ≤ n) :
    (evenRedCount (2 * n) : ZMod 8) =
      (if 1 ≤ n ∧ Nat.sqrt n ^ 2 = n then (3 : ZMod 8) else 0) +
        (if 2 ∣ n ∧ 1 ≤ n / 2 ∧ Nat.sqrt (n / 2) ^ 2 = n / 2 then (1 : ZMod 8) else 0) -
        (if 4 ∣ n ∧ 1 ≤ n / 4 ∧ Nat.sqrt (n / 4) ^ 2 = n / 4 then (2 : ZMod 8) else 0) := by
  have h := congrArg (coeff n) evenIdxEvenRedSeries_zmod_eight_eq_sub
  rw [coeff_evenIdxEvenRedSeries,
    show (3 : (ZMod 8)⟦X⟧) = C (3 : ZMod 8) from (map_ofNat C 3).symm,
    show (2 : (ZMod 8)⟦X⟧) = C (2 : ZMod 8) from (map_ofNat C 2).symm] at h
  rw [h, map_sub, map_add, map_add, coeff_one, ite_eq_right (show n ≠ 0 by omega), zero_add,
    coeff_C_mul, coeff_C_mul, coeff_posSqSeries, coeff_expand_posSq, coeff_expand_posSq]
  congr 1; · congr 1; split_ifs <;> ring
  · split_ifs <;> ring

private lemma coeff_oddRed_two_mul_zmod_eight (n : ℕ) :
    (oddRedCount (2 * n) : ZMod 8) =
      (if 1 ≤ n ∧ Nat.sqrt n ^ 2 = n then (1 : ZMod 8) else 0) +
        (if 2 ∣ n ∧ 1 ≤ n / 2 ∧ Nat.sqrt (n / 2) ^ 2 = n / 2 then (5 : ZMod 8) else 0) +
        (if 4 ∣ n ∧ 1 ≤ n / 4 ∧ Nat.sqrt (n / 4) ^ 2 = n / 4 then (2 : ZMod 8) else 0) := by
  have h := congrArg (coeff n) evenIdxOddRedSeries_zmod_eight
  rw [coeff_evenIdxOddRedSeries,
    show (5 : (ZMod 8)⟦X⟧) = C (5 : ZMod 8) from (map_ofNat C 5).symm,
    show (2 : (ZMod 8)⟦X⟧) = C (2 : ZMod 8) from (map_ofNat C 2).symm] at h
  rw [h, map_add, map_add, coeff_C_mul, coeff_C_mul, coeff_posSqSeries, coeff_expand_posSq,
    coeff_expand_posSq]
  congr 1; · congr 1; split_ifs <;> ring
  · split_ifs <;> ring

private lemma flags_of_odd_sq {n : ℕ} (h : ∃ x : ℕ, Odd x ∧ n = x ^ 2) :
    (1 ≤ n ∧ Nat.sqrt n ^ 2 = n) ∧
      ¬ (2 ∣ n ∧ 1 ≤ n / 2 ∧ Nat.sqrt (n / 2) ^ 2 = n / 2) ∧
      ¬ (4 ∣ n ∧ 1 ≤ n / 4 ∧ Nat.sqrt (n / 4) ^ 2 = n / 4) := by
  obtain ⟨x, hodd, rfl⟩ := h
  have hx : 1 ≤ x := by obtain ⟨k, rfl⟩ := hodd; omega
  refine ⟨pos_and_sqrt_sq_iff.mpr ⟨x, hx, rfl⟩, ?_, ?_⟩
  · rw [two_dvd_and_pos_sq_iff]; rintro ⟨y, hy, heq⟩; exact sq_ne_two_mul_sq (by omega) heq
  · rw [four_dvd_and_pos_sq_iff]; rintro ⟨y, _, hy, heq⟩
    exact Nat.not_even_iff_odd.mpr hodd (Nat.pow_left_injective two_ne_zero heq ▸ hy)

private lemma flags_of_even_sq {n : ℕ} (h : ∃ x : ℕ, 1 ≤ x ∧ Even x ∧ n = x ^ 2) :
    (1 ≤ n ∧ Nat.sqrt n ^ 2 = n) ∧
      ¬ (2 ∣ n ∧ 1 ≤ n / 2 ∧ Nat.sqrt (n / 2) ^ 2 = n / 2) ∧
      (4 ∣ n ∧ 1 ≤ n / 4 ∧ Nat.sqrt (n / 4) ^ 2 = n / 4) := by
  obtain ⟨x, hx, hev, rfl⟩ := h
  refine ⟨pos_and_sqrt_sq_iff.mpr ⟨x, hx, rfl⟩, ?_, four_dvd_and_pos_sq_iff.mpr ⟨x, hx, hev, rfl⟩⟩
  rw [two_dvd_and_pos_sq_iff]; rintro ⟨y, hy, heq⟩; exact sq_ne_two_mul_sq (by omega) heq

private lemma flags_of_two_mul_sq {n : ℕ} (h : ∃ x : ℕ, 1 ≤ x ∧ n = 2 * x ^ 2) :
    ¬ (1 ≤ n ∧ Nat.sqrt n ^ 2 = n) ∧
      (2 ∣ n ∧ 1 ≤ n / 2 ∧ Nat.sqrt (n / 2) ^ 2 = n / 2) ∧
      ¬ (4 ∣ n ∧ 1 ≤ n / 4 ∧ Nat.sqrt (n / 4) ^ 2 = n / 4) := by
  obtain ⟨x, hx, rfl⟩ := h
  refine ⟨?_, two_dvd_and_pos_sq_iff.mpr ⟨x, hx, rfl⟩, ?_⟩
  · rw [pos_and_sqrt_sq_iff]; rintro ⟨y, _, heq⟩; exact sq_ne_two_mul_sq (by omega) heq.symm
  · rw [four_dvd_and_pos_sq_iff]; rintro ⟨y, _, _, heq⟩; exact sq_ne_two_mul_sq (by omega) heq.symm

private lemma flags_of_not_pos {n : ℕ}
    (h1 : ∀ x : ℕ, 1 ≤ x → n ≠ x ^ 2) (h2 : ∀ x : ℕ, 1 ≤ x → n ≠ 2 * x ^ 2) :
    ¬ (1 ≤ n ∧ Nat.sqrt n ^ 2 = n) ∧
      ¬ (2 ∣ n ∧ 1 ≤ n / 2 ∧ Nat.sqrt (n / 2) ^ 2 = n / 2) ∧
      ¬ (4 ∣ n ∧ 1 ≤ n / 4 ∧ Nat.sqrt (n / 4) ^ 2 = n / 4) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [pos_and_sqrt_sq_iff]; rintro ⟨x, hx, heq⟩; exact h1 x hx heq
  · rw [two_dvd_and_pos_sq_iff]; rintro ⟨x, hx, heq⟩; exact h2 x hx heq
  · rw [four_dvd_and_pos_sq_iff]; rintro ⟨x, hx, _, heq⟩; exact h1 x hx heq

/-- Modulo-$8$ value of `evenRedCount (2 * n)` when `n` is an odd square:
`F_0(2 x^2) ≡ 3 [MOD 8]`. -/
theorem evenRedCount_two_mul_mod_eight_of_odd_sq {n : ℕ}
    (h : ∃ x : ℕ, Odd x ∧ n = x ^ 2) : evenRedCount (2 * n) ≡ 3 [MOD 8] := by
  obtain ⟨h1, h2, h4⟩ := flags_of_odd_sq h
  rw [← ZMod.natCast_eq_natCast_iff, coeff_evenRed_two_mul_zmod_eight_pos h1.1]
  simp only [h1, h2, h4, ↓reduceIte]; decide

/-- Modulo-$8$ value of `evenRedCount (2 * n)` when `n` is a positive even square:
`F_0(2 x^2) ≡ 1 [MOD 8]`. -/
theorem evenRedCount_two_mul_mod_eight_of_even_sq {n : ℕ}
    (h : ∃ x : ℕ, 1 ≤ x ∧ Even x ∧ n = x ^ 2) : evenRedCount (2 * n) ≡ 1 [MOD 8] := by
  obtain ⟨h1, h2, h4⟩ := flags_of_even_sq h
  rw [← ZMod.natCast_eq_natCast_iff, coeff_evenRed_two_mul_zmod_eight_pos h1.1]
  simp only [h1, h2, h4, ↓reduceIte]; decide

/-- Modulo-$8$ value of `evenRedCount (2 * n)` when `n` is twice a positive square:
`F_0(4 x^2) ≡ 1 [MOD 8]`. -/
theorem evenRedCount_two_mul_mod_eight_of_two_mul_sq {n : ℕ}
    (h : ∃ x : ℕ, 1 ≤ x ∧ n = 2 * x ^ 2) : evenRedCount (2 * n) ≡ 1 [MOD 8] := by
  obtain ⟨h1, h2, h4⟩ := flags_of_two_mul_sq h
  have hn : 1 ≤ n := by obtain ⟨x, hx, rfl⟩ := h; nlinarith
  rw [← ZMod.natCast_eq_natCast_iff, coeff_evenRed_two_mul_zmod_eight_pos hn]
  simp only [h1, h2, h4, ↓reduceIte]; decide

/-- Modulo-$8$ vanishing of `evenRedCount (2 * n)` when `n` is neither a square nor twice a
square. -/
theorem evenRedCount_two_mul_mod_eight_of_not {n : ℕ}
    (h1 : ∀ x : ℕ, n ≠ x ^ 2) (h2 : ∀ x : ℕ, n ≠ 2 * x ^ 2) :
    evenRedCount (2 * n) ≡ 0 [MOD 8] := by
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (by simpa using h1 0)
  obtain ⟨hf1, hf2, hf4⟩ := flags_of_not_pos (fun x _ ↦ h1 x) (fun x _ ↦ h2 x)
  rw [← ZMod.natCast_eq_natCast_iff, coeff_evenRed_two_mul_zmod_eight_pos hn]
  simp only [hf1, hf2, hf4, ↓reduceIte]; decide

/-- Complete four-case modulo-$8$ characterization of `evenRedCount (2 * n)` for $n \ge 1$. -/
theorem evenRedCount_two_mul_mod_eight {n : ℕ} (hn : 1 ≤ n)
    [Decidable (∃ x : ℕ, Odd x ∧ n = x ^ 2)]
    [Decidable (∃ x : ℕ, 1 ≤ x ∧ Even x ∧ n = x ^ 2)]
    [Decidable (∃ x : ℕ, 1 ≤ x ∧ n = 2 * x ^ 2)] :
    evenRedCount (2 * n) ≡
      if ∃ x : ℕ, Odd x ∧ n = x ^ 2 then 3
      else if ∃ x : ℕ, 1 ≤ x ∧ Even x ∧ n = x ^ 2 then 1
      else if ∃ x : ℕ, 1 ≤ x ∧ n = 2 * x ^ 2 then 1
      else 0 [MOD 8] := by
  split_ifs with h1 h2 h3
  · exact evenRedCount_two_mul_mod_eight_of_odd_sq h1
  · exact evenRedCount_two_mul_mod_eight_of_even_sq h2
  · exact evenRedCount_two_mul_mod_eight_of_two_mul_sq h3
  · refine evenRedCount_two_mul_mod_eight_of_not (fun x heq ↦ ?_) (fun x heq ↦ ?_)
    · have hx : 1 ≤ x := Nat.one_le_iff_ne_zero.mpr (by rintro rfl; simp at heq; omega)
      rcases Nat.even_or_odd x with hev | hodd
      · exact h2 ⟨x, hx, hev, heq⟩
      · exact h1 ⟨x, hodd, heq⟩
    · exact h3 ⟨x, Nat.one_le_iff_ne_zero.mpr (by rintro rfl; simp at heq; omega), heq⟩

/-- For `n ≥ 1`, `evenRedCount (2 * n) ≡ 0 [MOD 8]` if and only if `n` is neither a square nor
twice a square. -/
theorem evenRedCount_two_mul_mod_eight_iff_zero {n : ℕ} (hn : 1 ≤ n) :
    evenRedCount (2 * n) ≡ 0 [MOD 8] ↔
      ¬ ((∃ x : ℕ, n = x ^ 2) ∨ (∃ x : ℕ, n = 2 * x ^ 2)) := by
  refine ⟨fun h0 hor ↦ ?_, fun hnot ↦ evenRedCount_two_mul_mod_eight_of_not
    (fun x heq ↦ hnot (Or.inl ⟨x, heq⟩)) (fun x heq ↦ hnot (Or.inr ⟨x, heq⟩))⟩
  rcases hor with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · have hx : 1 ≤ x := Nat.one_le_iff_ne_zero.mpr (by rintro rfl; simp at hn)
    rcases Nat.even_or_odd x with hev | hodd
    · have h := (evenRedCount_two_mul_mod_eight_of_even_sq ⟨x, hx, hev, rfl⟩).symm.trans h0
      norm_num [Nat.ModEq] at h
    · have h := (evenRedCount_two_mul_mod_eight_of_odd_sq ⟨x, hodd, rfl⟩).symm.trans h0
      norm_num [Nat.ModEq] at h
  · have hx : 1 ≤ x := Nat.one_le_iff_ne_zero.mpr (by rintro rfl; simp at hn)
    have h := (evenRedCount_two_mul_mod_eight_of_two_mul_sq ⟨x, hx, rfl⟩).symm.trans h0
    norm_num [Nat.ModEq] at h

/-- Modulo-$8$ value of `oddRedCount (2 * n)` when `n` is an odd square:
`F_1(2 x^2) ≡ 1 [MOD 8]`. -/
theorem oddRedCount_two_mul_mod_eight_of_odd_sq {n : ℕ}
    (h : ∃ x : ℕ, Odd x ∧ n = x ^ 2) : oddRedCount (2 * n) ≡ 1 [MOD 8] := by
  obtain ⟨h1, h2, h4⟩ := flags_of_odd_sq h
  rw [← ZMod.natCast_eq_natCast_iff, coeff_oddRed_two_mul_zmod_eight]
  simp only [h1, h2, h4, ↓reduceIte]; decide

/-- Modulo-$8$ value of `oddRedCount (2 * n)` when `n` is a positive even square:
`F_1(2 x^2) ≡ 3 [MOD 8]`. -/
theorem oddRedCount_two_mul_mod_eight_of_even_sq {n : ℕ}
    (h : ∃ x : ℕ, 1 ≤ x ∧ Even x ∧ n = x ^ 2) : oddRedCount (2 * n) ≡ 3 [MOD 8] := by
  obtain ⟨h1, h2, h4⟩ := flags_of_even_sq h
  rw [← ZMod.natCast_eq_natCast_iff, coeff_oddRed_two_mul_zmod_eight]
  simp only [h1, h2, h4, ↓reduceIte]; decide

/-- Modulo-$8$ value of `oddRedCount (2 * n)` when `n` is twice a positive square:
`F_1(4 x^2) ≡ 5 [MOD 8]`. -/
theorem oddRedCount_two_mul_mod_eight_of_two_mul_sq {n : ℕ}
    (h : ∃ x : ℕ, 1 ≤ x ∧ n = 2 * x ^ 2) : oddRedCount (2 * n) ≡ 5 [MOD 8] := by
  obtain ⟨h1, h2, h4⟩ := flags_of_two_mul_sq h
  rw [← ZMod.natCast_eq_natCast_iff, coeff_oddRed_two_mul_zmod_eight]
  simp only [h1, h2, h4, ↓reduceIte]; decide

/-- Modulo-$8$ vanishing of `oddRedCount (2 * n)` off positive squares and doubled positive
squares. -/
theorem oddRedCount_two_mul_mod_eight_of_not {n : ℕ}
    (h1 : ∀ x : ℕ, 1 ≤ x → n ≠ x ^ 2) (h2 : ∀ x : ℕ, 1 ≤ x → n ≠ 2 * x ^ 2) :
    oddRedCount (2 * n) ≡ 0 [MOD 8] := by
  obtain ⟨hf1, hf2, hf4⟩ := flags_of_not_pos h1 h2
  rw [← ZMod.natCast_eq_natCast_iff, coeff_oddRed_two_mul_zmod_eight]
  simp only [hf1, hf2, hf4, ↓reduceIte]; decide

/-- Complete four-case modulo-$8$ characterization of `oddRedCount (2 * n)` for $n \ge 1$. -/
theorem oddRedCount_two_mul_mod_eight {n : ℕ} (hn : 1 ≤ n)
    [Decidable (∃ x : ℕ, Odd x ∧ n = x ^ 2)]
    [Decidable (∃ x : ℕ, Even x ∧ n = x ^ 2)]
    [Decidable (∃ x : ℕ, 1 ≤ x ∧ n = 2 * x ^ 2)] :
    oddRedCount (2 * n) ≡
      if ∃ x : ℕ, Odd x ∧ n = x ^ 2 then 1
      else if ∃ x : ℕ, Even x ∧ n = x ^ 2 then 3
      else if ∃ x : ℕ, 1 ≤ x ∧ n = 2 * x ^ 2 then 5
      else 0 [MOD 8] := by
  split_ifs with h1 h2 h3
  · exact oddRedCount_two_mul_mod_eight_of_odd_sq h1
  · obtain ⟨x, hev, rfl⟩ := h2
    exact oddRedCount_two_mul_mod_eight_of_even_sq
      ⟨x, Nat.one_le_iff_ne_zero.mpr (by rintro rfl; simp at hn), hev, rfl⟩
  · exact oddRedCount_two_mul_mod_eight_of_two_mul_sq h3
  · refine oddRedCount_two_mul_mod_eight_of_not (fun x _ heq ↦ ?_) (fun x hx heq ↦ h3 ⟨x, hx, heq⟩)
    rcases Nat.even_or_odd x with hev | hodd
    · exact h2 ⟨x, hev, heq⟩
    · exact h1 ⟨x, hodd, heq⟩

/-- For `n ≥ 1`, `oddRedCount (2 * n) ≡ 0 [MOD 8]` if and only if `n` is neither a square nor
twice a square. -/
theorem oddRedCount_two_mul_mod_eight_iff_zero {n : ℕ} (hn : 1 ≤ n) :
    oddRedCount (2 * n) ≡ 0 [MOD 8] ↔
      ¬ ((∃ x : ℕ, n = x ^ 2) ∨ (∃ x : ℕ, n = 2 * x ^ 2)) := by
  refine ⟨fun h0 hor ↦ ?_, fun hnot ↦ oddRedCount_two_mul_mod_eight_of_not
    (fun x _ heq ↦ hnot (Or.inl ⟨x, heq⟩)) (fun x _ heq ↦ hnot (Or.inr ⟨x, heq⟩))⟩
  rcases hor with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · have hx : 1 ≤ x := Nat.one_le_iff_ne_zero.mpr (by rintro rfl; simp at hn)
    rcases Nat.even_or_odd x with hev | hodd
    · have h := (oddRedCount_two_mul_mod_eight_of_even_sq ⟨x, hx, hev, rfl⟩).symm.trans h0
      norm_num [Nat.ModEq] at h
    · have h := (oddRedCount_two_mul_mod_eight_of_odd_sq ⟨x, hodd, rfl⟩).symm.trans h0
      norm_num [Nat.ModEq] at h
  · have hx : 1 ≤ x := Nat.one_le_iff_ne_zero.mpr (by rintro rfl; simp at hn)
    have h := (oddRedCount_two_mul_mod_eight_of_two_mul_sq ⟨x, hx, rfl⟩).symm.trans h0
    norm_num [Nat.ModEq] at h

/-- For `i : Fin 2` and `n ≥ 1`, `twoColorParityCount i (2 * n) ≡ 0 [MOD 8]` if and only if `n`
is neither a square nor twice a square. -/
theorem twoColorParityCount_two_mul_mod_eight_iff_zero (i : Fin 2) {n : ℕ} (hn : 1 ≤ n) :
    twoColorParityCount i (2 * n) ≡ 0 [MOD 8] ↔
      ¬ ((∃ x : ℕ, n = x ^ 2) ∨ (∃ x : ℕ, n = 2 * x ^ 2)) := by
  fin_cases i
  · exact evenRedCount_two_mul_mod_eight_iff_zero hn
  · exact oddRedCount_two_mul_mod_eight_iff_zero hn

/-! ### Arithmetic-Progression Characterization and Explicit Congruences Modulo 8 -/

/-- Arithmetic-progression characterization of `evenRedCount` on even arguments modulo $8$. -/
theorem forall_evenRedCount_two_mul_mod_eight_iff {M r : ℕ} (hM : 1 ≤ M) (hr : r < M) :
    (∀ n : ℕ, evenRedCount (2 * (M * n + r)) ≡ 0 [MOD 8]) ↔
      (r : ZMod M) ∉ quadDoubleResidues M :=
  forall_modEq_zero_iff_not_mem_quadDoubleResidues (f := fun n ↦ evenRedCount (2 * n))
    (fun _ hn ↦ evenRedCount_two_mul_mod_eight_iff_zero hn) hM hr

/-- Arithmetic-progression characterization of `oddRedCount` on even arguments modulo $8$. -/
theorem forall_oddRedCount_two_mul_mod_eight_iff {M r : ℕ} (hM : 1 ≤ M) (hr : r < M) :
    (∀ n : ℕ, oddRedCount (2 * (M * n + r)) ≡ 0 [MOD 8]) ↔
      (r : ZMod M) ∉ quadDoubleResidues M :=
  forall_modEq_zero_iff_not_mem_quadDoubleResidues (f := fun n ↦ oddRedCount (2 * n))
    (fun _ hn ↦ oddRedCount_two_mul_mod_eight_iff_zero hn) hM hr

/-- Unified arithmetic-progression characterization of `twoColorParityCount i` on even arguments
modulo $8$. -/
theorem forall_twoColorParityCount_two_mul_mod_eight_iff (i : Fin 2) {M r : ℕ}
    (hM : 1 ≤ M) (hr : r < M) :
    (∀ n : ℕ, twoColorParityCount i (2 * (M * n + r)) ≡ 0 [MOD 8]) ↔
      (r : ZMod M) ∉ quadDoubleResidues M :=
  forall_modEq_zero_iff_not_mem_quadDoubleResidues (f := fun n ↦ twoColorParityCount i (2 * n))
    (fun _ hn ↦ twoColorParityCount_two_mul_mod_eight_iff_zero i hn) hM hr

private lemma mod8_ap (M r : ℕ) (hM : 1 ≤ M) (hr : r < M)
    (h : ∀ x : Fin M, x.1 ^ 2 % M ≠ r % M ∧ (2 * x.1 ^ 2) % M ≠ r % M)
    (i : Fin 2) (n : ℕ) : twoColorParityCount i (2 * M * n + 2 * r) ≡ 0 [MOD 8] := by
  simpa [mul_add, mul_assoc] using
    ((forall_twoColorParityCount_two_mul_mod_eight_iff i hM hr).mpr
      ((not_mem_quadDoubleResidues_iff_forall_fin hM r).mpr h)) n

/-- Explicit modulo-$8$ congruence for `8 * n + 6`. -/
theorem twoColorParityCount_mod_eight_eight (i : Fin 2) (n : ℕ) :
    twoColorParityCount i (8 * n + 6) ≡ 0 [MOD 8] :=
  mod8_ap 4 3 (by decide) (by decide) (by decide) i n

/-- Explicit modulo-$8$ congruence for `12 * n + 10`. -/
theorem twoColorParityCount_mod_eight_twelve (i : Fin 2) (n : ℕ) :
    twoColorParityCount i (12 * n + 10) ≡ 0 [MOD 8] :=
  mod8_ap 6 5 (by decide) (by decide) (by decide) i n

/-- Explicit modulo-$8$ congruences for `14 * n + r`, `r ∈ {6, 10, 12}`. -/
theorem twoColorParityCount_mod_eight_fourteen (i : Fin 2) (n : ℕ) :
    twoColorParityCount i (14 * n + 6) ≡ 0 [MOD 8] ∧
      twoColorParityCount i (14 * n + 10) ≡ 0 [MOD 8] ∧
      twoColorParityCount i (14 * n + 12) ≡ 0 [MOD 8] :=
  ⟨mod8_ap 7 3 (by decide) (by decide) (by decide) i n,
   mod8_ap 7 5 (by decide) (by decide) (by decide) i n,
   mod8_ap 7 6 (by decide) (by decide) (by decide) i n⟩

/-- Explicit modulo-$8$ congruences for `16 * n + r`, `r ∈ {6, 10, 12, 14}`. -/
theorem twoColorParityCount_mod_eight_sixteen (i : Fin 2) (n : ℕ) :
    twoColorParityCount i (16 * n + 6) ≡ 0 [MOD 8] ∧
      twoColorParityCount i (16 * n + 10) ≡ 0 [MOD 8] ∧
      twoColorParityCount i (16 * n + 12) ≡ 0 [MOD 8] ∧
      twoColorParityCount i (16 * n + 14) ≡ 0 [MOD 8] :=
  ⟨mod8_ap 8 3 (by decide) (by decide) (by decide) i n,
   mod8_ap 8 5 (by decide) (by decide) (by decide) i n,
   mod8_ap 8 6 (by decide) (by decide) (by decide) i n,
   mod8_ap 8 7 (by decide) (by decide) (by decide) i n⟩

/-- Explicit modulo-$8$ congruences for `18 * n + r`, `r ∈ {6, 12}`. -/
theorem twoColorParityCount_mod_eight_eighteen (i : Fin 2) (n : ℕ) :
    twoColorParityCount i (18 * n + 6) ≡ 0 [MOD 8] ∧
      twoColorParityCount i (18 * n + 12) ≡ 0 [MOD 8] :=
  ⟨mod8_ap 9 3 (by decide) (by decide) (by decide) i n,
   mod8_ap 9 6 (by decide) (by decide) (by decide) i n⟩

/-- Explicit modulo-$8$ congruences for `20 * n + r`, `r ∈ {6, 14}`. -/
theorem twoColorParityCount_mod_eight_twenty (i : Fin 2) (n : ℕ) :
    twoColorParityCount i (20 * n + 6) ≡ 0 [MOD 8] ∧
      twoColorParityCount i (20 * n + 14) ≡ 0 [MOD 8] :=
  ⟨mod8_ap 10 3 (by decide) (by decide) (by decide) i n,
   mod8_ap 10 7 (by decide) (by decide) (by decide) i n⟩

/-- Explicit modulo-$8$ congruences for `24 * n + r`, `r ∈ {6, 10, 14, 20, 22}`. -/
theorem twoColorParityCount_mod_eight_twentyfour (i : Fin 2) (n : ℕ) :
    twoColorParityCount i (24 * n + 6) ≡ 0 [MOD 8] ∧
      twoColorParityCount i (24 * n + 10) ≡ 0 [MOD 8] ∧
      twoColorParityCount i (24 * n + 14) ≡ 0 [MOD 8] ∧
      twoColorParityCount i (24 * n + 20) ≡ 0 [MOD 8] ∧
      twoColorParityCount i (24 * n + 22) ≡ 0 [MOD 8] :=
  ⟨mod8_ap 12 3 (by decide) (by decide) (by decide) i n,
   mod8_ap 12 5 (by decide) (by decide) (by decide) i n,
   mod8_ap 12 7 (by decide) (by decide) (by decide) i n,
   mod8_ap 12 10 (by decide) (by decide) (by decide) i n,
   mod8_ap 12 11 (by decide) (by decide) (by decide) i n⟩

/-- Explicit modulo-$8$ congruences for `28 * n + r`, `r ∈ {6, 10, 12, 20, 24, 26}`. -/
theorem twoColorParityCount_mod_eight_twentyeight (i : Fin 2) (n : ℕ) :
    twoColorParityCount i (28 * n + 6) ≡ 0 [MOD 8] ∧
      twoColorParityCount i (28 * n + 10) ≡ 0 [MOD 8] ∧
      twoColorParityCount i (28 * n + 12) ≡ 0 [MOD 8] ∧
      twoColorParityCount i (28 * n + 20) ≡ 0 [MOD 8] ∧
      twoColorParityCount i (28 * n + 24) ≡ 0 [MOD 8] ∧
      twoColorParityCount i (28 * n + 26) ≡ 0 [MOD 8] :=
  ⟨mod8_ap 14 3 (by decide) (by decide) (by decide) i n,
   mod8_ap 14 5 (by decide) (by decide) (by decide) i n,
   mod8_ap 14 6 (by decide) (by decide) (by decide) i n,
   mod8_ap 14 10 (by decide) (by decide) (by decide) i n,
   mod8_ap 14 12 (by decide) (by decide) (by decide) i n,
   mod8_ap 14 13 (by decide) (by decide) (by decide) i n⟩

/-- Explicit modulo-$8$ congruences for `30 * n + r`, `r ∈ {14, 22, 26, 28}`. -/
theorem twoColorParityCount_mod_eight_thirty (i : Fin 2) (n : ℕ) :
    twoColorParityCount i (30 * n + 14) ≡ 0 [MOD 8] ∧
      twoColorParityCount i (30 * n + 22) ≡ 0 [MOD 8] ∧
      twoColorParityCount i (30 * n + 26) ≡ 0 [MOD 8] ∧
      twoColorParityCount i (30 * n + 28) ≡ 0 [MOD 8] :=
  ⟨mod8_ap 15 7 (by decide) (by decide) (by decide) i n,
   mod8_ap 15 11 (by decide) (by decide) (by decide) i n,
   mod8_ap 15 13 (by decide) (by decide) (by decide) i n,
   mod8_ap 15 14 (by decide) (by decide) (by decide) i n⟩

/-! ### Concrete Four-Case Witnesses at `n = 1, 2, 3, 4` -/

private lemma overpartitionCount_le_eight :
    Nat.Partition.overpartitionCount 1 = 2 ∧ Nat.Partition.overpartitionCount 2 = 4 ∧
      Nat.Partition.overpartitionCount 3 = 8 ∧ Nat.Partition.overpartitionCount 4 = 14 ∧
      Nat.Partition.overpartitionCount 6 = 40 ∧ Nat.Partition.overpartitionCount 8 = 100 := by
  let g : ℕ → ℤ
    | 0 | 5 | 7 => 1 | 1 | 2 => -1 | _ => 0
  let g2 : ℕ → ℤ
    | 0 | 4 => 1 | 1 | 6 | 8 => -2 | 2 => -1 | 3 | 5 => 2 | _ => 0
  have hp : ∀ (m : ℤ) (n : ℕ), m * (3 * m - 1) = 2 * (n : ℤ) → pentagonal m = n :=
    fun m n h ↦ by have := two_mul_natCast_pentagonal m; omega
  have hnot : ∀ n < 9, n ∉ ({0, 1, 2, 5, 7} : Finset ℕ) → n ∉ Set.range pentagonal :=
    fun n hk hmem ⟨m, hm⟩ ↦ by
      have := two_mul_natCast_pentagonal m
      have : -3 < m := by by_contra! h; nlinarith
      have : m < 3 := by by_contra! h; nlinarith
      rcases (by omega : m = -2 ∨ m = -1 ∨ m = 0 ∨ m = 1 ∨ m = 2) with
          rfl | rfl | rfl | rfl | rfl <;>
        simp_all [hp (-2) 7 (by decide), hp (-1) 2 (by decide), hp 0 0 (by decide),
          hp 1 1 (by decide), hp 2 5 (by decide)]
  have cE : ∀ k < 9, coeff k (pentagonalSeries ℤ) = g k := fun k hk ↦ by
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | k
    · rw [← hp 0 0 (by decide), coeff_pentagonalSeries_pentagonal, hp 0 0 (by decide)]; rfl
    · rw [show (0 : ℕ) + 1 = 1 from rfl, ← hp 1 1 (by decide),
        coeff_pentagonalSeries_pentagonal, hp 1 1 (by decide)]; rfl
    · rw [show (0 : ℕ) + 1 + 1 = 2 from rfl, ← hp (-1) 2 (by decide),
        coeff_pentagonalSeries_pentagonal, hp (-1) 2 (by decide)]; rfl
    · exact (coeff_pentagonalSeries_eq_zero ℤ (hnot 3 hk (by decide))).trans rfl
    · exact (coeff_pentagonalSeries_eq_zero ℤ (hnot 4 hk (by decide))).trans rfl
    · rw [show (0 : ℕ) + 1 + 1 + 1 + 1 + 1 = 5 from rfl, ← hp 2 5 (by decide),
        coeff_pentagonalSeries_pentagonal, hp 2 5 (by decide)]; rfl
    · exact (coeff_pentagonalSeries_eq_zero ℤ (hnot 6 hk (by decide))).trans rfl
    · rw [show (0 : ℕ) + 1 + 1 + 1 + 1 + 1 + 1 + 1 = 7 from rfl, ← hp (-2) 7 (by decide),
        coeff_pentagonalSeries_pentagonal, hp (-2) 7 (by decide)]; rfl
    · exact (coeff_pentagonalSeries_eq_zero ℤ (hnot 8 hk (by decide))).trans rfl
    · omega
  have cE2 : ∀ k < 9, coeff k (pentagonalSeries ℤ ^ 2) = g2 k := fun k hk ↦ by
    rw [sq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ coeff i (pentagonalSeries ℤ) * coeff j (pentagonalSeries ℤ))]
    simp_rw [Nat.succ_eq_add_one]
    have h1 : (∑ i ∈ Finset.range (k + 1),
        coeff i (pentagonalSeries ℤ) * coeff (k - i) (pentagonalSeries ℤ)) =
        ∑ i ∈ Finset.range (k + 1), g i * g (k - i) :=
      Finset.sum_congr rfl fun i hi ↦ by
        rw [Finset.mem_range] at hi; rw [cE i (by omega), cE (k - i) (by omega)]
    have h2 : (∑ i ∈ Finset.range (k + 1), g i * g (k - i)) = g2 k := by
      rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;> first | omega | decide
    exact h1.trans h2
  have hrec : ∀ k < 9, ∑ a ∈ Finset.range (k + 1),
      (Nat.Partition.overpartitionCount a : ℤ) * g2 (k - a) =
        if k % 2 = 0 then g (k / 2) else 0 := by
    intro k hk
    have hm := congrArg (coeff k) (Nat.Partition.overpartitionSeries_mul_pentagonalSeries_sq ℤ)
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ coeff i (Nat.Partition.overpartitionSeries ℤ) *
        coeff j (pentagonalSeries ℤ ^ 2))] at hm
    simp_rw [Nat.succ_eq_add_one] at hm
    have h1 : (∑ a ∈ Finset.range (k + 1),
        coeff a (Nat.Partition.overpartitionSeries ℤ) * coeff (k - a) (pentagonalSeries ℤ ^ 2)) =
        ∑ a ∈ Finset.range (k + 1), (Nat.Partition.overpartitionCount a : ℤ) * g2 (k - a) :=
      Finset.sum_congr rfl fun a ha ↦ by
        rw [Finset.mem_range] at ha
        rw [Nat.Partition.coeff_overpartitionSeries, cE2 (k - a) (by omega)]
    rw [h1] at hm; rw [hm]
    by_cases hev : k % 2 = 0
    · obtain ⟨m, rfl⟩ := Nat.dvd_of_mod_eq_zero hev
      simp only [hev, ↓reduceIte, coeff_expand_mul, show 2 * m / 2 = m by omega]
      exact cE m (by omega)
    · simp [hev, coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ (show ¬ 2 ∣ k by omega)]
  have h0 := hrec 0 (by decide); have h1 := hrec 1 (by decide); have h2 := hrec 2 (by decide)
  have h3 := hrec 3 (by decide); have h4 := hrec 4 (by decide); have h5 := hrec 5 (by decide)
  have h6 := hrec 6 (by decide); have h7 := hrec 7 (by decide); have h8 := hrec 8 (by decide)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h0 h1 h2 h3 h4 h5 h6 h7 h8
  simp only [Nat.reduceSub, Nat.reduceDiv, Nat.reduceMod, Nat.one_ne_zero, ↓reduceIte,
    g, g2] at h0 h1 h2 h3 h4 h5 h6 h7 h8
  have c0 : Nat.Partition.overpartitionCount 0 = 1 := by omega
  have c1 : Nat.Partition.overpartitionCount 1 = 2 := by rw [c0] at h1; omega
  have c2 : Nat.Partition.overpartitionCount 2 = 4 := by rw [c0, c1] at h2; omega
  have c3 : Nat.Partition.overpartitionCount 3 = 8 := by rw [c0, c1, c2] at h3; omega
  have c4 : Nat.Partition.overpartitionCount 4 = 14 := by rw [c0, c1, c2, c3] at h4; omega
  have c5 : Nat.Partition.overpartitionCount 5 = 24 := by rw [c0, c1, c2, c3, c4] at h5; omega
  have c6 : Nat.Partition.overpartitionCount 6 = 40 := by rw [c0, c1, c2, c3, c4, c5] at h6; omega
  have c7 : Nat.Partition.overpartitionCount 7 = 64 := by
    rw [c0, c1, c2, c3, c4, c5, c6] at h7; omega
  rw [c0, c1, c2, c3, c4, c5, c6, c7] at h8
  exact ⟨c1, c2, c3, c4, c6, by omega⟩

/-- Concrete values of `evenRedCount (2 * n)` and `oddRedCount (2 * n)` at `n = 1, 2, 3, 4`:
`F_0(2) = 3`, `F_1(2) = 1`, `F_0(4) = 9`, `F_1(4) = 5`, `F_0(6) = 24`, `F_1(6) = 16`,
`F_0(8) = 57`, `F_1(8) = 43`. -/
theorem even_twoColorParityCount_witnesses :
    (evenRedCount 2 = 3 ∧ oddRedCount 2 = 1) ∧
      (evenRedCount 4 = 9 ∧ oddRedCount 4 = 5) ∧
      (evenRedCount 6 = 24 ∧ oddRedCount 6 = 16) ∧
      (evenRedCount 8 = 57 ∧ oddRedCount 8 = 43) := by
  obtain ⟨c1, c2, c3, c4, c6, c8⟩ := overpartitionCount_le_eight
  have hpair : ∀ n a b, Nat.Partition.overpartitionCount (2 * n) = a →
      Nat.Partition.overpartitionCount n = b →
      2 * evenRedCount (2 * n) = a + b ∧ 2 * oddRedCount (2 * n) = a - b := fun n a b ha hb ↦ by
    have he := two_mul_evenRedCount_eq (2 * n); have ho := two_mul_oddRedCount_eq (2 * n)
    simp only [even_two_mul, ↓reduceIte, Nat.mul_div_cancel_left n two_pos, ha, hb] at he ho
    exact ⟨he, ho⟩
  have h1 := hpair 1 4 2 c2 c1; have h2 := hpair 2 14 4 c4 c2
  have h3 := hpair 3 40 8 c6 c3; have h4 := hpair 4 100 14 c8 c4
  simp only [Nat.reduceMul] at h1 h2 h3 h4
  exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

/-- Non-vacuity witness demonstrating all four residue cases modulo $8$ of `evenRedCount (2 * n)`
and `oddRedCount (2 * n)` at `n = 1` (odd square), `n = 4` (even square), `n = 2` (twice a
square), and `n = 3` (neither). -/
theorem mod_eight_four_cases_witness :
    (evenRedCount (2 * 1) ≡ 3 [MOD 8] ∧ oddRedCount (2 * 1) ≡ 1 [MOD 8]) ∧
      (evenRedCount (2 * 4) ≡ 1 [MOD 8] ∧ oddRedCount (2 * 4) ≡ 3 [MOD 8]) ∧
      (evenRedCount (2 * 2) ≡ 1 [MOD 8] ∧ oddRedCount (2 * 2) ≡ 5 [MOD 8]) ∧
      (evenRedCount (2 * 3) ≡ 0 [MOD 8] ∧ oddRedCount (2 * 3) ≡ 0 [MOD 8]) := by
  obtain ⟨⟨e2, o2⟩, ⟨e4, o4⟩, ⟨e6, o6⟩, ⟨e8, o8⟩⟩ := even_twoColorParityCount_witnesses
  exact ⟨⟨by simpa [e2] using (by decide : 3 ≡ 3 [MOD 8]),
      by simpa [o2] using (by decide : 1 ≡ 1 [MOD 8])⟩,
    ⟨by simpa [e8] using (by decide : 57 ≡ 1 [MOD 8]),
      by simpa [o8] using (by decide : 43 ≡ 3 [MOD 8])⟩,
    ⟨by simpa [e4] using (by decide : 9 ≡ 1 [MOD 8]),
      by simpa [o4] using (by decide : 5 ≡ 5 [MOD 8])⟩,
    ⟨by simpa [e6] using (by decide : 24 ≡ 0 [MOD 8]),
      by simpa [o6] using (by decide : 16 ≡ 0 [MOD 8])⟩⟩

end Papers.arxiv_2607_07079
