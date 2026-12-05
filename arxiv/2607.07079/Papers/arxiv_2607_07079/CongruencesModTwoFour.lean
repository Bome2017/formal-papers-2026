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

public import Papers.arxiv_2607_07079.Partitions
public import Papers.arxiv_2607_07079.Preliminaries

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# Congruences Modulo 2 and 4 for Two-Color Partitions

Formalization of the modulo-$2$ and modulo-$4$ congruences and divisor-sum recurrences in
Section 4 of Gaurab Bardhan and Nipen Saikia, *"Analytic proofs of Andrews-Bachraoui identities
related to two-color partitions with evens in one color"* (`arXiv:2607.07079`), for the two-color
partition functions $F_0(n)$ (`evenRedCount`) and $F_1(n)$ (`oddRedCount`).

## Main declarations

* Unified parity count: `twoColorParityCount` (with `twoColorParityCount_zero`,
  `twoColorParityCount_one`).
* Modulo-$2$ characterizations: `overpartitionSeries_zmod_four`, `evenRedSeries_zmod_two`,
  `oddRedSeries_zmod_two`, `evenRedCount_mod_two`, `oddRedCount_mod_two`,
  `twoColorParityCount_mod_two`, `evenRedCount_mod_two_iff_zero`, `oddRedCount_mod_two_iff_zero`,
  `twoColorParityCount_mod_two_iff_zero`.
* Quadratic and doubled-quadratic residues: `quadDoubleResidues`,
  `mem_quadDoubleResidues_iff`, `zero_mem_quadDoubleResidues`,
  `not_mem_quadDoubleResidues_iff_forall_fin`, `forall_modEq_zero_iff_not_mem_quadDoubleResidues`,
  `forall_evenRedCount_mod_two_iff`, `forall_oddRedCount_mod_two_iff`,
  `forall_twoColorParityCount_mod_two_iff`, `evenRedCount_odd_prime_pow_mod_two`,
  `oddRedCount_odd_prime_pow_mod_two`, `twoColorParityCount_odd_prime_pow_mod_two`.
* Modulo-$2$ divisor-sum recurrences: `mul_evenRedCount_modEq_sum_sigma`,
  `mul_oddRedCount_modEq_sum_sigma`.
* Modulo-$4$ characterizations and infinite families: `overpartitionSeries_zmod_eight`,
  `coeff_overpartitionSeries_zmod_eight`, `evenRedSeries_zmod_four`, `oddRedSeries_zmod_four`,
  `evenRedCount_mod_four`, `oddRedCount_mod_four`, `evenRedCount_mod_four_iff_zero`,
  `oddRedCount_mod_four_iff_zero`, `twoColorParityCount_mod_four_iff_zero`,
  `forall_evenRedCount_mod_four_iff`, `forall_oddRedCount_mod_four_iff`,
  `forall_twoColorParityCount_mod_four_iff`, `twoColorParityCount_mod_four_four` through
  `twoColorParityCount_mod_four_fifteen`, `evenRedCount_odd_prime_pow_mod_four`,
  `oddRedCount_odd_prime_pow_mod_four`, `twoColorParityCount_odd_prime_pow_mod_four`.

## Source correspondence

`2-color-ident.tex` (`arXiv:2607.07079`), Section 4:
* Theorem  /  (with intermediate , ,
  ): `overpartitionSeries_zmod_four`, `evenRedSeries_zmod_two`,
  `oddRedSeries_zmod_two`, `evenRedCount_mod_two*`, `oddRedCount_mod_two*`,
  `twoColorParityCount_mod_two*`.
* Corollary : `quadDoubleResidues`, `forall_modEq_zero_iff_not_mem_quadDoubleResidues`,
  `forall_evenRedCount_mod_two_iff`, `forall_oddRedCount_mod_two_iff`,
  `forall_twoColorParityCount_mod_two_iff`.
* Corollary following  (odd prime powers mod $2$):
  `evenRedCount_odd_prime_pow_mod_two`, `oddRedCount_odd_prime_pow_mod_two`,
  `twoColorParityCount_odd_prime_pow_mod_two`.
* Theorem , : `mul_evenRedCount_modEq_sum_sigma`,
  `mul_oddRedCount_modEq_sum_sigma`.
* Theorem ,  (with intermediate , ):
  `overpartitionSeries_zmod_eight`, `coeff_overpartitionSeries_zmod_eight`,
  `evenRedSeries_zmod_four`, `oddRedSeries_zmod_four`, `evenRedCount_mod_four*`,
  `oddRedCount_mod_four*`, `twoColorParityCount_mod_four_iff_zero`.
* Corollary : `forall_evenRedCount_mod_four_iff`,
  `forall_oddRedCount_mod_four_iff`, `forall_twoColorParityCount_mod_four_iff`.
* Remark  (all 28 explicit mod-$4$ congruences):
  `twoColorParityCount_mod_four_four` through `twoColorParityCount_mod_four_fifteen`.
* Corollary following  (odd prime powers mod $4$):
  `evenRedCount_odd_prime_pow_mod_four`, `oddRedCount_odd_prime_pow_mod_four`,
  `twoColorParityCount_odd_prime_pow_mod_four`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_07079

open PowerSeries PaperLib.PowerSeries
open scoped PowerSeries PowerSeries.WithPiTopology

/-! ### Parity-Indexed Count and Arithmetic Helpers -/

/-- Parity-indexed two-color partition count: `twoColorParityCount 0 n = evenRedCount n` ($F_0(n)$)
and `twoColorParityCount 1 n = oddRedCount n` ($F_1(n)$). -/
@[expose] noncomputable def twoColorParityCount (i : Fin 2) (n : ℕ) : ℕ :=
  if i = 0 then evenRedCount n else oddRedCount n

theorem twoColorParityCount_def (i : Fin 2) (n : ℕ) :
    twoColorParityCount i n = if i = 0 then evenRedCount n else oddRedCount n := rfl

@[simp, grind =] theorem twoColorParityCount_zero (n : ℕ) :
    twoColorParityCount 0 n = evenRedCount n := rfl

@[simp, grind =] theorem twoColorParityCount_one (n : ℕ) :
    twoColorParityCount 1 n = oddRedCount n := by
  simp [twoColorParityCount_def]

private lemma zmod_eq_of_two_mul_eq {m : ℕ} {a b : ℤ}
    (h : (2 * a : ZMod (2 * m)) = (2 * b : ZMod (2 * m))) :
    (a : ZMod m) = (b : ZMod m) := by
  have hsub : ((2 * a - 2 * b : ℤ) : ZMod (2 * m)) = 0 := by push_cast; exact sub_eq_zero.mpr h
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hsub
  have hdvd : (m : ℤ) ∣ a - b := Int.dvd_of_mul_dvd_mul_left (by decide : (2 : ℤ) ≠ 0)
    (by simpa [Nat.cast_mul, mul_sub] using hsub)
  have hzero : ((a - b : ℤ) : ZMod m) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
  push_cast at hzero
  exact sub_eq_zero.mp hzero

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
  have hcast : (2 * (c n : ℤ) : ZMod (2 * m)) = (2 * coeff n T : ZMod (2 * m)) := by
    push_cast; exact hn
  have hm := zmod_eq_of_two_mul_eq hcast
  rw [Int.cast_natCast] at hm
  rw [hS', hm, coeff_map]; rfl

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

private lemma map_posSqSeries_eq {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) :
    PowerSeries.map φ (posSqSeries R) = posSqSeries S := by
  ext n; simp

private lemma map_rescale_posSqSeries_eq {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (rescale (-1) (posSqSeries R)) = rescale (-1) (posSqSeries S) := by
  ext n; rw [coeff_map, coeff_rescale, coeff_rescale, coeff_posSqSeries, coeff_posSqSeries]
  split_ifs <;> simp

private lemma ramanujanPhi_eq_one_add_two_mul_posSqSeries (R : Type*) [Semiring R] :
    ramanujanPhi R = 1 + 2 * posSqSeries R := by
  ext n
  rw [coeff_ramanujanPhi, map_add, coeff_one,
    show (2 : R⟦X⟧) = C (2 : R) from (map_ofNat C 2).symm, coeff_C_mul, coeff_posSqSeries]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp [hn, Nat.one_le_iff_ne_zero.mpr hn]

private lemma coeff_expand_posSq {R : Type*} [CommRing R] {m : ℕ} (hm : m ≠ 0) (n : ℕ) :
    coeff n (expand m hm (posSqSeries R)) =
      if m ∣ n ∧ 1 ≤ n / m ∧ Nat.sqrt (n / m) ^ 2 = n / m then 1 else 0 := by
  rw [coeff_expand, coeff_posSqSeries]
  by_cases h1 : m ∣ n <;> by_cases h2 : 1 ≤ n / m ∧ Nat.sqrt (n / m) ^ 2 = n / m <;> simp [h1, h2]

private lemma coeff_expand_rescale_posSq {R : Type*} [CommRing R] {m : ℕ} (hm : m ≠ 0) (n : ℕ) :
    coeff n (expand m hm (rescale (-1) (posSqSeries R))) =
      if m ∣ n ∧ 1 ≤ n / m ∧ Nat.sqrt (n / m) ^ 2 = n / m then (-1 : R) ^ (n / m) else 0 := by
  rw [coeff_expand, coeff_rescale, coeff_posSqSeries]
  by_cases h1 : m ∣ n <;> by_cases h2 : 1 ≤ n / m ∧ Nat.sqrt (n / m) ^ 2 = n / m <;> simp [h1, h2]

private lemma sq_ne_two_mul_sq {x y : ℕ} (hy : y ≠ 0) : x ^ 2 ≠ 2 * y ^ 2 := by
  intro h
  have hx : x ≠ 0 := by rintro rfl; simp [hy] at h
  have h2 := congrArg (fun k ↦ k.factorization 2) h
  simp only [Nat.factorization_mul two_ne_zero (pow_ne_zero 2 hy), Nat.factorization_pow,
    Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Nat.Prime.factorization_self Nat.prime_two] at h2
  omega

private lemma sqrt_sq_eq_iff {n : ℕ} : Nat.sqrt n ^ 2 = n ↔ ∃ x : ℕ, n = x ^ 2 :=
  ⟨fun h ↦ ⟨Nat.sqrt n, h.symm⟩, fun ⟨x, hx⟩ ↦ by rw [hx, Nat.sqrt_eq']⟩

private lemma pos_and_sqrt_sq_iff {n : ℕ} :
    (1 ≤ n ∧ Nat.sqrt n ^ 2 = n) ↔ ∃ x : ℕ, 1 ≤ x ∧ n = x ^ 2 := by
  rw [sqrt_sq_eq_iff]
  exact ⟨fun ⟨hn, x, hx⟩ ↦ ⟨x, Nat.one_le_iff_ne_zero.mpr (by rintro rfl; simp_all), hx⟩,
    fun ⟨x, hx, hx'⟩ ↦ ⟨by rw [hx']; nlinarith, x, hx'⟩⟩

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

private lemma not_sq_or_two_mul_sq_of_odd_prime_pow {p α s B : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hB : 1 ≤ B) (hdvd : ¬ p ∣ B) :
    1 ≤ 2 ^ α * p ^ (2 * s + 1) * B ∧
      ¬ ((∃ x : ℕ, 2 ^ α * p ^ (2 * s + 1) * B = x ^ 2) ∨
        (∃ x : ℕ, 2 ^ α * p ^ (2 * s + 1) * B = 2 * x ^ 2)) := by
  have h2α : 2 ^ α ≠ 0 := pow_ne_zero α two_ne_zero
  have hp_pow : p ^ (2 * s + 1) ≠ 0 := pow_ne_zero _ hp.ne_zero
  have hB0 : B ≠ 0 := by omega
  have hN0 : 2 ^ α * p ^ (2 * s + 1) * B ≠ 0 := mul_ne_zero (mul_ne_zero h2α hp_pow) hB0
  have hfac2 : (2 : ℕ).factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd
    fun h ↦ hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  have hfacN : (2 ^ α * p ^ (2 * s + 1) * B).factorization p = 2 * s + 1 := by
    rw [Nat.factorization_mul (mul_ne_zero h2α hp_pow) hB0, Nat.factorization_mul h2α hp_pow,
      Nat.factorization_pow, Nat.factorization_pow]
    simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      hfac2, hp.factorization_self, Nat.factorization_eq_zero_of_not_dvd hdvd]
    ring
  refine ⟨Nat.one_le_iff_ne_zero.mpr hN0, ?_⟩
  rintro (⟨x, hx⟩ | ⟨x, hx⟩)
  · have hx0 : x ≠ 0 := by rintro rfl; exact hN0 (by simpa using hx)
    have hfac := congrArg (fun k ↦ k.factorization p) hx
    rw [hfacN, Nat.factorization_pow] at hfac
    simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hfac; omega
  · have hx0 : x ≠ 0 := by rintro rfl; exact hN0 (by simpa using hx)
    have hfac := congrArg (fun k ↦ k.factorization p) hx
    rw [hfacN, Nat.factorization_mul two_ne_zero (pow_ne_zero 2 hx0), Nat.factorization_pow] at hfac
    simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      hfac2, zero_add] at hfac; omega

private lemma add_self_zmod_two (f : (ZMod 2)⟦X⟧) : f + f = 0 := by
  ext n; rw [map_add, map_zero]; generalize coeff n f = c; fin_cases c <;> decide

private lemma neg_eq_self_zmod_two (f : (ZMod 2)⟦X⟧) : -f = f :=
  (eq_neg_of_add_eq_zero_left (add_self_zmod_two f)).symm

/-! ### Congruences Modulo 2 -/

/-- The overpartition generating series agrees with Ramanujan's theta function $\varphi(X)$
modulo $4$ in `(ZMod 4)⟦X⟧`. -/
theorem overpartitionSeries_zmod_four :
    Nat.Partition.overpartitionSeries (ZMod 4) = ramanujanPhi (ZMod 4) := by
  set f1 := pentagonalSeries (ZMod 4)
  set f2 := expand 2 (NeZero.ne 2) f1
  set f4 := expand 4 (NeZero.ne 4) f1
  have hf14 : f1 ^ 4 = f2 ^ 2 := by
    simpa [f1, f2] using pentagonalSeries_pow_two_pow_zmod (t := 2) (by decide)
  have hf24 : f2 ^ 4 = f4 ^ 2 := by
    simpa only [map_pow, f2, f4, expand_expand_eq (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) rfl]
      using congrArg (expand 2 (NeZero.ne 2)) hf14
  have hu : IsUnit (f1 ^ 2 * f4 ^ 2) :=
    ((isUnit_pentagonalSeries (ZMod 4)).pow 2).mul
      ((isUnit_expand_pentagonalSeries (ZMod 4) (NeZero.ne 4)).pow 2)
  refine hu.mul_right_cancel ?_
  calc Nat.Partition.overpartitionSeries (ZMod 4) * (f1 ^ 2 * f4 ^ 2)
      = (Nat.Partition.overpartitionSeries (ZMod 4) * f1 ^ 2) * f4 ^ 2 := by ring
    _ = f2 * f4 ^ 2 := by rw [Nat.Partition.overpartitionSeries_mul_pentagonalSeries_sq (ZMod 4)]
    _ = f2 ^ 5 := by rw [← hf24]; ring
    _ = ramanujanPhi (ZMod 4) * (f1 ^ 2 * f4 ^ 2) := by
        rw [← ramanujanPhi_mul_pentagonalSeries_sq_mul_expand_four_sq (R := ZMod 4)]; ring

/-- Modulo $2$, the generating series of `evenRedCount` ($F_0$) equals
$1 + \sum_{r \ge 1} X^{r^2} + \sum_{r \ge 1} X^{2 r^2}$ in `(ZMod 2)⟦X⟧`. -/
theorem evenRedSeries_zmod_two :
    evenRedSeries (ZMod 2) =
      1 + posSqSeries (ZMod 2) + expand 2 (NeZero.ne 2) (posSqSeries (ZMod 2)) := by
  have h4 := two_smul_evenRedSeries_eq_overpartitionSeries (ZMod 4)
  rw [overpartitionSeries_zmod_four, ramanujanPhi_eq_one_add_two_mul_posSqSeries, map_add, map_one,
    map_mul, map_ofNat] at h4
  have h2 := series_eq_zmod_of_two_smul (m := 2) (evenRedSeries (ZMod 4)) (evenRedSeries (ZMod 2))
    evenRedCount (coeff_evenRedSeries (ZMod 4)) (coeff_evenRedSeries (ZMod 2))
    (1 + posSqSeries ℤ + expand 2 (NeZero.ne 2) (posSqSeries ℤ)) <| by
      rw [h4, map_add, map_add, map_one, map_expand_eq, map_posSqSeries_eq]; ring
  simpa only [map_add, map_one, map_expand_eq, map_posSqSeries_eq] using h2

/-- Modulo $2$, the generating series of `oddRedCount` ($F_1$) equals
$\sum_{r \ge 1} X^{r^2} + \sum_{r \ge 1} X^{2 r^2}$ in `(ZMod 2)⟦X⟧`. -/
theorem oddRedSeries_zmod_two :
    oddRedSeries (ZMod 2) =
      posSqSeries (ZMod 2) + expand 2 (NeZero.ne 2) (posSqSeries (ZMod 2)) := by
  have h4 := two_smul_oddRedSeries_eq_overpartitionSeries (ZMod 4)
  rw [overpartitionSeries_zmod_four, ramanujanPhi_eq_one_add_two_mul_posSqSeries, map_add, map_one,
    map_mul, map_ofNat] at h4
  have h2 := series_eq_zmod_of_two_smul (m := 2) (oddRedSeries (ZMod 4)) (oddRedSeries (ZMod 2))
    oddRedCount (coeff_oddRedSeries (ZMod 4)) (coeff_oddRedSeries (ZMod 2))
    (posSqSeries ℤ - expand 2 (NeZero.ne 2) (posSqSeries ℤ)) <| by
      rw [h4, map_sub, map_expand_eq, map_posSqSeries_eq]; ring
  rw [map_sub, map_expand_eq, map_posSqSeries_eq, sub_eq_add_neg, neg_eq_self_zmod_two] at h2
  exact h2

private lemma coeff_posSq_add_expand_two_zmod_two {n : ℕ} (hn : 1 ≤ n)
    [Decidable ((∃ x : ℕ, n = x ^ 2) ∨ (∃ x : ℕ, n = 2 * x ^ 2))] :
    coeff n (posSqSeries (ZMod 2) + expand 2 (NeZero.ne 2) (posSqSeries (ZMod 2))) =
      if (∃ x : ℕ, n = x ^ 2) ∨ (∃ x : ℕ, n = 2 * x ^ 2) then 1 else 0 := by
  rw [map_add, coeff_posSqSeries, coeff_expand_posSq]
  by_cases hsq : ∃ x : ℕ, n = x ^ 2
  · obtain ⟨x, rfl⟩ := hsq
    have hx : 1 ≤ x := Nat.one_le_iff_ne_zero.mpr (by rintro rfl; simp at hn)
    have h1 : 1 ≤ x ^ 2 ∧ Nat.sqrt (x ^ 2) ^ 2 = x ^ 2 := pos_and_sqrt_sq_iff.mpr ⟨x, hx, rfl⟩
    have h2 : ¬ (2 ∣ x ^ 2 ∧ 1 ≤ x ^ 2 / 2 ∧ Nat.sqrt (x ^ 2 / 2) ^ 2 = x ^ 2 / 2) := by
      rw [two_dvd_and_pos_sq_iff]; rintro ⟨y, hy, heq⟩; exact sq_ne_two_mul_sq (by omega) heq
    have hor : (∃ z : ℕ, x ^ 2 = z ^ 2) ∨ (∃ z : ℕ, x ^ 2 = 2 * z ^ 2) := Or.inl ⟨x, rfl⟩
    simp only [h1, h2, hor, and_self, ↓reduceIte, add_zero]
  · have h1 : ¬ (1 ≤ n ∧ Nat.sqrt n ^ 2 = n) := fun h ↦ hsq (sqrt_sq_eq_iff.mp h.2)
    by_cases h2sq : ∃ x : ℕ, n = 2 * x ^ 2
    · obtain ⟨x, rfl⟩ := h2sq
      have hx : 1 ≤ x := Nat.one_le_iff_ne_zero.mpr (by rintro rfl; simp at hn)
      have h2 := two_dvd_and_pos_sq_iff.mpr ⟨x, hx, rfl⟩
      have hor : (∃ z : ℕ, 2 * x ^ 2 = z ^ 2) ∨ (∃ z : ℕ, 2 * x ^ 2 = 2 * z ^ 2) :=
        Or.inr ⟨x, rfl⟩
      simp only [h1, h2, hor, and_self, ↓reduceIte, zero_add]
    · have h2 : ¬ (2 ∣ n ∧ 1 ≤ n / 2 ∧ Nat.sqrt (n / 2) ^ 2 = n / 2) := by
        rw [two_dvd_and_pos_sq_iff]; rintro ⟨x, _, rfl⟩; exact h2sq ⟨x, rfl⟩
      have hnor : ¬ ((∃ x : ℕ, n = x ^ 2) ∨ (∃ x : ℕ, n = 2 * x ^ 2)) := not_or.mpr ⟨hsq, h2sq⟩
      simp only [h1, h2, hnor, ↓reduceIte, add_zero]

/-- For every `n ≥ 1`, `evenRedCount n ≡ 1 [MOD 2]` if `n` is a square or twice a square, and
`evenRedCount n ≡ 0 [MOD 2]` otherwise. -/
theorem evenRedCount_mod_two {n : ℕ} (hn : 1 ≤ n)
    [Decidable ((∃ x : ℕ, n = x ^ 2) ∨ (∃ x : ℕ, n = 2 * x ^ 2))] :
    evenRedCount n ≡
      if (∃ x : ℕ, n = x ^ 2) ∨ (∃ x : ℕ, n = 2 * x ^ 2) then 1 else 0 [MOD 2] := by
  rw [← ZMod.natCast_eq_natCast_iff]
  have h := congrArg (coeff n) evenRedSeries_zmod_two
  rw [coeff_evenRedSeries, add_assoc, map_add, coeff_one,
    ite_eq_right (show n ≠ 0 by omega), zero_add, coeff_posSq_add_expand_two_zmod_two hn] at h
  rw [h]; split_ifs <;> simp

/-- For every `n ≥ 1`, `oddRedCount n ≡ 1 [MOD 2]` if `n` is a square or twice a square, and
`oddRedCount n ≡ 0 [MOD 2]` otherwise. -/
theorem oddRedCount_mod_two {n : ℕ} (hn : 1 ≤ n)
    [Decidable ((∃ x : ℕ, n = x ^ 2) ∨ (∃ x : ℕ, n = 2 * x ^ 2))] :
    oddRedCount n ≡
      if (∃ x : ℕ, n = x ^ 2) ∨ (∃ x : ℕ, n = 2 * x ^ 2) then 1 else 0 [MOD 2] := by
  rw [← ZMod.natCast_eq_natCast_iff]
  have h := congrArg (coeff n) oddRedSeries_zmod_two
  rw [coeff_oddRedSeries, coeff_posSq_add_expand_two_zmod_two hn] at h
  rw [h]; split_ifs <;> simp

/-- Unified parity characterization modulo $2$: for `i : Fin 2` and `n ≥ 1`,
`twoColorParityCount i n` is odd if and only if `n` is a square or twice a square. -/
theorem twoColorParityCount_mod_two (i : Fin 2) {n : ℕ} (hn : 1 ≤ n)
    [Decidable ((∃ x : ℕ, n = x ^ 2) ∨ (∃ x : ℕ, n = 2 * x ^ 2))] :
    twoColorParityCount i n ≡
      if (∃ x : ℕ, n = x ^ 2) ∨ (∃ x : ℕ, n = 2 * x ^ 2) then 1 else 0 [MOD 2] := by
  fin_cases i
  · exact evenRedCount_mod_two hn
  · exact oddRedCount_mod_two hn

/-- For `n ≥ 1`, `evenRedCount n ≡ 1 [MOD 2]` when `n` is a square or twice a square. -/
theorem evenRedCount_mod_two_of_sq_or_two_mul_sq {n : ℕ} (hn : 1 ≤ n)
    (h : (∃ x : ℕ, n = x ^ 2) ∨ (∃ x : ℕ, n = 2 * x ^ 2)) : evenRedCount n ≡ 1 [MOD 2] := by
  classical simpa [h] using evenRedCount_mod_two hn

/-- For `n ≥ 1`, `evenRedCount n ≡ 0 [MOD 2]` when `n` is neither a square nor twice a square. -/
theorem evenRedCount_mod_two_of_not {n : ℕ} (hn : 1 ≤ n)
    (h : ¬ ((∃ x : ℕ, n = x ^ 2) ∨ (∃ x : ℕ, n = 2 * x ^ 2))) : evenRedCount n ≡ 0 [MOD 2] := by
  classical simpa [h] using evenRedCount_mod_two hn

/-- For `n ≥ 1`, `oddRedCount n ≡ 1 [MOD 2]` when `n` is a square or twice a square. -/
theorem oddRedCount_mod_two_of_sq_or_two_mul_sq {n : ℕ} (hn : 1 ≤ n)
    (h : (∃ x : ℕ, n = x ^ 2) ∨ (∃ x : ℕ, n = 2 * x ^ 2)) : oddRedCount n ≡ 1 [MOD 2] := by
  classical simpa [h] using oddRedCount_mod_two hn

/-- For `n ≥ 1`, `oddRedCount n ≡ 0 [MOD 2]` when `n` is neither a square nor twice a square. -/
theorem oddRedCount_mod_two_of_not {n : ℕ} (hn : 1 ≤ n)
    (h : ¬ ((∃ x : ℕ, n = x ^ 2) ∨ (∃ x : ℕ, n = 2 * x ^ 2))) : oddRedCount n ≡ 0 [MOD 2] := by
  classical simpa [h] using oddRedCount_mod_two hn

private lemma mod_two_iff_zero_of_ite {a : ℕ} {P : Prop} [Decidable P]
    (h : a ≡ if P then 1 else 0 [MOD 2]) : a ≡ 0 [MOD 2] ↔ ¬ P := by
  split_ifs at h with hp
  · exact ⟨fun h0 ↦ by have h10 := h.symm.trans h0; norm_num [Nat.ModEq] at h10,
      fun hnot ↦ absurd hp hnot⟩
  · exact ⟨fun _ ↦ hp, fun _ ↦ h⟩

/-- For `n ≥ 1`, `evenRedCount n ≡ 0 [MOD 2]` if and only if `n` is neither a square nor twice a
square. -/
theorem evenRedCount_mod_two_iff_zero {n : ℕ} (hn : 1 ≤ n) :
    evenRedCount n ≡ 0 [MOD 2] ↔ ¬ ((∃ x : ℕ, n = x ^ 2) ∨ (∃ x : ℕ, n = 2 * x ^ 2)) := by
  classical exact mod_two_iff_zero_of_ite (evenRedCount_mod_two hn)

/-- For `n ≥ 1`, `oddRedCount n ≡ 0 [MOD 2]` if and only if `n` is neither a square nor twice a
square. -/
theorem oddRedCount_mod_two_iff_zero {n : ℕ} (hn : 1 ≤ n) :
    oddRedCount n ≡ 0 [MOD 2] ↔ ¬ ((∃ x : ℕ, n = x ^ 2) ∨ (∃ x : ℕ, n = 2 * x ^ 2)) := by
  classical exact mod_two_iff_zero_of_ite (oddRedCount_mod_two hn)

/-- For `i : Fin 2` and `n ≥ 1`, `twoColorParityCount i n ≡ 0 [MOD 2]` if and only if `n` is
neither a square nor twice a square. -/
theorem twoColorParityCount_mod_two_iff_zero (i : Fin 2) {n : ℕ} (hn : 1 ≤ n) :
    twoColorParityCount i n ≡ 0 [MOD 2] ↔
      ¬ ((∃ x : ℕ, n = x ^ 2) ∨ (∃ x : ℕ, n = 2 * x ^ 2)) := by
  fin_cases i
  · exact evenRedCount_mod_two_iff_zero hn
  · exact oddRedCount_mod_two_iff_zero hn

/-! ### Quadratic / Double-Quadratic Residue Characterization and Odd Prime Powers Modulo 2 -/

/-- The set $\mathcal{Q}_M = \{x^2 \bmod M : x \in \mathbb{Z}\} \cup
\{2x^2 \bmod M : x \in \mathbb{Z}\} \subseteq \mathbb{Z}/M\mathbb{Z}$. -/
@[expose] def quadDoubleResidues (M : ℕ) : Set (ZMod M) :=
  {y | ∃ x : ℤ, y = (x : ZMod M) ^ 2} ∪ {y | ∃ x : ℤ, y = 2 * (x : ZMod M) ^ 2}

theorem quadDoubleResidues_def (M : ℕ) :
    quadDoubleResidues M =
      {y | ∃ x : ℤ, y = (x : ZMod M) ^ 2} ∪ {y | ∃ x : ℤ, y = 2 * (x : ZMod M) ^ 2} := rfl

@[simp, grind =] theorem mem_quadDoubleResidues_iff {M : ℕ} {y : ZMod M} :
    y ∈ quadDoubleResidues M ↔
      (∃ x : ℤ, y = (x : ZMod M) ^ 2) ∨ (∃ x : ℤ, y = 2 * (x : ZMod M) ^ 2) := Iff.rfl

/-- Zero always belongs to `quadDoubleResidues M`. -/
theorem zero_mem_quadDoubleResidues (M : ℕ) : (0 : ZMod M) ∈ quadDoubleResidues M :=
  Or.inl ⟨0, by simp⟩

/-- Finite decidability criterion for non-membership in `quadDoubleResidues M` when `1 ≤ M`. -/
theorem not_mem_quadDoubleResidues_iff_forall_fin {M : ℕ} (hM : 1 ≤ M) (r : ℕ) :
    (r : ZMod M) ∉ quadDoubleResidues M ↔
      ∀ x : Fin M, x.1 ^ 2 % M ≠ r % M ∧ (2 * x.1 ^ 2) % M ≠ r % M := by
  have : NeZero M := ⟨by omega⟩
  rw [mem_quadDoubleResidues_iff, not_or]
  constructor
  · rintro ⟨h1, h2⟩ x
    refine ⟨fun heq ↦ h1 ⟨x.1, ?_⟩, fun heq ↦ h2 ⟨x.1, ?_⟩⟩
    · simpa using ((ZMod.natCast_eq_natCast_iff (x.1 ^ 2) r M).mpr heq).symm
    · simpa using ((ZMod.natCast_eq_natCast_iff (2 * x.1 ^ 2) r M).mpr heq).symm
  · intro hall
    refine ⟨?_, ?_⟩ <;> rintro ⟨x, hx⟩
    · let k : Fin M := ⟨(x : ZMod M).val, ZMod.val_lt _⟩
      have hz : ((k.1 ^ 2 : ℕ) : ZMod M) = (r : ZMod M) := by
        simpa [k, ZMod.natCast_zmod_val] using hx.symm
      exact (hall k).1 ((ZMod.natCast_eq_natCast_iff _ _ M).mp hz)
    · let k : Fin M := ⟨(x : ZMod M).val, ZMod.val_lt _⟩
      have hz : ((2 * k.1 ^ 2 : ℕ) : ZMod M) = (r : ZMod M) := by
        simpa [k, ZMod.natCast_zmod_val] using hx.symm
      exact (hall k).2 ((ZMod.natCast_eq_natCast_iff _ _ M).mp hz)

private lemma exists_lift_mul_sq {M r c : ℕ} (hM : 1 ≤ M) (hr : r < M) (hc : 1 ≤ c) {x : ℤ}
    (hx : (r : ZMod M) = (c : ZMod M) * (x : ZMod M) ^ 2) :
    ∃ N X : ℕ, 1 ≤ M * N + r ∧ M * N + r = c * X ^ 2 := by
  have : NeZero M := ⟨by omega⟩
  set X : ℕ := (x : ZMod M).val + M
  have hX_cast : (X : ZMod M) = (x : ZMod M) := by
    simp [X]
  have hmod : c * X ^ 2 ≡ r [MOD M] := (ZMod.natCast_eq_natCast_iff _ _ M).mp <| by
    simpa [hX_cast] using hx.symm
  have hXM : M ≤ X := Nat.le_add_left M _
  have hM2 : M ≤ M ^ 2 := Nat.le_self_pow two_ne_zero M
  have hX2 : M ^ 2 ≤ X ^ 2 := Nat.pow_le_pow_left hXM 2
  have hle : r ≤ c * X ^ 2 := by nlinarith
  have hdvd : M ∣ c * X ^ 2 - r := (Nat.modEq_iff_dvd' hle).mp hmod.symm
  refine ⟨(c * X ^ 2 - r) / M, X, ?_, ?_⟩
  · rw [Nat.mul_div_cancel' hdvd, Nat.sub_add_cancel hle]; nlinarith
  · rw [Nat.mul_div_cancel' hdvd, Nat.sub_add_cancel hle]

/-- Arithmetic-progression vanishing criterion: if a function `f : ℕ → ℕ` vanishes modulo `m` on
positive integers precisely off squares and doubled squares, then `f (M * n + r) ≡ 0 [MOD m]` for
all `n` if and only if `(r : ZMod M) ∉ quadDoubleResidues M`. -/
theorem forall_modEq_zero_iff_not_mem_quadDoubleResidues {f : ℕ → ℕ} {m : ℕ}
    (hf : ∀ n : ℕ, 1 ≤ n →
      (f n ≡ 0 [MOD m] ↔ ¬ ((∃ x : ℕ, n = x ^ 2) ∨ (∃ x : ℕ, n = 2 * x ^ 2))))
    {M r : ℕ} (hM : 1 ≤ M) (hr : r < M) :
    (∀ n : ℕ, f (M * n + r) ≡ 0 [MOD m]) ↔ (r : ZMod M) ∉ quadDoubleResidues M := by
  constructor
  · intro hall hmem
    rcases (mem_quadDoubleResidues_iff.mp hmem) with ⟨x, hx⟩ | ⟨x, hx⟩
    · obtain ⟨N, X, hpos, hMN⟩ := exists_lift_mul_sq hM hr le_rfl
        (by simpa using hx : (r : ZMod M) = (1 : ℕ) * (x : ZMod M) ^ 2)
      exact ((hf _ hpos).mp (hall N)) (Or.inl ⟨X, by simpa using hMN⟩)
    · obtain ⟨N, X, hpos, hMN⟩ :=
        exists_lift_mul_sq hM hr (by decide : 1 ≤ 2) (by simpa using hx)
      exact ((hf _ hpos).mp (hall N)) (Or.inr ⟨X, hMN⟩)
  · intro hnot n
    have hr0 : r ≠ 0 := by rintro rfl; exact hnot (by simpa using zero_mem_quadDoubleResidues M)
    refine (hf _ (by omega)).mpr ?_
    rintro (⟨x, hx⟩ | ⟨x, hx⟩)
    · apply hnot; refine Or.inl ⟨(x : ℤ), ?_⟩
      simpa [ZMod.natCast_self] using congrArg (fun k : ℕ ↦ (k : ZMod M)) hx
    · apply hnot; refine Or.inr ⟨(x : ℤ), ?_⟩
      simpa [ZMod.natCast_self] using congrArg (fun k : ℕ ↦ (k : ZMod M)) hx

/-- Arithmetic-progression characterization of `evenRedCount` modulo $2$. -/
theorem forall_evenRedCount_mod_two_iff {M r : ℕ} (hM : 1 ≤ M) (hr : r < M) :
    (∀ n : ℕ, evenRedCount (M * n + r) ≡ 0 [MOD 2]) ↔ (r : ZMod M) ∉ quadDoubleResidues M :=
  forall_modEq_zero_iff_not_mem_quadDoubleResidues (fun _ hn ↦ evenRedCount_mod_two_iff_zero hn)
    hM hr

/-- Arithmetic-progression characterization of `oddRedCount` modulo $2$. -/
theorem forall_oddRedCount_mod_two_iff {M r : ℕ} (hM : 1 ≤ M) (hr : r < M) :
    (∀ n : ℕ, oddRedCount (M * n + r) ≡ 0 [MOD 2]) ↔ (r : ZMod M) ∉ quadDoubleResidues M :=
  forall_modEq_zero_iff_not_mem_quadDoubleResidues (fun _ hn ↦ oddRedCount_mod_two_iff_zero hn)
    hM hr

/-- Unified arithmetic-progression characterization of `twoColorParityCount i` modulo $2$. -/
theorem forall_twoColorParityCount_mod_two_iff (i : Fin 2) {M r : ℕ} (hM : 1 ≤ M) (hr : r < M) :
    (∀ n : ℕ, twoColorParityCount i (M * n + r) ≡ 0 [MOD 2]) ↔
      (r : ZMod M) ∉ quadDoubleResidues M :=
  forall_modEq_zero_iff_not_mem_quadDoubleResidues
    (fun _ hn ↦ twoColorParityCount_mod_two_iff_zero i hn) hM hr

/-- For any odd prime `p`, integers `α s : ℕ`, and `B ≥ 1` with `¬ p ∣ B`,
`evenRedCount (2 ^ α * p ^ (2 * s + 1) * B) ≡ 0 [MOD 2]`. -/
theorem evenRedCount_odd_prime_pow_mod_two {p α s B : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hB : 1 ≤ B) (hdvd : ¬ p ∣ B) :
    evenRedCount (2 ^ α * p ^ (2 * s + 1) * B) ≡ 0 [MOD 2] := by
  obtain ⟨hpos, hnot⟩ := not_sq_or_two_mul_sq_of_odd_prime_pow hp hp2 hB hdvd
  exact (evenRedCount_mod_two_iff_zero hpos).mpr hnot

/-- For any odd prime `p`, integers `α s : ℕ`, and `B ≥ 1` with `¬ p ∣ B`,
`oddRedCount (2 ^ α * p ^ (2 * s + 1) * B) ≡ 0 [MOD 2]`. -/
theorem oddRedCount_odd_prime_pow_mod_two {p α s B : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hB : 1 ≤ B) (hdvd : ¬ p ∣ B) :
    oddRedCount (2 ^ α * p ^ (2 * s + 1) * B) ≡ 0 [MOD 2] := by
  obtain ⟨hpos, hnot⟩ := not_sq_or_two_mul_sq_of_odd_prime_pow hp hp2 hB hdvd
  exact (oddRedCount_mod_two_iff_zero hpos).mpr hnot

/-- Unified odd-prime-power vanishing modulo $2$ for `twoColorParityCount i`. -/
theorem twoColorParityCount_odd_prime_pow_mod_two (i : Fin 2) {p α s B : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (hB : 1 ≤ B) (hdvd : ¬ p ∣ B) :
    twoColorParityCount i (2 ^ α * p ^ (2 * s + 1) * B) ≡ 0 [MOD 2] := by
  fin_cases i
  · exact evenRedCount_odd_prime_pow_mod_two hp hp2 hB hdvd
  · exact oddRedCount_odd_prime_pow_mod_two hp hp2 hB hdvd

/-! ### Divisor-Sum Recurrences Modulo 2 via Formal Logarithmic Differentiation -/

private lemma derivative_mul_eq {R : Type*} [CommRing R] (f g : R⟦X⟧) :
    PowerSeries.derivative (f * g) =
      f * PowerSeries.derivative g + g * PowerSeries.derivative f := by
  simpa only [smul_eq_mul] using PowerSeries.derivative.leibniz f g

private lemma derivative_expand_two_zmod_two (g : (ZMod 2)⟦X⟧) :
    PowerSeries.derivative (expand 2 (NeZero.ne 2) g) = 0 := by
  ext n
  rw [PowerSeries.coeff_derivative, coeff_expand, map_zero]
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · simp [show ¬ 2 ∣ k + k + 1 by omega]
  · rw [← Nat.cast_add_one, show 2 * k + 1 + 1 = 2 * (k + 1) by omega, Nat.cast_mul]
    exact mul_eq_zero_of_right _ (mul_eq_zero_of_left (by decide : ((2 : ℕ) : ZMod 2) = 0) _)

private lemma derivative_prod_range_eq_zero {f : ℕ → (ZMod 2)⟦X⟧}
    (hf : ∀ m, PowerSeries.derivative (f m) = 0) (N : ℕ) :
    PowerSeries.derivative (∏ m ∈ Finset.range N, f m) = 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.prod_range_succ, derivative_mul_eq, ih, hf N, mul_zero, mul_zero, add_zero]

private lemma derivative_tprod_one_add_even_zmod_two {a b : ℕ} (ha : a ≠ 0)
    (heva : Even a) (hevb : Even b) :
    PowerSeries.derivative (∏' m : ℕ, (1 + (X : (ZMod 2)⟦X⟧) ^ (a * m + b))) = 0 := by
  let g : ℕ → (ZMod 2)⟦X⟧ := fun m ↦ 1 + X ^ (a * m + b)
  have hdvd : ∀ d i, i ∉ Finset.range (d + 1) → X ^ (d + 1) ∣ g i - 1 := fun d i hi ↦ by
    have hle : d + 1 ≤ i := Nat.le_of_not_lt (Finset.mem_range.not.mp hi)
    have h1 : i ≤ a * i := Nat.le_mul_of_pos_left i (Nat.pos_of_ne_zero ha)
    rw [show g i - 1 = X ^ (a * i + b) by simp [g]]
    exact pow_dvd_pow (X : (ZMod 2)⟦X⟧) (by omega)
  have hp := WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun d ↦ Finset.range (d + 1)) hdvd
  have hdg : ∀ m, PowerSeries.derivative (g m) = 0 := fun m ↦ by
    dsimp only [g]
    rw [map_add, PowerSeries.derivative_one, zero_add, PowerSeries.derivative_pow,
      PowerSeries.derivative_X, mul_one]
    obtain ⟨ka, rfl⟩ := heva; obtain ⟨kb, rfl⟩ := hevb
    rw [show (ka + ka) * m + (kb + kb) = 2 * (ka * m + kb) by ring, Nat.cast_mul,
      show ((2 : ℕ) : (ZMod 2)⟦X⟧) = C ((2 : ℕ) : ZMod 2) from rfl,
      show ((2 : ℕ) : ZMod 2) = 0 by decide, map_zero, zero_mul, zero_mul]
  ext n
  rw [PowerSeries.coeff_derivative, map_zero, hp.tprod_eq, coeff_mk]
  have hzero := congrArg (coeff n) (derivative_prod_range_eq_zero hdg (n + 2))
  rwa [PowerSeries.coeff_derivative, map_zero] at hzero

private lemma sum_Icc_lambert_odd_eq_sum_range (N : ℕ) :
    (∑ j ∈ Finset.Icc 1 (2 * N),
      lambertTerm (if j % 2 = 1 then (j : ZMod 2) else 0) j j) =
      ∑ m ∈ Finset.range N, lambertTerm ((2 * m + 1 : ℕ) : ZMod 2) (2 * m + 1) (2 * m + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h1 : Finset.Icc 1 (2 * (N + 1)) =
        insert (2 * N + 2) (insert (2 * N + 1) (Finset.Icc 1 (2 * N))) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h1, Finset.sum_insert (by simp), Finset.sum_insert (by simp), ih,
      Finset.sum_range_succ, show (2 * N + 2) % 2 = 0 by omega,
      show (2 * N + 1) % 2 = 1 by omega]
    simp [add_comm]

private lemma X_mul_derivative_prod_one_sub_odd_zmod_two (N : ℕ) :
    X * PowerSeries.derivative (∏ m ∈ Finset.range N, (1 - (X : (ZMod 2)⟦X⟧) ^ (2 * m + 1))) =
      (∏ m ∈ Finset.range N, (1 - (X : (ZMod 2)⟦X⟧) ^ (2 * m + 1))) *
        ∑ m ∈ Finset.range N, lambertTerm ((2 * m + 1 : ℕ) : ZMod 2) (2 * m + 1) (2 * m + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    set Q := ∏ m ∈ Finset.range N, (1 - (X : (ZMod 2)⟦X⟧) ^ (2 * m + 1))
    set L := ∑ m ∈ Finset.range N, lambertTerm ((2 * m + 1 : ℕ) : ZMod 2) (2 * m + 1) (2 * m + 1)
    set u : (ZMod 2)⟦X⟧ := 1 - X ^ (2 * N + 1)
    set t := lambertTerm ((2 * N + 1 : ℕ) : ZMod 2) (2 * N + 1) (2 * N + 1)
    have hdu : X * PowerSeries.derivative u = t * u := by
      rw [mul_one_sub_X_pow_lambertTerm _ _ (Nat.succ_ne_zero (2 * N))]
      dsimp only [u]
      rw [map_sub, PowerSeries.derivative_one, zero_sub, neg_eq_self_zmod_two,
        PowerSeries.derivative_pow, PowerSeries.derivative_X, mul_one, Nat.add_sub_cancel,
        show ((2 * N + 1 : ℕ) : (ZMod 2)⟦X⟧) = C ((2 * N + 1 : ℕ) : ZMod 2) from
          (map_natCast C _).symm,
        show (X : (ZMod 2)⟦X⟧) ^ (2 * N + 1) = X * X ^ (2 * N) by rw [pow_succ']]
      ring
    rw [Finset.prod_range_succ, Finset.sum_range_succ, derivative_mul_eq]
    calc X * (Q * PowerSeries.derivative u + u * PowerSeries.derivative Q)
        = Q * (X * PowerSeries.derivative u) + u * (X * PowerSeries.derivative Q) := by ring
      _ = Q * (t * u) + u * (Q * L) := by rw [hdu, ih]
      _ = Q * u * (L + t) := by ring

private lemma X_mul_derivative_tprod_one_sub_odd_zmod_two :
    X * PowerSeries.derivative (∏' m : ℕ, (1 - (X : (ZMod 2)⟦X⟧) ^ (2 * m + 1))) =
      (∏' m : ℕ, (1 - (X : (ZMod 2)⟦X⟧) ^ (2 * m + 1))) *
        lambertSeries (fun k ↦ (k : ZMod 2)) := by
  let g : ℕ → (ZMod 2)⟦X⟧ := fun m ↦ 1 - X ^ (2 * m + 1)
  have hdvd : ∀ d i, i ∉ Finset.range (d + 1) → X ^ (d + 1) ∣ g i - 1 := fun d i hi ↦ by
    have hle : d + 1 ≤ i := Nat.le_of_not_lt (Finset.mem_range.not.mp hi)
    rw [show g i - 1 = -(X : (ZMod 2)⟦X⟧) ^ (2 * i + 1) by simp [g]]
    exact dvd_neg.mpr (pow_dvd_pow (X : (ZMod 2)⟦X⟧) (by omega))
  have hp := WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun d ↦ Finset.range (d + 1)) hdvd
  have hQ_eq : ∀ n k, k ≤ n →
      coeff k (∏' m : ℕ, g m) = coeff k (∏ m ∈ Finset.range (n + 1), g m) := fun n k hkn ↦ by
    rw [hp.tprod_eq, coeff_mk]
    exact (coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one (Finset.range_mono (by omega))
      fun i hi ↦ hdvd k i (Finset.mem_sdiff.mp hi).2).symm
  have hL_eq : ∀ n k, k ≤ n →
      coeff k (lambertSeries (fun j ↦ (j : ZMod 2))) =
        coeff k (∑ m ∈ Finset.range (n + 1),
          lambertTerm ((2 * m + 1 : ℕ) : ZMod 2) (2 * m + 1) (2 * m + 1)) := fun n k hkn ↦ by
    have hodd_eq : lambertSeries (fun j ↦ (j : ZMod 2)) =
        lambertSeries (fun j ↦ if j % 2 = 1 then (j : ZMod 2) else 0) := by
      rw [← oddLambert_congr_sigma, oddLambert_eq_lambertSeries_odd]
    rw [hodd_eq, ← sum_Icc_lambert_odd_eq_sum_range (n + 1), lambertSeries_def]
    exact (coeff_sum_lambertTerm_eq_coeff_shiftedLambertSeries (s := id)
      (fun _ _ ↦ le_rfl) (by omega : k ≤ 2 * (n + 1))).symm
  ext n
  have hfin := congrArg (coeff n) (X_mul_derivative_prod_one_sub_odd_zmod_two (n + 1))
  have hlhs : coeff n (X * PowerSeries.derivative (∏' m : ℕ, g m)) =
      coeff n (X * PowerSeries.derivative (∏ m ∈ Finset.range (n + 1), g m)) := by
    rcases n with _ | m
    · simp
    · rw [coeff_succ_X_mul, coeff_succ_X_mul, PowerSeries.coeff_derivative,
        PowerSeries.coeff_derivative, hQ_eq (m + 1) (m + 1) le_rfl]
  have hrhs : coeff n ((∏' m : ℕ, g m) * lambertSeries (fun j ↦ (j : ZMod 2))) =
      coeff n ((∏ m ∈ Finset.range (n + 1), g m) *
        ∑ m ∈ Finset.range (n + 1),
          lambertTerm ((2 * m + 1 : ℕ) : ZMod 2) (2 * m + 1) (2 * m + 1)) := by
    rw [coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun kl hkl ↦ ?_
    have hle := Finset.mem_antidiagonal.mp hkl
    rw [hQ_eq n kl.1 (by omega), hL_eq n kl.2 (by omega)]
  exact hlhs.trans (hfin.trans hrhs.symm)

private lemma X_mul_derivative_redSeries_zmod_two (F G : (ZMod 2)⟦X⟧)
    (hprod : F * (∏' m : ℕ, (1 - (X : (ZMod 2)⟦X⟧) ^ (2 * m + 1))) *
        expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 2)) ^ 2 = G) :
    (∏' m : ℕ, (1 - (X : (ZMod 2)⟦X⟧) ^ (2 * m + 1))) *
        expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 2)) ^ 2 *
        (X * PowerSeries.derivative F + F * lambertSeries (fun k ↦ (k : ZMod 2))) =
      X * PowerSeries.derivative G := by
  set P := ∏' m : ℕ, (1 - (X : (ZMod 2)⟦X⟧) ^ (2 * m + 1))
  set E2 := expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 2))
  have hdE2 : PowerSeries.derivative (E2 ^ 2) = 0 := by
    rw [← map_pow]; exact derivative_expand_two_zmod_two _
  have h1 := congrArg (fun h ↦ X * PowerSeries.derivative h) hprod
  rw [derivative_mul_eq, hdE2, mul_zero, zero_add, derivative_mul_eq] at h1
  calc P * E2 ^ 2 * (X * PowerSeries.derivative F + F * lambertSeries (fun k ↦ (k : ZMod 2)))
      = E2 ^ 2 * (P * (X * PowerSeries.derivative F) +
          F * (P * lambertSeries (fun k ↦ (k : ZMod 2)))) := by ring
    _ = E2 ^ 2 * (P * (X * PowerSeries.derivative F) + F * (X * PowerSeries.derivative P)) := by
        rw [← X_mul_derivative_tprod_one_sub_odd_zmod_two]
    _ = X * (E2 ^ 2 * (F * PowerSeries.derivative P + P * PowerSeries.derivative F)) := by ring
    _ = X * PowerSeries.derivative G := h1

private lemma isUnit_tprod_one_sub_odd_mul_expand_two_sq :
    IsUnit ((∏' m : ℕ, (1 - (X : (ZMod 2)⟦X⟧) ^ (2 * m + 1))) *
      expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 2)) ^ 2) := by
  have hP : IsUnit (∏' m : ℕ, (1 - (X : (ZMod 2)⟦X⟧) ^ (2 * m + 1))) := by
    have heq : (∏' m : ℕ, (1 - (X : (ZMod 2)⟦X⟧) ^ (2 * m + 1))) =
        ∏' m : ℕ, (1 - (X : (ZMod 2)⟦X⟧) * ((X : (ZMod 2)⟦X⟧) ^ 2) ^ m) := by
      congr 1; funext m; rw [← pow_mul, ← pow_succ']
    rw [heq]
    exact isUnit_tprod_one_sub_mul_pow constantCoeff_X
      (by rw [map_pow, constantCoeff_X, zero_pow two_ne_zero])
  exact hP.mul ((isUnit_expand_pentagonalSeries (ZMod 2) (NeZero.ne 2)).pow 2)

private lemma derivative_expand_sixteen_pentagonal_zmod_two :
    PowerSeries.derivative (expand 16 (NeZero.ne 16) (pentagonalSeries (ZMod 2))) = 0 := by
  rw [← expand_expand_eq (NeZero.ne 2) (NeZero.ne 8) (NeZero.ne 16) rfl]
  exact derivative_expand_two_zmod_two _

private lemma coeff_mul_lambertSeries_sigma_Icc (S : (ZMod 2)⟦X⟧) (c : ℕ → ℕ)
    (hS : ∀ k, coeff k S = (c k : ZMod 2)) (n : ℕ) :
    coeff n (S * lambertSeries (fun k ↦ (k : ZMod 2))) =
      ((∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.sigma 1 k * c (n - k) : ℕ) : ZMod 2) := by
  rw [mul_comm, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦
    coeff a (lambertSeries (fun k ↦ (k : ZMod 2))) * coeff b S)]
  simp only [Nat.succ_eq_add_one, coeff_lambertSeries_sigma, hS, Nat.cast_sum, Nat.cast_mul]
  rw [show Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
    Finset.sum_insert (by simp), ArithmeticFunction.map_zero, Nat.cast_zero, zero_mul, zero_add]

/-- Modulo-$2$ divisor-sum recurrence for `evenRedCount` ($F_0$):
for every $n \ge 1$, $n F_0(n) \equiv \sum_{k=1}^{n} \sigma(k) F_0(n - k) \pmod 2$. -/
theorem mul_evenRedCount_modEq_sum_sigma {n : ℕ} (hn : 1 ≤ n) :
    n * evenRedCount n ≡
      ∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.sigma 1 k * evenRedCount (n - k) [MOD 2] := by
  have hG : PowerSeries.derivative (expand 16 (NeZero.ne 16) (pentagonalSeries (ZMod 2)) *
      (∏' m : ℕ, (1 + (X : (ZMod 2)⟦X⟧) ^ (16 * m + 6))) *
      (∏' m : ℕ, (1 + (X : (ZMod 2)⟦X⟧) ^ (16 * m + 10)))) = 0 := by
    have hd6 := derivative_tprod_one_add_even_zmod_two (a := 16) (b := 6)
      (by decide) ⟨8, rfl⟩ ⟨3, rfl⟩
    have hd10 := derivative_tprod_one_add_even_zmod_two (a := 16) (b := 10)
      (by decide) ⟨8, rfl⟩ ⟨5, rfl⟩
    rw [derivative_mul_eq, derivative_mul_eq, derivative_expand_sixteen_pentagonal_zmod_two,
      hd6, hd10]
    simp
  have hrel := X_mul_derivative_redSeries_zmod_two (evenRedSeries (ZMod 2)) _
    (evenRedSeries_mul_qPochhammer (ZMod 2))
  rw [hG, mul_zero] at hrel
  have hzero : X * PowerSeries.derivative (evenRedSeries (ZMod 2)) +
      evenRedSeries (ZMod 2) * lambertSeries (fun k ↦ (k : ZMod 2)) = 0 :=
    isUnit_tprod_one_sub_odd_mul_expand_two_sq.mul_left_cancel (by simpa using hrel)
  have heq : X * PowerSeries.derivative (evenRedSeries (ZMod 2)) =
      evenRedSeries (ZMod 2) * lambertSeries (fun k ↦ (k : ZMod 2)) := by
    rw [← neg_eq_self_zmod_two (evenRedSeries (ZMod 2) * lambertSeries (fun k ↦ (k : ZMod 2)))]
    exact eq_neg_of_add_eq_zero_left hzero
  rw [← ZMod.natCast_eq_natCast_iff]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hm := congrArg (coeff (m + 1)) heq
  rw [coeff_succ_X_mul, PowerSeries.coeff_derivative, coeff_evenRedSeries,
    coeff_mul_lambertSeries_sigma_Icc _ _ (coeff_evenRedSeries (ZMod 2))] at hm
  simpa [Nat.cast_mul, mul_comm] using hm

/-- Modulo-$2$ divisor-sum recurrence for `oddRedCount` ($F_1$):
for every $n \ge 1$, $n F_1(n) \equiv F_1(n) + \sum_{k=1}^{n} \sigma(k) F_1(n - k) \pmod 2$. -/
theorem mul_oddRedCount_modEq_sum_sigma {n : ℕ} (hn : 1 ≤ n) :
    n * oddRedCount n ≡
      oddRedCount n +
        ∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.sigma 1 k * oddRedCount (n - k) [MOD 2] := by
  set H : (ZMod 2)⟦X⟧ := expand 16 (NeZero.ne 16) (pentagonalSeries (ZMod 2)) *
    (∏' m : ℕ, (1 + (X : (ZMod 2)⟦X⟧) ^ (16 * m + 2))) *
    (∏' m : ℕ, (1 + (X : (ZMod 2)⟦X⟧) ^ (16 * m + 14)))
  have hdH : PowerSeries.derivative H = 0 := by
    have hd2 := derivative_tprod_one_add_even_zmod_two (a := 16) (b := 2)
      (by decide) ⟨8, rfl⟩ ⟨1, rfl⟩
    have hd14 := derivative_tprod_one_add_even_zmod_two (a := 16) (b := 14)
      (by decide) ⟨8, rfl⟩ ⟨7, rfl⟩
    dsimp only [H]
    rw [derivative_mul_eq, derivative_mul_eq, derivative_expand_sixteen_pentagonal_zmod_two,
      hd2, hd14]
    simp
  have hprod : oddRedSeries (ZMod 2) * (∏' m : ℕ, (1 - (X : (ZMod 2)⟦X⟧) ^ (2 * m + 1))) *
      expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 2)) ^ 2 = X * H := by
    rw [oddRedSeries_mul_qPochhammer (ZMod 2)]; dsimp only [H]; ring
  have hrel := X_mul_derivative_redSeries_zmod_two (oddRedSeries (ZMod 2)) (X * H) hprod
  rw [derivative_mul_eq, hdH, mul_zero, zero_add, PowerSeries.derivative_X, mul_one,
    ← hprod] at hrel
  have hsum : X * PowerSeries.derivative (oddRedSeries (ZMod 2)) +
      oddRedSeries (ZMod 2) * lambertSeries (fun k ↦ (k : ZMod 2)) = oddRedSeries (ZMod 2) :=
    isUnit_tprod_one_sub_odd_mul_expand_two_sq.mul_left_cancel (by rw [hrel]; ring)
  have heq : X * PowerSeries.derivative (oddRedSeries (ZMod 2)) =
      oddRedSeries (ZMod 2) +
        oddRedSeries (ZMod 2) * lambertSeries (fun k ↦ (k : ZMod 2)) := by
    have hadd := congrArg (· + oddRedSeries (ZMod 2) * lambertSeries (fun k ↦ (k : ZMod 2))) hsum
    rwa [add_assoc, add_self_zmod_two, add_zero] at hadd
  rw [← ZMod.natCast_eq_natCast_iff]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hm := congrArg (coeff (m + 1)) heq
  rw [coeff_succ_X_mul, PowerSeries.coeff_derivative, map_add, coeff_oddRedSeries,
    coeff_mul_lambertSeries_sigma_Icc _ _ (coeff_oddRedSeries (ZMod 2))] at hm
  simpa [Nat.cast_add, Nat.cast_mul, mul_comm] using hm

/-! ### Congruences Modulo 4 and Modulo-8 Overpartition Series -/

private lemma four_mul_eq_zmod_eight_of_zmod_two {A B : ℤ⟦X⟧}
    (h : PowerSeries.map (Int.castRingHom (ZMod 2)) A =
      PowerSeries.map (Int.castRingHom (ZMod 2)) B) :
    (4 : (ZMod 8)⟦X⟧) * PowerSeries.map (Int.castRingHom (ZMod 8)) A =
      4 * PowerSeries.map (Int.castRingHom (ZMod 8)) B := by
  ext n
  have h2 := congrArg (coeff n) h
  rw [coeff_map, coeff_map] at h2
  have hsub : ((coeff n A - coeff n B : ℤ) : ZMod 2) = 0 := by
    push_cast; exact sub_eq_zero.mpr h2
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hsub
  push_cast at hk
  have hdvd8 : ((8 : ℕ) : ℤ) ∣ 4 * coeff n A - 4 * coeff n B := ⟨k, by push_cast; linarith⟩
  have h8 : ((4 * coeff n A - 4 * coeff n B : ℤ) : ZMod 8) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd8
  push_cast at h8
  rw [show (4 : (ZMod 8)⟦X⟧) = C (4 : ZMod 8) from (map_ofNat C 4).symm,
    coeff_C_mul, coeff_C_mul, coeff_map, coeff_map]
  exact sub_eq_zero.mp h8

/-- Modulo $8$, the overpartition generating series satisfies
$\overline{p}(X) \equiv 3 \varphi(-X) + 2 \varphi(X^2) - 4 \pmod 8$ in `(ZMod 8)⟦X⟧`. -/
theorem overpartitionSeries_zmod_eight :
    Nat.Partition.overpartitionSeries (ZMod 8) =
      3 * rescale (-1) (ramanujanPhi (ZMod 8)) +
        2 * expand 2 (NeZero.ne 2) (ramanujanPhi (ZMod 8)) - 4 := by
  set f1 := pentagonalSeries (ZMod 8)
  set f2 := expand 2 (NeZero.ne 2) f1
  have hf18 : f1 ^ 8 = f2 ^ 4 := by
    simpa [f1, f2] using pentagonalSeries_pow_two_pow_zmod (t := 3) (by decide)
  have hu : IsUnit (f1 ^ 2 * f2 ^ 3) :=
    ((isUnit_pentagonalSeries (ZMod 8)).pow 2).mul
      ((isUnit_expand_pentagonalSeries (ZMod 8) (NeZero.ne 2)).pow 3)
  have hcube : Nat.Partition.overpartitionSeries (ZMod 8) =
      rescale (-1) (ramanujanPhi (ZMod 8)) ^ 3 := by
    refine hu.mul_right_cancel ?_
    calc Nat.Partition.overpartitionSeries (ZMod 8) * (f1 ^ 2 * f2 ^ 3)
        = (Nat.Partition.overpartitionSeries (ZMod 8) * f1 ^ 2) * f2 ^ 3 := by ring
      _ = f2 ^ 4 := by rw [Nat.Partition.overpartitionSeries_mul_pentagonalSeries_sq (ZMod 8)]; ring
      _ = f1 ^ 8 := hf18.symm
      _ = f1 ^ 2 * (f1 ^ 2) ^ 3 := by ring
      _ = f1 ^ 2 * (rescale (-1) (ramanujanPhi (ZMod 8)) * f2) ^ 3 := by
          rw [← ramanujanPhi_neg_mul_expand_two (ZMod 8)]
      _ = rescale (-1) (ramanujanPhi (ZMod 8)) ^ 3 * (f1 ^ 2 * f2 ^ 3) := by ring
  set S : ℤ⟦X⟧ := rescale (-1) (posSqSeries ℤ)
  have hmapS2 : PowerSeries.map (Int.castRingHom (ZMod 2)) (S ^ 2) =
      PowerSeries.map (Int.castRingHom (ZMod 2)) (expand 2 (NeZero.ne 2) (posSqSeries ℤ)) := by
    rw [map_pow, map_expand_eq, map_posSqSeries_eq]
    have hS2 : PowerSeries.map (Int.castRingHom (ZMod 2)) S = posSqSeries (ZMod 2) := by
      ext n; rw [coeff_map, coeff_rescale, coeff_posSqSeries, coeff_posSqSeries]
      split_ifs <;> simp [show (-1 : ZMod 2) = 1 by decide]
    rw [hS2, expand_two_eq_sq_zmod_two]
  have h4sq := four_mul_eq_zmod_eight_of_zmod_two hmapS2
  rw [map_pow, map_expand_eq, map_rescale_posSqSeries_eq, map_posSqSeries_eq] at h4sq
  set s8 : (ZMod 8)⟦X⟧ := rescale (-1) (posSqSeries (ZMod 8))
  have hphi_neg : rescale (-1) (ramanujanPhi (ZMod 8)) = 1 + 2 * s8 := by
    rw [ramanujanPhi_eq_one_add_two_mul_posSqSeries, map_add, map_one, map_mul, map_ofNat]
  have hphi_exp : expand 2 (NeZero.ne 2) (ramanujanPhi (ZMod 8)) =
      1 + 2 * expand 2 (NeZero.ne 2) (posSqSeries (ZMod 8)) := by
    rw [ramanujanPhi_eq_one_add_two_mul_posSqSeries, map_add, map_one, map_mul, map_ofNat]
  have h8zero : (8 : (ZMod 8)⟦X⟧) = 0 := by
    rw [show (8 : (ZMod 8)⟦X⟧) = C ((8 : ℕ) : ZMod 8) from (map_ofNat C 8).symm,
      ZMod.natCast_self, map_zero]
  have h12eq4 : (12 : (ZMod 8)⟦X⟧) = 4 := by
    rw [show (12 : (ZMod 8)⟦X⟧) = C (12 : ZMod 8) from (map_ofNat C 12).symm,
      show (4 : (ZMod 8)⟦X⟧) = C (4 : ZMod 8) from (map_ofNat C 4).symm]; congr 1
  rw [hcube, hphi_neg, hphi_exp]
  calc (1 + 2 * s8) ^ 3
      = 1 + 6 * s8 + 12 * s8 ^ 2 + 8 * s8 ^ 3 := by ring
    _ = 1 + 6 * s8 + 4 * s8 ^ 2 := by rw [h12eq4, h8zero, zero_mul, add_zero]
    _ = 1 + 6 * s8 + 4 * expand 2 (NeZero.ne 2) (posSqSeries (ZMod 8)) := by rw [h4sq]
    _ = 3 * (1 + 2 * s8) + 2 * (1 + 2 * expand 2 (NeZero.ne 2) (posSqSeries (ZMod 8))) - 4 := by
        ring

private lemma overpartitionSeries_zmod_eight_posSq :
    Nat.Partition.overpartitionSeries (ZMod 8) =
      1 + 6 * rescale (-1) (posSqSeries (ZMod 8)) +
        4 * expand 2 (NeZero.ne 2) (posSqSeries (ZMod 8)) := by
  rw [overpartitionSeries_zmod_eight, ramanujanPhi_eq_one_add_two_mul_posSqSeries,
    map_add, map_one, map_mul, map_ofNat, map_add, map_one, map_mul, map_ofNat]
  ring

/-- Coefficient form of the modulo-$8$ overpartition generating series congruence:
$\overline{p}(n) \equiv \mathbf{1}_{n=0} + 6 (-1)^n \mathbf{1}_{n = r^2,\, r \ge 1}
+ 4 \mathbf{1}_{n = 2 r^2,\, r \ge 1} \pmod 8$. -/
theorem coeff_overpartitionSeries_zmod_eight (n : ℕ) :
    (Nat.Partition.overpartitionCount n : ZMod 8) =
      (if n = 0 then 1 else 0) +
        (if 1 ≤ n ∧ Nat.sqrt n ^ 2 = n then 6 * (-1 : ZMod 8) ^ n else 0) +
        (if 2 ∣ n ∧ 1 ≤ n / 2 ∧ Nat.sqrt (n / 2) ^ 2 = n / 2 then 4 else 0) := by
  have h := congrArg (coeff n) overpartitionSeries_zmod_eight_posSq
  rw [Nat.Partition.coeff_overpartitionSeries,
    show (6 : (ZMod 8)⟦X⟧) = C (6 : ZMod 8) from (map_ofNat C 6).symm,
    show (4 : (ZMod 8)⟦X⟧) = C (4 : ZMod 8) from (map_ofNat C 4).symm] at h
  rw [h, map_add, map_add, coeff_one, coeff_C_mul, coeff_C_mul, coeff_rescale, coeff_posSqSeries,
    coeff_expand_posSq]
  congr 1; · congr 1; split_ifs <;> ring
  · split_ifs <;> ring

/-- Modulo-$4$ generating series congruence for `evenRedCount` ($F_0$) in `(ZMod 4)⟦X⟧`. -/
theorem evenRedSeries_zmod_four :
    evenRedSeries (ZMod 4) =
      1 + 3 * rescale (-1) (posSqSeries (ZMod 4)) +
        2 * expand 2 (NeZero.ne 2) (posSqSeries (ZMod 4)) +
        3 * expand 2 (NeZero.ne 2) (rescale (-1) (posSqSeries (ZMod 4))) +
        2 * expand 4 (NeZero.ne 4) (posSqSeries (ZMod 4)) := by
  have h8 := two_smul_evenRedSeries_eq_overpartitionSeries (ZMod 8)
  rw [overpartitionSeries_zmod_eight_posSq, map_add, map_add, map_one, map_mul, map_mul,
    map_ofNat, map_ofNat, expand_expand_eq (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) rfl] at h8
  have h4 := series_eq_zmod_of_two_smul (m := 4) (evenRedSeries (ZMod 8)) (evenRedSeries (ZMod 4))
    evenRedCount (coeff_evenRedSeries (ZMod 8)) (coeff_evenRedSeries (ZMod 4))
    (1 + 3 * rescale (-1) (posSqSeries ℤ) + 2 * expand 2 (NeZero.ne 2) (posSqSeries ℤ) +
      3 * expand 2 (NeZero.ne 2) (rescale (-1) (posSqSeries ℤ)) +
      2 * expand 4 (NeZero.ne 4) (posSqSeries ℤ)) <| by
      rw [h8]; simp only [map_add, map_mul, map_one, map_ofNat, map_expand_eq,
        map_posSqSeries_eq, map_rescale_posSqSeries_eq]; ring
  simpa only [map_add, map_mul, map_one, map_ofNat, map_expand_eq,
    map_posSqSeries_eq, map_rescale_posSqSeries_eq] using h4

/-- Modulo-$4$ generating series congruence for `oddRedCount` ($F_1$) in `(ZMod 4)⟦X⟧`. -/
theorem oddRedSeries_zmod_four :
    oddRedSeries (ZMod 4) =
      3 * rescale (-1) (posSqSeries (ZMod 4)) +
        2 * expand 2 (NeZero.ne 2) (posSqSeries (ZMod 4)) -
        3 * expand 2 (NeZero.ne 2) (rescale (-1) (posSqSeries (ZMod 4))) -
        2 * expand 4 (NeZero.ne 4) (posSqSeries (ZMod 4)) := by
  have h8 := two_smul_oddRedSeries_eq_overpartitionSeries (ZMod 8)
  rw [overpartitionSeries_zmod_eight_posSq, map_add, map_add, map_one, map_mul, map_mul,
    map_ofNat, map_ofNat, expand_expand_eq (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) rfl] at h8
  have h4 := series_eq_zmod_of_two_smul (m := 4) (oddRedSeries (ZMod 8)) (oddRedSeries (ZMod 4))
    oddRedCount (coeff_oddRedSeries (ZMod 8)) (coeff_oddRedSeries (ZMod 4))
    (3 * rescale (-1) (posSqSeries ℤ) + 2 * expand 2 (NeZero.ne 2) (posSqSeries ℤ) -
      3 * expand 2 (NeZero.ne 2) (rescale (-1) (posSqSeries ℤ)) -
      2 * expand 4 (NeZero.ne 4) (posSqSeries ℤ)) <| by
      rw [h8]; simp only [map_sub, map_add, map_mul, map_ofNat, map_expand_eq,
        map_posSqSeries_eq, map_rescale_posSqSeries_eq]; ring
  simpa only [map_sub, map_add, map_mul, map_ofNat, map_expand_eq,
    map_posSqSeries_eq, map_rescale_posSqSeries_eq] using h4

private lemma coeff_evenRed_zmod_four_pos {n : ℕ} (hn : 1 ≤ n) :
    (evenRedCount n : ZMod 4) =
      (if 1 ≤ n ∧ Nat.sqrt n ^ 2 = n then 3 * (-1 : ZMod 4) ^ n else 0) +
        (if 2 ∣ n ∧ 1 ≤ n / 2 ∧ Nat.sqrt (n / 2) ^ 2 = n / 2 then
          2 + 3 * (-1 : ZMod 4) ^ (n / 2) else 0) +
        (if 4 ∣ n ∧ 1 ≤ n / 4 ∧ Nat.sqrt (n / 4) ^ 2 = n / 4 then 2 else 0) := by
  have h := congrArg (coeff n) evenRedSeries_zmod_four
  rw [coeff_evenRedSeries,
    show (3 : (ZMod 4)⟦X⟧) = C (3 : ZMod 4) from (map_ofNat C 3).symm,
    show (2 : (ZMod 4)⟦X⟧) = C (2 : ZMod 4) from (map_ofNat C 2).symm] at h
  rw [h, map_add, map_add, map_add, map_add, coeff_one, ite_eq_right (show n ≠ 0 by omega),
    zero_add, coeff_C_mul, coeff_C_mul, coeff_C_mul, coeff_C_mul, coeff_rescale, coeff_posSqSeries,
    coeff_expand_posSq, coeff_expand_rescale_posSq, coeff_expand_posSq]
  have hA : (3 : ZMod 4) * ((-1) ^ n * if 1 ≤ n ∧ n.sqrt ^ 2 = n then 1 else 0) =
      if 1 ≤ n ∧ n.sqrt ^ 2 = n then 3 * (-1 : ZMod 4) ^ n else 0 := by split_ifs <;> ring
  have hB : (2 : ZMod 4) * (if 2 ∣ n ∧ 1 ≤ n / 2 ∧ (n / 2).sqrt ^ 2 = n / 2 then 1 else 0) +
      3 * (if 2 ∣ n ∧ 1 ≤ n / 2 ∧ (n / 2).sqrt ^ 2 = n / 2 then (-1 : ZMod 4) ^ (n / 2) else 0) =
      if 2 ∣ n ∧ 1 ≤ n / 2 ∧ (n / 2).sqrt ^ 2 = n / 2 then
        2 + 3 * (-1 : ZMod 4) ^ (n / 2) else 0 := by split_ifs <;> ring
  have hC : (2 : ZMod 4) * (if 4 ∣ n ∧ 1 ≤ n / 4 ∧ (n / 4).sqrt ^ 2 = n / 4 then 1 else 0) =
      if 4 ∣ n ∧ 1 ≤ n / 4 ∧ (n / 4).sqrt ^ 2 = n / 4 then 2 else 0 := by split_ifs <;> ring
  rw [add_assoc (3 * _), hA, hB, hC]

private lemma coeff_oddRed_zmod_four_pos (n : ℕ) :
    (oddRedCount n : ZMod 4) =
      (if 1 ≤ n ∧ Nat.sqrt n ^ 2 = n then 3 * (-1 : ZMod 4) ^ n else 0) +
        (if 2 ∣ n ∧ 1 ≤ n / 2 ∧ Nat.sqrt (n / 2) ^ 2 = n / 2 then
          2 + (-1 : ZMod 4) * 3 * (-1 : ZMod 4) ^ (n / 2) else 0) +
        (if 4 ∣ n ∧ 1 ≤ n / 4 ∧ Nat.sqrt (n / 4) ^ 2 = n / 4 then 2 else 0) := by
  have h := congrArg (coeff n) oddRedSeries_zmod_four
  rw [coeff_oddRedSeries,
    show (3 : (ZMod 4)⟦X⟧) = C (3 : ZMod 4) from (map_ofNat C 3).symm,
    show (2 : (ZMod 4)⟦X⟧) = C (2 : ZMod 4) from (map_ofNat C 2).symm] at h
  rw [h, map_sub, map_sub, map_add, coeff_C_mul, coeff_C_mul, coeff_C_mul, coeff_C_mul,
    coeff_rescale, coeff_posSqSeries, coeff_expand_posSq, coeff_expand_rescale_posSq,
    coeff_expand_posSq]
  have hA : (3 : ZMod 4) * ((-1) ^ n * if 1 ≤ n ∧ n.sqrt ^ 2 = n then 1 else 0) =
      if 1 ≤ n ∧ n.sqrt ^ 2 = n then 3 * (-1 : ZMod 4) ^ n else 0 := by split_ifs <;> ring
  have hB : (2 : ZMod 4) * (if 2 ∣ n ∧ 1 ≤ n / 2 ∧ (n / 2).sqrt ^ 2 = n / 2 then 1 else 0) -
      3 * (if 2 ∣ n ∧ 1 ≤ n / 2 ∧ (n / 2).sqrt ^ 2 = n / 2 then (-1 : ZMod 4) ^ (n / 2) else 0) =
      if 2 ∣ n ∧ 1 ≤ n / 2 ∧ (n / 2).sqrt ^ 2 = n / 2 then
        2 + (-1 : ZMod 4) * 3 * (-1 : ZMod 4) ^ (n / 2) else 0 := by split_ifs <;> ring
  have hC : -(2 : ZMod 4) * (if 4 ∣ n ∧ 1 ≤ n / 4 ∧ (n / 4).sqrt ^ 2 = n / 4 then 1 else 0) =
      if 4 ∣ n ∧ 1 ≤ n / 4 ∧ (n / 4).sqrt ^ 2 = n / 4 then 2 else 0 := by
    split_ifs <;> decide
  calc _ = (3 : ZMod 4) * ((-1) ^ n * if 1 ≤ n ∧ n.sqrt ^ 2 = n then 1 else 0) +
        ((2 : ZMod 4) * (if 2 ∣ n ∧ 1 ≤ n / 2 ∧ (n / 2).sqrt ^ 2 = n / 2 then 1 else 0) -
          3 * (if 2 ∣ n ∧ 1 ≤ n / 2 ∧ (n / 2).sqrt ^ 2 = n / 2 then
            (-1 : ZMod 4) ^ (n / 2) else 0)) +
        (-(2 : ZMod 4) * (if 4 ∣ n ∧ 1 ≤ n / 4 ∧ (n / 4).sqrt ^ 2 = n / 4 then 1 else 0)) := by
          ring
    _ = _ := by rw [hA, hB, hC]

private lemma neg_one_pow_sq_zmod_four_even {x : ℕ} (hx : Even x) :
    (-1 : ZMod 4) ^ (x ^ 2) = 1 := by
  obtain ⟨k, rfl⟩ := hx; rw [show (k + k) ^ 2 = 2 * (2 * k ^ 2) by ring, pow_mul]; norm_num

private lemma neg_one_pow_sq_zmod_four_odd {x : ℕ} (hx : Odd x) :
    (-1 : ZMod 4) ^ (x ^ 2) = -1 := by
  obtain ⟨k, rfl⟩ := hx
  rw [show (2 * k + 1) ^ 2 = 2 * (2 * k ^ 2 + 2 * k) + 1 by ring, pow_succ, pow_mul]; norm_num

private lemma zmod_four_eval_sq {n : ℕ} {s : ZMod 4} (h : ∃ x : ℕ, 1 ≤ x ∧ n = x ^ 2) :
    (if 1 ≤ n ∧ Nat.sqrt n ^ 2 = n then 3 * (-1 : ZMod 4) ^ n else 0) +
      (if 2 ∣ n ∧ 1 ≤ n / 2 ∧ Nat.sqrt (n / 2) ^ 2 = n / 2 then
        2 + s * 3 * (-1 : ZMod 4) ^ (n / 2) else 0) +
      (if 4 ∣ n ∧ 1 ≤ n / 4 ∧ Nat.sqrt (n / 4) ^ 2 = n / 4 then 2 else 0) = 1 := by
  obtain ⟨x, hx, rfl⟩ := h
  have h1 : 1 ≤ x ^ 2 ∧ Nat.sqrt (x ^ 2) ^ 2 = x ^ 2 := pos_and_sqrt_sq_iff.mpr ⟨x, hx, rfl⟩
  have h2 : ¬ (2 ∣ x ^ 2 ∧ 1 ≤ x ^ 2 / 2 ∧ Nat.sqrt (x ^ 2 / 2) ^ 2 = x ^ 2 / 2) := by
    rw [two_dvd_and_pos_sq_iff]; rintro ⟨y, hy, heq⟩; exact sq_ne_two_mul_sq (by omega) heq
  rcases Nat.even_or_odd x with hev | hodd
  · have h4 := four_dvd_and_pos_sq_iff.mpr ⟨x, hx, hev, rfl⟩
    simp only [h1, h2, h4, ↓reduceIte, neg_one_pow_sq_zmod_four_even hev]; decide
  · have h4 : ¬ (4 ∣ x ^ 2 ∧ 1 ≤ x ^ 2 / 4 ∧ Nat.sqrt (x ^ 2 / 4) ^ 2 = x ^ 2 / 4) := by
      rw [four_dvd_and_pos_sq_iff]; rintro ⟨y, _, hy, heq⟩
      exact Nat.not_even_iff_odd.mpr hodd (Nat.pow_left_injective two_ne_zero heq ▸ hy)
    simp only [h1, h2, h4, ↓reduceIte, neg_one_pow_sq_zmod_four_odd hodd]; decide

private lemma zmod_four_eval_two_mul_sq {n x : ℕ} {s : ZMod 4} (hx : 1 ≤ x) (hn : n = 2 * x ^ 2) :
    (if 1 ≤ n ∧ Nat.sqrt n ^ 2 = n then 3 * (-1 : ZMod 4) ^ n else 0) +
      (if 2 ∣ n ∧ 1 ≤ n / 2 ∧ Nat.sqrt (n / 2) ^ 2 = n / 2 then
        2 + s * 3 * (-1 : ZMod 4) ^ (n / 2) else 0) +
      (if 4 ∣ n ∧ 1 ≤ n / 4 ∧ Nat.sqrt (n / 4) ^ 2 = n / 4 then 2 else 0) =
      2 + s * 3 * (-1 : ZMod 4) ^ (x ^ 2) := by
  subst hn
  have h1 : ¬ (1 ≤ 2 * x ^ 2 ∧ Nat.sqrt (2 * x ^ 2) ^ 2 = 2 * x ^ 2) := by
    rw [pos_and_sqrt_sq_iff]; rintro ⟨y, _, heq⟩; exact sq_ne_two_mul_sq (by omega) heq.symm
  have h2 := two_dvd_and_pos_sq_iff.mpr ⟨x, hx, rfl⟩
  have h4 : ¬ (4 ∣ 2 * x ^ 2 ∧ 1 ≤ (2 * x ^ 2) / 4 ∧
      Nat.sqrt ((2 * x ^ 2) / 4) ^ 2 = (2 * x ^ 2) / 4) := by
    rw [four_dvd_and_pos_sq_iff]; rintro ⟨y, _, _, heq⟩; exact sq_ne_two_mul_sq (by omega) heq.symm
  simp only [h1, h2, h4, and_self, ↓reduceIte, zero_add, add_zero]
  rw [Nat.mul_div_cancel_left _ two_pos]

private lemma zmod_four_eval_not {n : ℕ} {s : ZMod 4}
    (h1 : ∀ x : ℕ, 1 ≤ x → n ≠ x ^ 2) (h2 : ∀ x : ℕ, 1 ≤ x → n ≠ 2 * x ^ 2) :
    (if 1 ≤ n ∧ Nat.sqrt n ^ 2 = n then 3 * (-1 : ZMod 4) ^ n else 0) +
      (if 2 ∣ n ∧ 1 ≤ n / 2 ∧ Nat.sqrt (n / 2) ^ 2 = n / 2 then
        2 + s * 3 * (-1 : ZMod 4) ^ (n / 2) else 0) +
      (if 4 ∣ n ∧ 1 ≤ n / 4 ∧ Nat.sqrt (n / 4) ^ 2 = n / 4 then 2 else 0) = 0 := by
  have hn1 : ¬ (1 ≤ n ∧ Nat.sqrt n ^ 2 = n) := by
    rw [pos_and_sqrt_sq_iff]; rintro ⟨x, hx, heq⟩; exact h1 x hx heq
  have hn2 : ¬ (2 ∣ n ∧ 1 ≤ n / 2 ∧ Nat.sqrt (n / 2) ^ 2 = n / 2) := by
    rw [two_dvd_and_pos_sq_iff]; rintro ⟨x, hx, heq⟩; exact h2 x hx heq
  have hn4 : ¬ (4 ∣ n ∧ 1 ≤ n / 4 ∧ Nat.sqrt (n / 4) ^ 2 = n / 4) := by
    rw [four_dvd_and_pos_sq_iff]; rintro ⟨x, hx, _, heq⟩; exact h1 x hx heq
  simp only [hn1, hn2, hn4, ↓reduceIte, add_zero]

/-- Modulo-$4$ value of `evenRedCount` on positive squares: `F_0(x^2) ≡ 1 [MOD 4]`. -/
theorem evenRedCount_mod_four_of_sq {n : ℕ} (h : ∃ x : ℕ, 1 ≤ x ∧ n = x ^ 2) :
    evenRedCount n ≡ 1 [MOD 4] := by
  obtain ⟨x, hx, rfl⟩ := h
  rw [← ZMod.natCast_eq_natCast_iff, coeff_evenRed_zmod_four_pos (by nlinarith)]
  simpa using zmod_four_eval_sq (s := 1) ⟨x, hx, rfl⟩

/-- Modulo-$4$ value of `evenRedCount` on twice an odd square: `F_0(2 x^2) ≡ 3 [MOD 4]`. -/
theorem evenRedCount_mod_four_of_two_mul_odd_sq {n : ℕ}
    (h : ∃ x : ℕ, Odd x ∧ n = 2 * x ^ 2) : evenRedCount n ≡ 3 [MOD 4] := by
  obtain ⟨x, hodd, rfl⟩ := h
  have hx : 1 ≤ x := by obtain ⟨k, rfl⟩ := hodd; omega
  rw [← ZMod.natCast_eq_natCast_iff, coeff_evenRed_zmod_four_pos (by nlinarith)]
  have hev := zmod_four_eval_two_mul_sq (s := 1) hx rfl
  simp only [one_mul] at hev
  rw [hev, neg_one_pow_sq_zmod_four_odd hodd]; decide

/-- Modulo-$4$ value of `evenRedCount` on twice an even positive square:
`F_0(2 x^2) ≡ 1 [MOD 4]`. -/
theorem evenRedCount_mod_four_of_two_mul_even_sq {n : ℕ}
    (h : ∃ x : ℕ, 1 ≤ x ∧ Even x ∧ n = 2 * x ^ 2) : evenRedCount n ≡ 1 [MOD 4] := by
  obtain ⟨x, hx, hev, rfl⟩ := h
  rw [← ZMod.natCast_eq_natCast_iff, coeff_evenRed_zmod_four_pos (by nlinarith)]
  have hval := zmod_four_eval_two_mul_sq (s := 1) hx rfl
  simp only [one_mul] at hval
  rw [hval, neg_one_pow_sq_zmod_four_even hev]; decide

/-- Modulo-$4$ vanishing of `evenRedCount` off positive squares and doubled squares. -/
theorem evenRedCount_mod_four_of_not {n : ℕ} (hn : 1 ≤ n)
    (h1 : ∀ x : ℕ, 1 ≤ x → n ≠ x ^ 2) (h2 : ∀ x : ℕ, 1 ≤ x → n ≠ 2 * x ^ 2) :
    evenRedCount n ≡ 0 [MOD 4] := by
  rw [← ZMod.natCast_eq_natCast_iff, coeff_evenRed_zmod_four_pos hn]
  simpa using zmod_four_eval_not (s := 1) h1 h2

/-- Complete four-case modulo-$4$ characterization of `evenRedCount` ($F_0$) for $n \ge 1$. -/
theorem evenRedCount_mod_four {n : ℕ} (hn : 1 ≤ n)
    [Decidable (∃ x : ℕ, 1 ≤ x ∧ n = x ^ 2)]
    [Decidable (∃ x : ℕ, Odd x ∧ n = 2 * x ^ 2)]
    [Decidable (∃ x : ℕ, 1 ≤ x ∧ Even x ∧ n = 2 * x ^ 2)] :
    evenRedCount n ≡
      if ∃ x : ℕ, 1 ≤ x ∧ n = x ^ 2 then 1
      else if ∃ x : ℕ, Odd x ∧ n = 2 * x ^ 2 then 3
      else if ∃ x : ℕ, 1 ≤ x ∧ Even x ∧ n = 2 * x ^ 2 then 1
      else 0 [MOD 4] := by
  split_ifs with h1 h2 h3
  · exact evenRedCount_mod_four_of_sq h1
  · exact evenRedCount_mod_four_of_two_mul_odd_sq h2
  · exact evenRedCount_mod_four_of_two_mul_even_sq h3
  · refine evenRedCount_mod_four_of_not hn (fun x hx heq ↦ h1 ⟨x, hx, heq⟩) fun x hx heq ↦ ?_
    rcases Nat.even_or_odd x with hev | hodd
    · exact h3 ⟨x, hx, hev, heq⟩
    · exact h2 ⟨x, hodd, heq⟩

/-- Modulo-$4$ value of `oddRedCount` on positive squares: `F_1(x^2) ≡ 1 [MOD 4]`. -/
theorem oddRedCount_mod_four_of_sq {n : ℕ} (h : ∃ x : ℕ, 1 ≤ x ∧ n = x ^ 2) :
    oddRedCount n ≡ 1 [MOD 4] := by
  rw [← ZMod.natCast_eq_natCast_iff, coeff_oddRed_zmod_four_pos]
  simpa using zmod_four_eval_sq (s := -1) h

/-- Modulo-$4$ value of `oddRedCount` on twice an odd square: `F_1(2 x^2) ≡ 1 [MOD 4]`. -/
theorem oddRedCount_mod_four_of_two_mul_odd_sq {n : ℕ}
    (h : ∃ x : ℕ, Odd x ∧ n = 2 * x ^ 2) : oddRedCount n ≡ 1 [MOD 4] := by
  obtain ⟨x, hodd, rfl⟩ := h
  have hx : 1 ≤ x := by obtain ⟨k, rfl⟩ := hodd; omega
  rw [← ZMod.natCast_eq_natCast_iff, coeff_oddRed_zmod_four_pos,
    zmod_four_eval_two_mul_sq (s := -1) hx rfl, neg_one_pow_sq_zmod_four_odd hodd]
  decide

/-- Modulo-$4$ value of `oddRedCount` on twice an even positive square:
`F_1(2 x^2) ≡ 3 [MOD 4]`. -/
theorem oddRedCount_mod_four_of_two_mul_even_sq {n : ℕ}
    (h : ∃ x : ℕ, 1 ≤ x ∧ Even x ∧ n = 2 * x ^ 2) : oddRedCount n ≡ 3 [MOD 4] := by
  obtain ⟨x, hx, hev, rfl⟩ := h
  rw [← ZMod.natCast_eq_natCast_iff, coeff_oddRed_zmod_four_pos,
    zmod_four_eval_two_mul_sq (s := -1) hx rfl, neg_one_pow_sq_zmod_four_even hev]
  decide

/-- Modulo-$4$ vanishing of `oddRedCount` off positive squares and doubled squares. -/
theorem oddRedCount_mod_four_of_not {n : ℕ}
    (h1 : ∀ x : ℕ, 1 ≤ x → n ≠ x ^ 2) (h2 : ∀ x : ℕ, 1 ≤ x → n ≠ 2 * x ^ 2) :
    oddRedCount n ≡ 0 [MOD 4] := by
  rw [← ZMod.natCast_eq_natCast_iff, coeff_oddRed_zmod_four_pos]
  simpa using zmod_four_eval_not (s := -1) h1 h2

/-- For `n ≥ 1`, `evenRedCount n ≡ 0 [MOD 4]` if and only if `n` is neither a square nor twice a
square. -/
theorem evenRedCount_mod_four_iff_zero {n : ℕ} (hn : 1 ≤ n) :
    evenRedCount n ≡ 0 [MOD 4] ↔ ¬ ((∃ x : ℕ, n = x ^ 2) ∨ (∃ x : ℕ, n = 2 * x ^ 2)) :=
  ⟨fun h0 ↦ (evenRedCount_mod_two_iff_zero hn).mp (h0.of_dvd (by decide : 2 ∣ 4)),
   fun hnot ↦ evenRedCount_mod_four_of_not hn (fun x _ heq ↦ hnot (Or.inl ⟨x, heq⟩))
     (fun x _ heq ↦ hnot (Or.inr ⟨x, heq⟩))⟩

/-- For `n ≥ 1`, `oddRedCount n ≡ 0 [MOD 4]` if and only if `n` is neither a square nor twice a
square. -/
theorem oddRedCount_mod_four_iff_zero {n : ℕ} (hn : 1 ≤ n) :
    oddRedCount n ≡ 0 [MOD 4] ↔ ¬ ((∃ x : ℕ, n = x ^ 2) ∨ (∃ x : ℕ, n = 2 * x ^ 2)) :=
  ⟨fun h0 ↦ (oddRedCount_mod_two_iff_zero hn).mp (h0.of_dvd (by decide : 2 ∣ 4)),
   fun hnot ↦ oddRedCount_mod_four_of_not (fun x _ heq ↦ hnot (Or.inl ⟨x, heq⟩))
     (fun x _ heq ↦ hnot (Or.inr ⟨x, heq⟩))⟩

/-- Complete four-case modulo-$4$ characterization of `oddRedCount` ($F_1$) for $n \ge 1$. -/
theorem oddRedCount_mod_four {n : ℕ} (hn : 1 ≤ n)
    [Decidable (∃ x : ℕ, 1 ≤ x ∧ n = x ^ 2)]
    [Decidable (∃ x : ℕ, Odd x ∧ n = 2 * x ^ 2)]
    [Decidable (∃ x : ℕ, 1 ≤ x ∧ Even x ∧ n = 2 * x ^ 2)] :
    oddRedCount n ≡
      if ∃ x : ℕ, 1 ≤ x ∧ n = x ^ 2 then 1
      else if ∃ x : ℕ, Odd x ∧ n = 2 * x ^ 2 then 1
      else if ∃ x : ℕ, 1 ≤ x ∧ Even x ∧ n = 2 * x ^ 2 then 3
      else 0 [MOD 4] := by
  split_ifs with h1 h2 h3
  · exact oddRedCount_mod_four_of_sq h1
  · exact oddRedCount_mod_four_of_two_mul_odd_sq h2
  · exact oddRedCount_mod_four_of_two_mul_even_sq h3
  · refine (oddRedCount_mod_four_iff_zero hn).mpr ?_
    rintro (⟨x, rfl⟩ | ⟨x, rfl⟩)
    · exact h1 ⟨x, Nat.one_le_iff_ne_zero.mpr (by rintro rfl; simp at hn), rfl⟩
    · have hx : 1 ≤ x := Nat.one_le_iff_ne_zero.mpr (by rintro rfl; simp at hn)
      rcases Nat.even_or_odd x with hev | hodd
      · exact h3 ⟨x, hx, hev, rfl⟩
      · exact h2 ⟨x, hodd, rfl⟩

/-- For `i : Fin 2` and `n ≥ 1`, `twoColorParityCount i n ≡ 0 [MOD 4]` if and only if `n` is
neither a square nor twice a square. -/
theorem twoColorParityCount_mod_four_iff_zero (i : Fin 2) {n : ℕ} (hn : 1 ≤ n) :
    twoColorParityCount i n ≡ 0 [MOD 4] ↔
      ¬ ((∃ x : ℕ, n = x ^ 2) ∨ (∃ x : ℕ, n = 2 * x ^ 2)) := by
  fin_cases i
  · exact evenRedCount_mod_four_iff_zero hn
  · exact oddRedCount_mod_four_iff_zero hn

/-- Arithmetic-progression characterization of `evenRedCount` modulo $4$. -/
theorem forall_evenRedCount_mod_four_iff {M r : ℕ} (hM : 1 ≤ M) (hr : r < M) :
    (∀ n : ℕ, evenRedCount (M * n + r) ≡ 0 [MOD 4]) ↔ (r : ZMod M) ∉ quadDoubleResidues M :=
  forall_modEq_zero_iff_not_mem_quadDoubleResidues (fun _ hn ↦ evenRedCount_mod_four_iff_zero hn)
    hM hr

/-- Arithmetic-progression characterization of `oddRedCount` modulo $4$. -/
theorem forall_oddRedCount_mod_four_iff {M r : ℕ} (hM : 1 ≤ M) (hr : r < M) :
    (∀ n : ℕ, oddRedCount (M * n + r) ≡ 0 [MOD 4]) ↔ (r : ZMod M) ∉ quadDoubleResidues M :=
  forall_modEq_zero_iff_not_mem_quadDoubleResidues (fun _ hn ↦ oddRedCount_mod_four_iff_zero hn)
    hM hr

/-- Unified arithmetic-progression characterization of `twoColorParityCount i` modulo $4$. -/
theorem forall_twoColorParityCount_mod_four_iff (i : Fin 2) {M r : ℕ} (hM : 1 ≤ M) (hr : r < M) :
    (∀ n : ℕ, twoColorParityCount i (M * n + r) ≡ 0 [MOD 4]) ↔
      (r : ZMod M) ∉ quadDoubleResidues M :=
  forall_modEq_zero_iff_not_mem_quadDoubleResidues
    (fun _ hn ↦ twoColorParityCount_mod_four_iff_zero i hn) hM hr

/-! ### Explicit Modulo-4 Arithmetic-Progression Congruences and Odd Prime Powers -/

private lemma twoColorParityCount_mod_four_of_not_mem {M r : ℕ} (hM : 1 ≤ M) (hr : r < M)
    (h : ∀ x : Fin M, x.1 ^ 2 % M ≠ r % M ∧ (2 * x.1 ^ 2) % M ≠ r % M)
    (i : Fin 2) (n : ℕ) : twoColorParityCount i (M * n + r) ≡ 0 [MOD 4] :=
  ((forall_twoColorParityCount_mod_four_iff i hM hr).mpr
    ((not_mem_quadDoubleResidues_iff_forall_fin hM r).mpr h)) n

/-- Explicit modulo-$4$ congruence for `4 * n + 3`. -/
theorem twoColorParityCount_mod_four_four (i : Fin 2) (n : ℕ) :
    twoColorParityCount i (4 * n + 3) ≡ 0 [MOD 4] :=
  twoColorParityCount_mod_four_of_not_mem (by decide) (by decide) (by decide) i n

/-- Explicit modulo-$4$ congruence for `6 * n + 5`. -/
theorem twoColorParityCount_mod_four_six (i : Fin 2) (n : ℕ) :
    twoColorParityCount i (6 * n + 5) ≡ 0 [MOD 4] :=
  twoColorParityCount_mod_four_of_not_mem (by decide) (by decide) (by decide) i n

/-- Explicit modulo-$4$ congruences for `7 * n + r`, `r ∈ {3, 5, 6}`. -/
theorem twoColorParityCount_mod_four_seven (i : Fin 2) (n : ℕ) :
    twoColorParityCount i (7 * n + 3) ≡ 0 [MOD 4] ∧
      twoColorParityCount i (7 * n + 5) ≡ 0 [MOD 4] ∧
      twoColorParityCount i (7 * n + 6) ≡ 0 [MOD 4] :=
  ⟨twoColorParityCount_mod_four_of_not_mem (by decide) (by decide) (by decide) i n,
   twoColorParityCount_mod_four_of_not_mem (by decide) (by decide) (by decide) i n,
   twoColorParityCount_mod_four_of_not_mem (by decide) (by decide) (by decide) i n⟩

/-- Explicit modulo-$4$ congruences for `8 * n + r`, `r ∈ {3, 5, 6, 7}`. -/
theorem twoColorParityCount_mod_four_eight (i : Fin 2) (n : ℕ) :
    twoColorParityCount i (8 * n + 3) ≡ 0 [MOD 4] ∧
      twoColorParityCount i (8 * n + 5) ≡ 0 [MOD 4] ∧
      twoColorParityCount i (8 * n + 6) ≡ 0 [MOD 4] ∧
      twoColorParityCount i (8 * n + 7) ≡ 0 [MOD 4] :=
  ⟨twoColorParityCount_mod_four_of_not_mem (by decide) (by decide) (by decide) i n,
   twoColorParityCount_mod_four_of_not_mem (by decide) (by decide) (by decide) i n,
   twoColorParityCount_mod_four_of_not_mem (by decide) (by decide) (by decide) i n,
   twoColorParityCount_mod_four_of_not_mem (by decide) (by decide) (by decide) i n⟩

/-- Explicit modulo-$4$ congruences for `9 * n + r`, `r ∈ {3, 6}`. -/
theorem twoColorParityCount_mod_four_nine (i : Fin 2) (n : ℕ) :
    twoColorParityCount i (9 * n + 3) ≡ 0 [MOD 4] ∧
      twoColorParityCount i (9 * n + 6) ≡ 0 [MOD 4] :=
  ⟨twoColorParityCount_mod_four_of_not_mem (by decide) (by decide) (by decide) i n,
   twoColorParityCount_mod_four_of_not_mem (by decide) (by decide) (by decide) i n⟩

/-- Explicit modulo-$4$ congruences for `10 * n + r`, `r ∈ {3, 7}`. -/
theorem twoColorParityCount_mod_four_ten (i : Fin 2) (n : ℕ) :
    twoColorParityCount i (10 * n + 3) ≡ 0 [MOD 4] ∧
      twoColorParityCount i (10 * n + 7) ≡ 0 [MOD 4] :=
  ⟨twoColorParityCount_mod_four_of_not_mem (by decide) (by decide) (by decide) i n,
   twoColorParityCount_mod_four_of_not_mem (by decide) (by decide) (by decide) i n⟩

/-- Explicit modulo-$4$ congruences for `12 * n + r`, `r ∈ {3, 5, 7, 10, 11}`. -/
theorem twoColorParityCount_mod_four_twelve (i : Fin 2) (n : ℕ) :
    twoColorParityCount i (12 * n + 3) ≡ 0 [MOD 4] ∧
      twoColorParityCount i (12 * n + 5) ≡ 0 [MOD 4] ∧
      twoColorParityCount i (12 * n + 7) ≡ 0 [MOD 4] ∧
      twoColorParityCount i (12 * n + 10) ≡ 0 [MOD 4] ∧
      twoColorParityCount i (12 * n + 11) ≡ 0 [MOD 4] :=
  ⟨twoColorParityCount_mod_four_of_not_mem (by decide) (by decide) (by decide) i n,
   twoColorParityCount_mod_four_of_not_mem (by decide) (by decide) (by decide) i n,
   twoColorParityCount_mod_four_of_not_mem (by decide) (by decide) (by decide) i n,
   twoColorParityCount_mod_four_of_not_mem (by decide) (by decide) (by decide) i n,
   twoColorParityCount_mod_four_of_not_mem (by decide) (by decide) (by decide) i n⟩

/-- Explicit modulo-$4$ congruences for `14 * n + r`, `r ∈ {3, 5, 6, 10, 12, 13}`. -/
theorem twoColorParityCount_mod_four_fourteen (i : Fin 2) (n : ℕ) :
    twoColorParityCount i (14 * n + 3) ≡ 0 [MOD 4] ∧
      twoColorParityCount i (14 * n + 5) ≡ 0 [MOD 4] ∧
      twoColorParityCount i (14 * n + 6) ≡ 0 [MOD 4] ∧
      twoColorParityCount i (14 * n + 10) ≡ 0 [MOD 4] ∧
      twoColorParityCount i (14 * n + 12) ≡ 0 [MOD 4] ∧
      twoColorParityCount i (14 * n + 13) ≡ 0 [MOD 4] :=
  ⟨twoColorParityCount_mod_four_of_not_mem (by decide) (by decide) (by decide) i n,
   twoColorParityCount_mod_four_of_not_mem (by decide) (by decide) (by decide) i n,
   twoColorParityCount_mod_four_of_not_mem (by decide) (by decide) (by decide) i n,
   twoColorParityCount_mod_four_of_not_mem (by decide) (by decide) (by decide) i n,
   twoColorParityCount_mod_four_of_not_mem (by decide) (by decide) (by decide) i n,
   twoColorParityCount_mod_four_of_not_mem (by decide) (by decide) (by decide) i n⟩

/-- Explicit modulo-$4$ congruences for `15 * n + r`, `r ∈ {7, 11, 13, 14}`. -/
theorem twoColorParityCount_mod_four_fifteen (i : Fin 2) (n : ℕ) :
    twoColorParityCount i (15 * n + 7) ≡ 0 [MOD 4] ∧
      twoColorParityCount i (15 * n + 11) ≡ 0 [MOD 4] ∧
      twoColorParityCount i (15 * n + 13) ≡ 0 [MOD 4] ∧
      twoColorParityCount i (15 * n + 14) ≡ 0 [MOD 4] :=
  ⟨twoColorParityCount_mod_four_of_not_mem (by decide) (by decide) (by decide) i n,
   twoColorParityCount_mod_four_of_not_mem (by decide) (by decide) (by decide) i n,
   twoColorParityCount_mod_four_of_not_mem (by decide) (by decide) (by decide) i n,
   twoColorParityCount_mod_four_of_not_mem (by decide) (by decide) (by decide) i n⟩

/-- For any odd prime `p`, integers `α s : ℕ`, and `B ≥ 1` with `¬ p ∣ B`,
`evenRedCount (2 ^ α * p ^ (2 * s + 1) * B) ≡ 0 [MOD 4]`. -/
theorem evenRedCount_odd_prime_pow_mod_four {p α s B : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hB : 1 ≤ B) (hdvd : ¬ p ∣ B) :
    evenRedCount (2 ^ α * p ^ (2 * s + 1) * B) ≡ 0 [MOD 4] := by
  obtain ⟨hpos, hnot⟩ := not_sq_or_two_mul_sq_of_odd_prime_pow hp hp2 hB hdvd
  exact (evenRedCount_mod_four_iff_zero hpos).mpr hnot

/-- For any odd prime `p`, integers `α s : ℕ`, and `B ≥ 1` with `¬ p ∣ B`,
`oddRedCount (2 ^ α * p ^ (2 * s + 1) * B) ≡ 0 [MOD 4]`. -/
theorem oddRedCount_odd_prime_pow_mod_four {p α s B : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hB : 1 ≤ B) (hdvd : ¬ p ∣ B) :
    oddRedCount (2 ^ α * p ^ (2 * s + 1) * B) ≡ 0 [MOD 4] := by
  obtain ⟨hpos, hnot⟩ := not_sq_or_two_mul_sq_of_odd_prime_pow hp hp2 hB hdvd
  exact (oddRedCount_mod_four_iff_zero hpos).mpr hnot

/-- Unified odd-prime-power vanishing modulo $4$ for `twoColorParityCount i`. -/
theorem twoColorParityCount_odd_prime_pow_mod_four (i : Fin 2) {p α s B : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (hB : 1 ≤ B) (hdvd : ¬ p ∣ B) :
    twoColorParityCount i (2 ^ α * p ^ (2 * s + 1) * B) ≡ 0 [MOD 4] := by
  fin_cases i
  · exact evenRedCount_odd_prime_pow_mod_four hp hp2 hB hdvd
  · exact oddRedCount_odd_prime_pow_mod_four hp hp2 hB hdvd

end Papers.arxiv_2607_07079
