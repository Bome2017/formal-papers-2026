module

/- Source paper attribution (adapted work):
   Adapted from: Lucas Colucci, Mathuzalem Ferreira de Lima, and Kaique Matias de Andrade Roberto,
   "Marshall Quotients of the Rings $\mathbb Z/n\mathbb Z$", arXiv:2608.22435 (2026-08-23),
   https://arxiv.org/abs/2608.22435.
   Copyright (c) 2026 Lucas Colucci, Mathuzalem Ferreira de Lima, and Kaique Matias de Andrade
   Roberto, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legal code:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors or licensors is implied.
   See README.md.
-/

public import Papers.arxiv_2608_22435.Basic

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Units

/-!
# Hyperbolic Marshall Quotients `M(n)`

This module classifies when the Marshall quotient `M(n) =
Papers.arxiv_2608_22435.MarshallQuotient n` is hyperbolic (`1 - 1 = Set.univ`), covering prime
moduli (`p ≥ 7`), prime-power moduli (`p ^ α` for `p ≥ 7` and `α ≥ 1`), and general positive
moduli `n` (`Nat.Coprime n 30`, i.e., none of `2, 3, 5` divides `n`).

## Main declarations

- `Papers.arxiv_2608_22435.MarshallQuotient.isHyperbolic_prime_iff`: `M(p)` is hyperbolic iff
  `7 ≤ p` for prime `p`.
- `Papers.arxiv_2608_22435.MarshallQuotient.isHyperbolic_prime_pow`: `M(p ^ α)` is hyperbolic for
  prime `p ≥ 7` and `α ≥ 1`.
- `Papers.arxiv_2608_22435.MarshallQuotient.isHyperbolic_iff`,
  `Papers.arxiv_2608_22435.MarshallQuotient.isHyperbolic_iff_not_dvd`: for `n ≠ 0`, `M(n)` is
  hyperbolic iff `Nat.Coprime n 30`, equivalently `¬ 2 ∣ n`, `¬ 3 ∣ n`, and `¬ 5 ∣ n`.

## Source correspondence

- Source paper: `new-version.tex` (`arXiv:2608.22435`):
  - `\label{lem:prime-hyp}`: `Papers.arxiv_2608_22435.MarshallQuotient.isHyperbolic_prime_iff`.
  - `\label{lem:prime-power-hyp}`:
    `Papers.arxiv_2608_22435.MarshallQuotient.isHyperbolic_prime_pow`.
  - `\label{teo:hyperbolic}`: `Papers.arxiv_2608_22435.MarshallQuotient.isHyperbolic_iff`,
    `Papers.arxiv_2608_22435.MarshallQuotient.isHyperbolic_iff_not_dvd`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_22435
namespace MarshallQuotient

private lemma sq_sub_sq_two_inv_mul {R : Type*} [CommRing R] {t u v : R} (ht : t * 2 = 1) :
    (t * (u + v)) ^ 2 - (t * (u - v)) ^ 2 = u * v := by
  calc (t * (u + v)) ^ 2 - (t * (u - v)) ^ 2
      = (t * 2) ^ 2 * (u * v) := by ring
    _ = u * v := by rw [ht, one_pow, one_mul]

private lemma not_exists_unit_sq_sub_sq_small (p : ℕ) (hp : p = 2 ∨ p = 3 ∨ p = 5) :
    ¬ ∃ u v w : (ZMod p)ˣ,
      (w : ZMod p) ^ 2 = (u : ZMod p) ^ 2 - (v : ZMod p) ^ 2 := by
  rintro ⟨u, v, w, h⟩
  have hne : ∀ {m : ℕ} (x : (ZMod m)ˣ), (0 : ZMod m) ≠ 1 → (x : ZMod m) ≠ 0 :=
    fun x h01 hx ↦ h01 (by simpa [hx] using x.val_inv)
  rcases hp with rfl | rfl | rfl
  · have h01 : (0 : ZMod 2) ≠ 1 := by decide
    exact (by decide : ∀ a b c : ZMod 2,
      c ^ 2 = a ^ 2 - b ^ 2 → a ≠ 0 → b ≠ 0 → c ≠ 0 → False)
      u v w h (hne u h01) (hne v h01) (hne w h01)
  · have h01 : (0 : ZMod 3) ≠ 1 := by decide
    exact (by decide : ∀ a b c : ZMod 3,
      c ^ 2 = a ^ 2 - b ^ 2 → a ≠ 0 → b ≠ 0 → c ≠ 0 → False)
      u v w h (hne u h01) (hne v h01) (hne w h01)
  · have h01 : (0 : ZMod 5) ≠ 1 := by decide
    exact (by decide : ∀ a b c : ZMod 5,
      c ^ 2 = a ^ 2 - b ^ 2 → a ≠ 0 → b ≠ 0 → c ≠ 0 → False)
      u v w h (hne u h01) (hne v h01) (hne w h01)

private lemma not_isHyperbolic_of_dvd_small {p n : ℕ}
    (hp : p = 2 ∨ p = 3 ∨ p = 5) (hdvd : p ∣ n) :
    ¬ Multiring.IsHyperbolic (MarshallQuotient n) := by
  intro hhyp
  have h1 : (1 : MarshallQuotient n) ∈ HyperAdd.hadd (1 : MarshallQuotient n) (-1) :=
    Multiring.isHyperbolic_iff.mp hhyp 1
  rw [← mk_one n, neg_mk n 1, mem_hadd_mk_iff] at h1
  obtain ⟨u, v, w, heq⟩ := h1
  apply not_exists_unit_sq_sub_sq_small p hp
  refine ⟨ZMod.unitsMap hdvd u, ZMod.unitsMap hdvd v, ZMod.unitsMap hdvd w, ?_⟩
  have hcast := congrArg (ZMod.castHom hdvd (ZMod p)) heq
  simp only [map_pow, map_add, map_neg, one_mul, neg_mul] at hcast
  simpa only [ZMod.unitsMap_val, ZMod.castHom_apply, sub_eq_add_neg] using hcast

private lemma prime_lt_seven_cases {p : ℕ} (hp : Nat.Prime p) (hlt : p < 7) :
    p = 2 ∨ p = 3 ∨ p = 5 := by
  match p with
  | 2 => exact .inl rfl
  | 3 => exact .inr (.inl rfl)
  | 5 => exact .inr (.inr rfl)
  | 4 | 6 => exact absurd hp (by decide)
  | 0 | 1 => exact absurd hp.two_le (by omega)
  | _ + 7 => omega

private lemma card_sq_eq_le_two {p : ℕ} [Fact p.Prime] (c : ZMod p) :
    (Finset.univ.filter fun r : ZMod p ↦ r ^ 2 = c).card ≤ 2 := by
  classical
  by_cases hc : ∃ r₀ : ZMod p, r₀ ^ 2 = c
  · obtain ⟨r₀, rfl⟩ := hc
    have hsub : (Finset.univ.filter fun r : ZMod p ↦ r ^ 2 = r₀ ^ 2) ⊆ {r₀, -r₀} := by
      intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, sq_eq_sq_iff_eq_or_eq_neg] at hr
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hr
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  · push Not at hc
    rw [Finset.filter_eq_empty_iff.mpr fun r _ ↦ hc r, Finset.card_empty]
    exact Nat.zero_le 2

private lemma exists_unit_sq_ne_prime_aux {p : ℕ} [Fact p.Prime] (hp7 : 7 ≤ p) (x : ZMod p) :
    ∃ r : (ZMod p)ˣ, (r : ZMod p) ^ 2 ≠ x ∧ (r : ZMod p) ^ 2 ≠ -x := by
  classical
  let s₀ : Finset (ZMod p) := {0}
  let s₁ := Finset.univ.filter fun r : ZMod p ↦ r ^ 2 = x
  let s₂ := Finset.univ.filter fun r : ZMod p ↦ r ^ 2 = -x
  let bad := s₀ ∪ (s₁ ∪ s₂)
  have hcard : bad.card ≤ 5 := by
    calc bad.card
        ≤ s₀.card + (s₁ ∪ s₂).card := Finset.card_union_le _ _
      _ ≤ s₀.card + (s₁.card + s₂.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ ≤ 1 + (2 + 2) := Nat.add_le_add (by simp [s₀])
          (Nat.add_le_add (card_sq_eq_le_two x) (card_sq_eq_le_two (-x)))
      _ = 5 := rfl
  have hlt : bad.card < (Finset.univ : Finset (ZMod p)).card := by
    rw [Finset.card_univ, ZMod.card]
    omega
  obtain ⟨r, -, hr⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hr0 : r ≠ 0 := fun h ↦ hr (by simp [bad, s₀, h])
  have hr1 : r ^ 2 ≠ x := fun h ↦ hr (by simp [bad, s₁, h])
  have hr2 : r ^ 2 ≠ -x := fun h ↦ hr (by simp [bad, s₂, h])
  exact ⟨(Ne.isUnit hr0).unit, hr1, hr2⟩

private lemma exists_unit_sq_ne_prime {p : ℕ} (hp : Nat.Prime p) (hp7 : 7 ≤ p) (x : ZMod p) :
    ∃ r : (ZMod p)ˣ, (r : ZMod p) ^ 2 ≠ x ∧ (r : ZMod p) ^ 2 ≠ -x :=
  have : Fact p.Prime := ⟨hp⟩
  exists_unit_sq_ne_prime_aux hp7 x

private lemma mk_mem_hadd_one_neg_one_of_sq_sub_sq {n : ℕ} {x : ZMod n}
    (a b : (ZMod n)ˣ) (hab : (a : ZMod n) ^ 2 - (b : ZMod n) ^ 2 = x) :
    mk n x ∈ HyperAdd.hadd (1 : MarshallQuotient n) (-1) := by
  rw [← mk_one n, neg_mk n 1, mem_hadd_mk_iff]
  refine ⟨a, b, 1, ?_⟩
  simp only [Units.val_one, one_pow, mul_one, one_mul, neg_mul]
  rw [← sub_eq_add_neg, hab]

/-- For a prime `p`, the Marshall quotient `MarshallQuotient p` is hyperbolic if and only if
`7 ≤ p`. -/
theorem isHyperbolic_prime_iff {p : ℕ} (hp : Nat.Prime p) :
    Multiring.IsHyperbolic (MarshallQuotient p) ↔ 7 ≤ p := by
  constructor
  · intro hhyp
    by_contra! hlt
    exact not_isHyperbolic_of_dvd_small (prime_lt_seven_cases hp hlt) (dvd_refl p) hhyp
  · intro hp7
    have : Fact p.Prime := ⟨hp⟩
    rw [Multiring.isHyperbolic_iff]
    refine MarshallQuotient.ind fun x ↦ ?_
    by_cases hx0 : x = 0
    · subst hx0
      exact mk_mem_hadd_one_neg_one_of_sq_sub_sq 1 1 (by simp)
    · obtain ⟨r, hr1, hr2⟩ := exists_unit_sq_ne_prime hp hp7 x
      have h2 : (2 : ZMod p) ≠ 0 := by
        intro h
        have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
        exact absurd (Nat.le_of_dvd (by decide) hdvd) (by omega)
      have hr0 : (r : ZMod p) ≠ 0 := Units.ne_zero r
      let a : ZMod p := (2 : ZMod p)⁻¹ * ((r : ZMod p) + x * (r : ZMod p)⁻¹)
      let b : ZMod p := (2 : ZMod p)⁻¹ * ((r : ZMod p) - x * (r : ZMod p)⁻¹)
      have ha0 : a ≠ 0 := by
        intro ha
        have hsum : (r : ZMod p) + x * (r : ZMod p)⁻¹ = 0 :=
          (mul_eq_zero.mp ha).resolve_left (inv_ne_zero h2)
        have hmul := congrArg (· * (r : ZMod p)) hsum
        rw [add_mul, mul_assoc, inv_mul_cancel₀ hr0, mul_one, zero_mul, ← sq] at hmul
        exact hr2 (eq_neg_of_add_eq_zero_left hmul)
      have hb0 : b ≠ 0 := by
        intro hb
        have hdiff : (r : ZMod p) - x * (r : ZMod p)⁻¹ = 0 :=
          (mul_eq_zero.mp hb).resolve_left (inv_ne_zero h2)
        have hmul := congrArg (· * (r : ZMod p)) hdiff
        rw [sub_mul, mul_assoc, inv_mul_cancel₀ hr0, mul_one, zero_mul, ← sq] at hmul
        exact hr1 (sub_eq_zero.mp hmul)
      refine mk_mem_hadd_one_neg_one_of_sq_sub_sq ha0.isUnit.unit hb0.isUnit.unit ?_
      simp only [IsUnit.unit_spec]
      dsimp only [a, b]
      rw [sq_sub_sq_two_inv_mul (inv_mul_cancel₀ h2), mul_left_comm, mul_inv_cancel₀ hr0, mul_one]

private lemma two_unit_zmod_prime_pow {p α : ℕ} (hp : Nat.Prime p) (hp7 : 7 ≤ p) :
    ∃ u : (ZMod (p ^ α))ˣ, (u : ZMod (p ^ α)) = 2 := by
  have h2p : Nat.Coprime 2 p :=
    (hp.coprime_iff_not_dvd.mpr fun h ↦
      by have := Nat.le_of_dvd (by decide) h; omega).symm
  exact ⟨ZMod.unitOfCoprime 2 (h2p.pow_right α), by simp⟩

private lemma isUnit_zmod_prime_pow_iff {p α : ℕ} (hp : Nat.Prime p) (hα : 1 ≤ α)
    (y : ZMod (p ^ α)) :
    IsUnit y ↔ ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) y ≠ 0 := by
  have : NeZero (p ^ α) := ⟨pow_ne_zero α hp.ne_zero⟩
  conv_lhs => rw [← ZMod.natCast_zmod_val y]
  conv_rhs => rw [← ZMod.natCast_zmod_val y]
  rw [ZMod.isUnit_iff_coprime, Nat.coprime_pow_right_iff (by omega : 0 < α), Nat.coprime_comm,
    hp.coprime_iff_not_dvd, ne_eq, not_iff_not, map_natCast, ZMod.natCast_eq_zero_iff]

/-- For every prime `p ≥ 7` and exponent `α ≥ 1`, the Marshall quotient `MarshallQuotient (p ^ α)`
is hyperbolic. -/
theorem isHyperbolic_prime_pow {p α : ℕ} (hp : Nat.Prime p) (hp7 : 7 ≤ p) (hα : 1 ≤ α) :
    Multiring.IsHyperbolic (MarshallQuotient (p ^ α)) := by
  rw [Multiring.isHyperbolic_iff]
  refine MarshallQuotient.ind fun x ↦ ?_
  have : NeZero (p ^ α) := ⟨pow_ne_zero α hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  have hp_dvd : p ∣ p ^ α := dvd_pow_self p (by omega)
  let φ : ZMod (p ^ α) →+* ZMod p := ZMod.castHom hp_dvd (ZMod p)
  obtain ⟨twoU, htwoU⟩ := two_unit_zmod_prime_pow (α := α) hp hp7
  have htwo_inv : ((twoU⁻¹ : (ZMod (p ^ α))ˣ) : ZMod (p ^ α)) * 2 = 1 := by
    rw [← htwoU, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  by_cases hx : IsUnit x
  · obtain ⟨r₀, hr1, hr2⟩ := exists_unit_sq_ne_prime hp hp7 (φ x)
    obtain ⟨r, hr⟩ := ZMod.unitsMap_surjective hp_dvd r₀
    have hφr : φ (r : ZMod (p ^ α)) = r₀ := congrArg Units.val hr
    have hφr_inv : φ ((r⁻¹ : (ZMod (p ^ α))ˣ) : ZMod (p ^ α)) * φ (r : ZMod (p ^ α)) = 1 := by
      rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
    let a : ZMod (p ^ α) :=
      ((twoU⁻¹ : (ZMod (p ^ α))ˣ) : ZMod (p ^ α)) *
        ((r : ZMod (p ^ α)) + x * ((r⁻¹ : (ZMod (p ^ α))ˣ) : ZMod (p ^ α)))
    let b : ZMod (p ^ α) :=
      ((twoU⁻¹ : (ZMod (p ^ α))ˣ) : ZMod (p ^ α)) *
        ((r : ZMod (p ^ α)) - x * ((r⁻¹ : (ZMod (p ^ α))ˣ) : ZMod (p ^ α)))
    have hφtwo : φ ((twoU⁻¹ : (ZMod (p ^ α))ˣ) : ZMod (p ^ α)) ≠ 0 := by
      intro h0
      have h1 := congrArg φ htwo_inv
      simp only [map_mul, map_one, h0, zero_mul] at h1
      exact one_ne_zero h1.symm
    have ha_unit : IsUnit a := by
      rw [isUnit_zmod_prime_pow_iff hp hα]
      intro ha0
      have ha1 : φ (r : ZMod (p ^ α)) + φ x * φ ((r⁻¹ : (ZMod (p ^ α))ˣ) : ZMod (p ^ α)) = 0 := by
        have hmul : φ ((twoU⁻¹ : (ZMod (p ^ α))ˣ) : ZMod (p ^ α)) *
            (φ (r : ZMod (p ^ α)) + φ x * φ ((r⁻¹ : (ZMod (p ^ α))ˣ) : ZMod (p ^ α))) = 0 := by
          simpa only [a, map_mul, map_add] using ha0
        exact (mul_eq_zero.mp hmul).resolve_left hφtwo
      have hsq : (r₀ : ZMod p) ^ 2 = -φ x := by
        have hmulr := congrArg (· * φ (r : ZMod (p ^ α))) ha1
        rw [add_mul, mul_assoc, hφr_inv, mul_one, zero_mul, hφr, ← sq] at hmulr
        exact eq_neg_of_add_eq_zero_left hmulr
      exact hr2 hsq
    have hb_unit : IsUnit b := by
      rw [isUnit_zmod_prime_pow_iff hp hα]
      intro hb0
      have hb1 : φ (r : ZMod (p ^ α)) - φ x * φ ((r⁻¹ : (ZMod (p ^ α))ˣ) : ZMod (p ^ α)) = 0 := by
        have hmul : φ ((twoU⁻¹ : (ZMod (p ^ α))ˣ) : ZMod (p ^ α)) *
            (φ (r : ZMod (p ^ α)) - φ x * φ ((r⁻¹ : (ZMod (p ^ α))ˣ) : ZMod (p ^ α))) = 0 := by
          simpa only [b, map_mul, map_sub] using hb0
        exact (mul_eq_zero.mp hmul).resolve_left hφtwo
      have hsq : (r₀ : ZMod p) ^ 2 = φ x := by
        have hmulr := congrArg (· * φ (r : ZMod (p ^ α))) hb1
        rw [sub_mul, mul_assoc, hφr_inv, mul_one, zero_mul, hφr, ← sq] at hmulr
        exact sub_eq_zero.mp hmulr
      exact hr1 hsq
    refine mk_mem_hadd_one_neg_one_of_sq_sub_sq ha_unit.unit hb_unit.unit ?_
    simp only [IsUnit.unit_spec]
    dsimp only [a, b]
    rw [sq_sub_sq_two_inv_mul htwo_inv, mul_left_comm, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, mul_one]
  · obtain ⟨d, -, u, hu, rfl⟩ := ZMod.eq_unit_mul_divisor x
    have hd_nonunit : ¬ IsUnit (d : ZMod (p ^ α)) := fun hd ↦ hx (hu.mul hd)
    have hφd : φ (d : ZMod (p ^ α)) = 0 := by
      by_contra hne
      exact hd_nonunit ((isUnit_zmod_prime_pow_iff hp hα (d : ZMod (p ^ α))).mpr hne)
    let a : ZMod (p ^ α) :=
      ((twoU⁻¹ : (ZMod (p ^ α))ˣ) : ZMod (p ^ α)) * (u + (d : ZMod (p ^ α)))
    let b : ZMod (p ^ α) :=
      ((twoU⁻¹ : (ZMod (p ^ α))ˣ) : ZMod (p ^ α)) * (u - (d : ZMod (p ^ α)))
    have hunit_cast : ∀ {z : ZMod (p ^ α)}, IsUnit z → φ z ≠ 0 := fun hz ↦ (hz.map φ).ne_zero
    have ha_unit : IsUnit a := by
      rw [isUnit_zmod_prime_pow_iff hp hα]
      have hφa : φ a = φ ((twoU⁻¹ : (ZMod (p ^ α))ˣ) : ZMod (p ^ α)) * φ u := by
        simp only [a, map_mul, map_add, hφd, add_zero]
      rw [hφa]
      exact mul_ne_zero (hunit_cast twoU⁻¹.isUnit) (hunit_cast hu)
    have hb_unit : IsUnit b := by
      rw [isUnit_zmod_prime_pow_iff hp hα]
      have hφb : φ b = φ ((twoU⁻¹ : (ZMod (p ^ α))ˣ) : ZMod (p ^ α)) * φ u := by
        simp only [b, map_mul, map_sub, hφd, sub_zero]
      rw [hφb]
      exact mul_ne_zero (hunit_cast twoU⁻¹.isUnit) (hunit_cast hu)
    refine mk_mem_hadd_one_neg_one_of_sq_sub_sq ha_unit.unit hb_unit.unit ?_
    simp only [IsUnit.unit_spec]
    dsimp only [a, b]
    rw [sq_sub_sq_two_inv_mul htwo_inv]

private lemma coprime_30_iff_not_dvd {n : ℕ} :
    Nat.Coprime n 30 ↔ ¬ 2 ∣ n ∧ ¬ 3 ∣ n ∧ ¬ 5 ∣ n := by
  constructor
  · intro hcop
    refine ⟨?_, ?_, ?_⟩
    · intro h2; exact Nat.Prime.not_dvd_one Nat.prime_two (hcop ▸ Nat.dvd_gcd h2 (by decide))
    · intro h3; exact Nat.Prime.not_dvd_one Nat.prime_three (hcop ▸ Nat.dvd_gcd h3 (by decide))
    · intro h5; exact Nat.Prime.not_dvd_one Nat.prime_five (hcop ▸ Nat.dvd_gcd h5 (by decide))
  · rintro ⟨h2, h3, h5⟩
    have c2 : Nat.Coprime n 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr h2).symm
    have c3 : Nat.Coprime n 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm
    have c5 : Nat.Coprime n 5 := (Nat.prime_five.coprime_iff_not_dvd.mpr h5).symm
    exact c2.mul_right (c3.mul_right c5)

/-- For `n ≠ 0`, the Marshall quotient `MarshallQuotient n` is hyperbolic if and only if
`Nat.Coprime n 30`. -/
theorem isHyperbolic_iff (n : ℕ) [NeZero n] :
    Multiring.IsHyperbolic (MarshallQuotient n) ↔ Nat.Coprime n 30 := by
  constructor
  · intro hhyp
    rw [coprime_30_iff_not_dvd]
    refine ⟨?_, ?_, ?_⟩
    · intro h2; exact not_isHyperbolic_of_dvd_small (.inl rfl) h2 hhyp
    · intro h3; exact not_isHyperbolic_of_dvd_small (.inr (.inl rfl)) h3 hhyp
    · intro h5; exact not_isHyperbolic_of_dvd_small (.inr (.inr rfl)) h5 hhyp
  · intro hcop
    rw [(crtPiEquiv n).isHyperbolic_iff (crtPiEquiv_one n), Multiring.isHyperbolic_pi_iff]
    rintro ⟨p, hp_mem⟩
    have hp : Nat.Prime p := Nat.prime_of_mem_primeFactors hp_mem
    have hpdvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp_mem
    have hα : 1 ≤ n.factorization p := hp.factorization_pos_of_dvd (NeZero.ne n) hpdvd
    have hp7 : 7 ≤ p := by
      by_contra! hlt
      rw [coprime_30_iff_not_dvd] at hcop
      rcases prime_lt_seven_cases hp hlt with rfl | rfl | rfl
      · exact hcop.1 hpdvd
      · exact hcop.2.1 hpdvd
      · exact hcop.2.2 hpdvd
    exact isHyperbolic_prime_pow hp hp7 hα

/-- For `n ≠ 0`, the Marshall quotient `MarshallQuotient n` is hyperbolic if and only if none of
`2`, `3`, and `5` divides `n`. -/
theorem isHyperbolic_iff_not_dvd (n : ℕ) [NeZero n] :
    Multiring.IsHyperbolic (MarshallQuotient n) ↔ ¬ 2 ∣ n ∧ ¬ 3 ∣ n ∧ ¬ 5 ∣ n :=
  (isHyperbolic_iff n).trans coprime_30_iff_not_dvd

end MarshallQuotient
end Papers.arxiv_2608_22435

end
