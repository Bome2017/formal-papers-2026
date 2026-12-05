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

import Mathlib.RingTheory.ZMod.UnitsCyclic

/-!
# Odd Prime Powers, Odd Primes, and Triviality of `M(n)`

This module classifies the Marshall quotients `M(p ^ α) =
Papers.arxiv_2608_22435.MarshallQuotient (p ^ α)` for odd prime powers `p ^ α` (`α ≥ 1`) and odd
primes `p`, and characterizes the moduli `n` for which the Marshall quotient `M(n)` reduces to the
ordinary discrete ring `ZMod n`.

## Main declarations

- `Papers.arxiv_2608_22435.MarshallQuotient.oddPrimePow_exists_nonSquare`: existence of a unit
  modulo `p ^ α` whose reduction modulo `p` is a nonsquare (`p` odd prime, `α ≥ 1`).
- `Papers.arxiv_2608_22435.MarshallQuotient.oddPrimePowRep`,
  `Papers.arxiv_2608_22435.MarshallQuotient.oddPrimePowRep_def`,
  `Papers.arxiv_2608_22435.MarshallQuotient.oddPrimePowRep_none`,
  `Papers.arxiv_2608_22435.MarshallQuotient.oddPrimePowRep_some_false`,
  `Papers.arxiv_2608_22435.MarshallQuotient.oddPrimePowRep_some_true`,
  `Papers.arxiv_2608_22435.MarshallQuotient.oddPrimePowRep_injective`,
  `Papers.arxiv_2608_22435.MarshallQuotient.oddPrimePowRep_surjective`,
  `Papers.arxiv_2608_22435.MarshallQuotient.oddPrimePowRep_bijective`,
  `Papers.arxiv_2608_22435.MarshallQuotient.oddPrimePow_zero_ne_mk_pow`,
  `Papers.arxiv_2608_22435.MarshallQuotient.oddPrimePow_zero_ne_mk_pow_mul`,
  `Papers.arxiv_2608_22435.MarshallQuotient.oddPrimePow_mk_pow_ne_mk_pow_mul`,
  `Papers.arxiv_2608_22435.MarshallQuotient.oddPrimePow_mk_pow_ne_mk_pow`,
  `Papers.arxiv_2608_22435.MarshallQuotient.oddPrimePow_mk_pow_mul_ne_mk_pow_mul`: explicit
  canonical parameterization `Option (Fin α × Bool) → MarshallQuotient (p ^ α)` and pairwise
  distinctness of its `2 * α + 1` classes.
- `Papers.arxiv_2608_22435.MarshallQuotient.oddPrimePow_eq_set`,
  `Papers.arxiv_2608_22435.MarshallQuotient.oddPrimePow_card`: explicit set description and
  cardinality `Nat.card (MarshallQuotient (p ^ α)) = 2 * α + 1`.
- `Papers.arxiv_2608_22435.MarshallQuotient.zero_ne_mk_nonSquare`,
  `Papers.arxiv_2608_22435.MarshallQuotient.one_ne_mk_nonSquare`,
  `Papers.arxiv_2608_22435.MarshallQuotient.oddPrime_eq_triple`,
  `Papers.arxiv_2608_22435.MarshallQuotient.oddPrime_card`: odd prime specialization
  `M(p) = {0, 1, mk p s}` of cardinality `3`.
- `Papers.arxiv_2608_22435.MarshallQuotient.tfae_trivial_quotient`,
  `Papers.arxiv_2608_22435.MarshallQuotient.discreteEquivOfDvd24`,
  `Papers.arxiv_2608_22435.MarshallQuotient.discreteEquivOfDvd24_mk`,
  `Papers.arxiv_2608_22435.MarshallQuotient.discreteEquivOfDvd24_symm_apply`,
  `Papers.arxiv_2608_22435.MarshallQuotient.discreteEquivOfDvd24_one`,
  `Papers.arxiv_2608_22435.MarshallQuotient.exists_discreteEquiv_iff_dvd_24`: four-way
  equivalence for trivial quotients (`mk` injective, `sqUnitsSubgroup n = ⊥`,
  `∀ u : (ZMod n)ˣ, u ^ 2 = 1`, `n ∣ 24`) and `KrasnerEquiv` isomorphism with
  `DiscreteHyper (ZMod n)`.

## Source correspondence

- Source paper: `new-version.tex` (`arXiv:2608.22435`):
  - `\label{prop:odd-prime-powers}`:
    `Papers.arxiv_2608_22435.MarshallQuotient.oddPrimePow_exists_nonSquare`,
    `Papers.arxiv_2608_22435.MarshallQuotient.oddPrimePowRep`,
    `Papers.arxiv_2608_22435.MarshallQuotient.oddPrimePowRep_bijective`,
    `Papers.arxiv_2608_22435.MarshallQuotient.oddPrimePow_eq_set`,
    `Papers.arxiv_2608_22435.MarshallQuotient.oddPrimePow_card`.
  - `\label{lem:square-subgroup-trivial}`:
    `Papers.arxiv_2608_22435.MarshallQuotient.tfae_trivial_quotient`,
    `Papers.arxiv_2608_22435.MarshallQuotient.discreteEquivOfDvd24`,
    `Papers.arxiv_2608_22435.MarshallQuotient.exists_discreteEquiv_iff_dvd_24`.
  - `\label{prop:prime-case}`:
    `Papers.arxiv_2608_22435.MarshallQuotient.zero_ne_mk_nonSquare`,
    `Papers.arxiv_2608_22435.MarshallQuotient.one_ne_mk_nonSquare`,
    `Papers.arxiv_2608_22435.MarshallQuotient.oddPrime_eq_triple`,
    `Papers.arxiv_2608_22435.MarshallQuotient.oddPrime_card`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_22435
namespace MarshallQuotient

/-! ### Section 1: Odd Prime Powers -/

/-- For an odd prime `p` and `α ≥ 1`, there exists a unit `s : (ZMod (p ^ α))ˣ` whose reduction
modulo `p` is not a square in `ZMod p`. -/
theorem oddPrimePow_exists_nonSquare {p α : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (hα : 1 ≤ α) :
    ∃ s : (ZMod (p ^ α))ˣ, ¬ IsSquare ((s : ZMod (p ^ α)).cast : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  have hchar : ringChar (ZMod p) ≠ 2 := by simpa [ZMod.ringChar_zmod_n] using hp2
  obtain ⟨s₀, hs₀⟩ := FiniteField.exists_nonsquare hchar
  have hs₀_ne : s₀ ≠ 0 := by rintro rfl; exact hs₀ IsSquare.zero
  have hdvd : p ∣ p ^ α := dvd_pow_self p (by omega)
  have : NeZero (p ^ α) := ⟨pow_ne_zero α hp.ne_zero⟩
  obtain ⟨s, hs⟩ := ZMod.unitsMap_surjective hdvd (IsUnit.mk0 s₀ hs₀_ne).unit
  refine ⟨s, fun hsq ↦ hs₀ ?_⟩
  have hcast : ((s : ZMod (p ^ α)).cast : ZMod p) = s₀ := by
    rw [← ZMod.unitsMap_val hdvd s, hs, IsUnit.unit_spec]
  exact hcast ▸ hsq

private lemma oddPrimePow_unit_sq_or_mul_sq {p α : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (hα : 1 ≤ α) {s : (ZMod (p ^ α))ˣ} (hs : ¬ IsSquare ((s : ZMod (p ^ α)).cast : ZMod p))
    (u : (ZMod (p ^ α))ˣ) :
    (∃ v : (ZMod (p ^ α))ˣ, u = v ^ 2) ∨ (∃ v : (ZMod (p ^ α))ˣ, u = s * v ^ 2) := by
  have hdvd : p ∣ p ^ α := dvd_pow_self p (Nat.ne_of_gt hα)
  have hcyc : IsCyclic (ZMod (p ^ α))ˣ := ZMod.isCyclic_units_of_prime_pow p hp hp2 α
  obtain ⟨g, hg⟩ := hcyc.exists_generator
  have hgen : ∀ x : (ZMod (p ^ α))ˣ, ∃ k : (ZMod (p ^ α))ˣ, x = k ^ 2 ∨ x = g * k ^ 2 := by
    intro x
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hg x)
    rcases Int.even_or_odd' m with ⟨k, rfl | rfl⟩
    · refine ⟨g ^ k, .inl ?_⟩
      rw [← hm, mul_comm 2 k, zpow_mul, zpow_two, sq]
    · refine ⟨g ^ k, .inr ?_⟩
      rw [← hm, zpow_add_one, mul_comm 2 k, zpow_mul, zpow_two, ← sq, mul_comm]
  obtain ⟨r, hr | hr⟩ := hgen s
  · exfalso
    apply hs
    have hr' : ((s : ZMod (p ^ α)).cast : ZMod p) = ((r : ZMod (p ^ α)).cast : ZMod p) ^ 2 := by
      have hcast := congrArg (ZMod.castHom hdvd (ZMod p)) (congrArg Units.val hr)
      simpa only [Units.val_pow_eq_pow_val, map_pow, ZMod.castHom_apply] using hcast
    exact ⟨((r : ZMod (p ^ α)).cast : ZMod p), by rw [hr', sq]⟩
  · have hg_eq : g = s * (r⁻¹) ^ 2 := by
      rw [hr, inv_pow, mul_assoc, mul_inv_cancel, mul_one]
    obtain ⟨k, hk | hk⟩ := hgen u
    · exact .inl ⟨k, hk⟩
    · exact .inr ⟨r⁻¹ * k, by rw [hk, hg_eq, mul_assoc, ← mul_pow]⟩

private lemma oddPrimePow_eq_pow_mul_unit {p α : ℕ} (hp : Nat.Prime p) {a : ZMod (p ^ α)}
    (ha : a ≠ 0) :
    ∃ (j : Fin α) (u : (ZMod (p ^ α))ˣ),
      a = (p : ZMod (p ^ α)) ^ (j : ℕ) * (u : ZMod (p ^ α)) := by
  obtain ⟨d, hd, u₀, hu₀, rfl⟩ := ZMod.eq_unit_mul_divisor a
  obtain ⟨j, hjle, rfl⟩ := (Nat.dvd_prime_pow hp).mp hd
  have hjne : j ≠ α := by
    rintro rfl
    apply ha
    rw [ZMod.natCast_self, mul_zero]
  exact ⟨⟨j, Nat.lt_of_le_of_ne hjle hjne⟩, hu₀.unit,
    by rw [mul_comm, Nat.cast_pow, IsUnit.unit_spec]⟩

private lemma oddPrimePow_gcd_val_pow_mul {p α j : ℕ} (hp : Nat.Prime p) (hj : j < α)
    (u : (ZMod (p ^ α))ˣ) :
    Nat.gcd (((p : ZMod (p ^ α)) ^ j * (u : ZMod (p ^ α))).val) (p ^ α) = p ^ j := by
  have : NeZero (p ^ α) := ⟨pow_ne_zero α hp.ne_zero⟩
  have hlt : p ^ j < p ^ α := Nat.pow_lt_pow_right hp.one_lt hj
  have hval : ((p : ZMod (p ^ α)) ^ j).val = p ^ j := by
    rw [← Nat.cast_pow, ZMod.val_natCast_of_lt hlt]
  have hcop : Nat.Coprime (u : ZMod (p ^ α)).val (p ^ α) := ZMod.val_coe_unit_coprime u
  rw [ZMod.val_mul, (Nat.gcd_rec (p ^ α) _).symm.trans (Nat.gcd_comm _ _),
    hcop.gcd_mul_right_cancel, hval]
  exact Nat.gcd_eq_left (pow_dvd_pow p hj.le)

private lemma oddPrimePow_eq_of_mk_pow_mul_eq {p α i j : ℕ} (hp : Nat.Prime p)
    (hi : i < α) (hj : j < α) {u v : (ZMod (p ^ α))ˣ}
    (h : mk (p ^ α) ((p : ZMod (p ^ α)) ^ i * (u : ZMod (p ^ α))) =
      mk (p ^ α) ((p : ZMod (p ^ α)) ^ j * (v : ZMod (p ^ α)))) : i = j := by
  have hgcd := gcd_val_eq_of_mk_eq h
  rw [oddPrimePow_gcd_val_pow_mul hp hi u, oddPrimePow_gcd_val_pow_mul hp hj v] at hgcd
  exact Nat.pow_right_injective hp.one_lt hgcd

/-- For a prime `p` and `j < α`, the class `mk (p ^ α) (p ^ j)` is nonzero in
`MarshallQuotient (p ^ α)`. -/
theorem oddPrimePow_zero_ne_mk_pow {p α j : ℕ} (hp : Nat.Prime p) (hj : j < α) :
    (0 : MarshallQuotient (p ^ α)) ≠ mk (p ^ α) ((p : ZMod (p ^ α)) ^ j) := by
  intro h
  have h0 : ((p ^ j : ℕ) : ZMod (p ^ α)) = 0 := by
    simpa only [Nat.cast_pow, mk_eq_zero_iff] using h.symm
  have hdvd : p ^ α ∣ p ^ j := (ZMod.natCast_eq_zero_iff (p ^ j) (p ^ α)).mp h0
  have hle : α ≤ j := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdvd
  omega

/-- For a prime `p`, `j < α`, and any unit `u : (ZMod (p ^ α))ˣ`, the class
`mk (p ^ α) (p ^ j * u)` is nonzero in `MarshallQuotient (p ^ α)`. -/
theorem oddPrimePow_zero_ne_mk_pow_mul {p α j : ℕ} (hp : Nat.Prime p) (hj : j < α)
    (u : (ZMod (p ^ α))ˣ) :
    (0 : MarshallQuotient (p ^ α)) ≠ mk (p ^ α) ((p : ZMod (p ^ α)) ^ j * (u : ZMod (p ^ α))) := by
  intro h
  have h0 : (p : ZMod (p ^ α)) ^ j * (u : ZMod (p ^ α)) = 0 := mk_eq_zero_iff.mp h.symm
  have h1 : (p : ZMod (p ^ α)) ^ j = 0 := by
    simpa only [mul_assoc, Units.mul_inv, mul_one, zero_mul] using
      congrArg (· * ((u⁻¹ : (ZMod (p ^ α))ˣ) : ZMod (p ^ α))) h0
  exact oddPrimePow_zero_ne_mk_pow hp hj (by rw [h1, mk_zero])

/-- For a prime `p`, `i < α`, `j < α`, and a unit `s` whose reduction modulo `p` is a nonsquare,
the classes `mk (p ^ α) (p ^ i)` and `mk (p ^ α) (p ^ j * s)` are distinct. -/
theorem oddPrimePow_mk_pow_ne_mk_pow_mul {p α i j : ℕ} (hp : Nat.Prime p)
    (hi : i < α) (hj : j < α) {s : (ZMod (p ^ α))ˣ}
    (hs : ¬ IsSquare ((s : ZMod (p ^ α)).cast : ZMod p)) :
    mk (p ^ α) ((p : ZMod (p ^ α)) ^ i) ≠
      mk (p ^ α) ((p : ZMod (p ^ α)) ^ j * (s : ZMod (p ^ α))) := by
  intro h
  have hij : i = j := oddPrimePow_eq_of_mk_pow_mul_eq hp hi hj (u := 1) (v := s)
    (by simpa only [Units.val_one, mul_one] using h)
  subst j
  obtain ⟨u, hu⟩ := mk_eq_mk_iff'.mp h
  obtain ⟨k, hk⟩ := ZMod.intCast_surjective ((s : ZMod (p ^ α)) - (u : ZMod (p ^ α)) ^ 2)
  have hz : ((p : ℤ) ^ i * k : ZMod (p ^ α)) = 0 := by
    push_cast
    rw [hk, mul_sub, hu, sub_self]
  have hdvd_k : (p : ℤ) ^ α ∣ (p : ℤ) ^ i * k :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd ((p : ℤ) ^ i * k) (p ^ α)).mp (by simpa using hz)
  have hpow_split : (p : ℤ) ^ α = (p : ℤ) ^ i * (p : ℤ) ^ (α - i) := by
    rw [← pow_add, Nat.add_sub_of_le hi.le]
  rw [hpow_split] at hdvd_k
  have hp_i_ne : (p : ℤ) ^ i ≠ 0 := pow_ne_zero i (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hpk : (p : ℤ) ^ (α - i) ∣ k := (Int.mul_dvd_mul_iff_left hp_i_ne).mp hdvd_k
  have hp_dvd_k : (p : ℤ) ∣ k := (dvd_pow_self (p : ℤ) (by omega)).trans hpk
  have hkp : (k : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd k p).mpr hp_dvd_k
  have hdvd : p ∣ p ^ α := dvd_pow_self p (by omega)
  have hcast := congrArg (ZMod.castHom hdvd (ZMod p)) hk
  rw [map_intCast, hkp, map_sub, map_pow, ZMod.castHom_apply, ZMod.castHom_apply] at hcast
  apply hs
  exact ⟨((u : ZMod (p ^ α)).cast : ZMod p),
    by rw [← sq, ← sub_eq_zero.mp hcast.symm]⟩

/-- For a prime `p` and distinct exponents `i ≠ j` below `α`, the classes `mk (p ^ α) (p ^ i)`
and `mk (p ^ α) (p ^ j)` are distinct. -/
theorem oddPrimePow_mk_pow_ne_mk_pow {p α i j : ℕ} (hp : Nat.Prime p)
    (hi : i < α) (hj : j < α) (hij : i ≠ j) :
    mk (p ^ α) ((p : ZMod (p ^ α)) ^ i) ≠ mk (p ^ α) ((p : ZMod (p ^ α)) ^ j) := by
  intro h
  exact hij (oddPrimePow_eq_of_mk_pow_mul_eq hp hi hj (u := 1) (v := 1)
    (by simpa only [Units.val_one, mul_one] using h))

/-- For a prime `p`, distinct exponents `i ≠ j` below `α`, and any unit `u : (ZMod (p ^ α))ˣ`,
the classes `mk (p ^ α) (p ^ i * u)` and `mk (p ^ α) (p ^ j * u)` are distinct. -/
theorem oddPrimePow_mk_pow_mul_ne_mk_pow_mul {p α i j : ℕ} (hp : Nat.Prime p)
    (hi : i < α) (hj : j < α) (hij : i ≠ j) (u : (ZMod (p ^ α))ˣ) :
    mk (p ^ α) ((p : ZMod (p ^ α)) ^ i * (u : ZMod (p ^ α))) ≠
      mk (p ^ α) ((p : ZMod (p ^ α)) ^ j * (u : ZMod (p ^ α))) :=
  fun h ↦ hij (oddPrimePow_eq_of_mk_pow_mul_eq hp hi hj h)

/-- Canonical indexing of the `2 * α + 1` elements of `MarshallQuotient (p ^ α)` by
`Option (Fin α × Bool)`, mapping `none ↦ 0`, `some (j, false) ↦ mk (p ^ α) (p ^ j)`, and
`some (j, true) ↦ mk (p ^ α) (p ^ j * s)`. -/
def oddPrimePowRep {p α : ℕ} (s : (ZMod (p ^ α))ˣ) (x : Option (Fin α × Bool)) :
    MarshallQuotient (p ^ α) :=
  match x with
  | none => 0
  | some (j, false) => mk (p ^ α) ((p : ZMod (p ^ α)) ^ (j : ℕ))
  | some (j, true) => mk (p ^ α) ((p : ZMod (p ^ α)) ^ (j : ℕ) * (s : ZMod (p ^ α)))

/-- Definitional unfolding of `MarshallQuotient.oddPrimePowRep`. -/
lemma oddPrimePowRep_def {p α : ℕ} (s : (ZMod (p ^ α))ˣ) (x : Option (Fin α × Bool)) :
    oddPrimePowRep s x =
      match x with
      | none => 0
      | some (j, false) => mk (p ^ α) ((p : ZMod (p ^ α)) ^ (j : ℕ))
      | some (j, true) => mk (p ^ α) ((p : ZMod (p ^ α)) ^ (j : ℕ) * (s : ZMod (p ^ α))) := rfl

/-- Evaluation of `MarshallQuotient.oddPrimePowRep` at `none`. -/
@[simp, grind =] theorem oddPrimePowRep_none {p α : ℕ} (s : (ZMod (p ^ α))ˣ) :
    oddPrimePowRep s none = 0 := rfl

/-- Evaluation of `MarshallQuotient.oddPrimePowRep` at `some (j, false)`. -/
@[simp, grind =] theorem oddPrimePowRep_some_false {p α : ℕ} (s : (ZMod (p ^ α))ˣ)
    (j : Fin α) :
    oddPrimePowRep s (some (j, false)) = mk (p ^ α) ((p : ZMod (p ^ α)) ^ (j : ℕ)) := rfl

/-- Evaluation of `MarshallQuotient.oddPrimePowRep` at `some (j, true)`. -/
@[simp, grind =] theorem oddPrimePowRep_some_true {p α : ℕ} (s : (ZMod (p ^ α))ˣ)
    (j : Fin α) :
    oddPrimePowRep s (some (j, true)) =
      mk (p ^ α) ((p : ZMod (p ^ α)) ^ (j : ℕ) * (s : ZMod (p ^ α))) := rfl

/-- For a prime `p` and unit `s` whose reduction modulo `p` is a nonsquare,
`MarshallQuotient.oddPrimePowRep s` is injective. -/
theorem oddPrimePowRep_injective {p α : ℕ} (hp : Nat.Prime p)
    (s : (ZMod (p ^ α))ˣ) (hs : ¬ IsSquare ((s : ZMod (p ^ α)).cast : ZMod p)) :
    Function.Injective (oddPrimePowRep s) := by
  rintro (_ | ⟨i, _ | _⟩) (_ | ⟨j, _ | _⟩) h
  · rfl
  · exact absurd h (oddPrimePow_zero_ne_mk_pow hp j.isLt)
  · exact absurd h (oddPrimePow_zero_ne_mk_pow_mul hp j.isLt s)
  · exact absurd h.symm (oddPrimePow_zero_ne_mk_pow hp i.isLt)
  · by_cases hij : (i : ℕ) = (j : ℕ)
    · rw [Fin.ext hij]
    · exact absurd h (oddPrimePow_mk_pow_ne_mk_pow hp i.isLt j.isLt hij)
  · exact absurd h (oddPrimePow_mk_pow_ne_mk_pow_mul hp i.isLt j.isLt hs)
  · exact absurd h.symm (oddPrimePow_zero_ne_mk_pow_mul hp i.isLt s)
  · exact absurd h.symm (oddPrimePow_mk_pow_ne_mk_pow_mul hp j.isLt i.isLt hs)
  · by_cases hij : (i : ℕ) = (j : ℕ)
    · rw [Fin.ext hij]
    · exact absurd h (oddPrimePow_mk_pow_mul_ne_mk_pow_mul hp i.isLt j.isLt hij s)

/-- For an odd prime `p`, `α ≥ 1`, and a unit `s` whose reduction modulo `p` is a nonsquare,
`MarshallQuotient.oddPrimePowRep s` is surjective onto `MarshallQuotient (p ^ α)`. -/
theorem oddPrimePowRep_surjective {p α : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (hα : 1 ≤ α) (s : (ZMod (p ^ α))ˣ) (hs : ¬ IsSquare ((s : ZMod (p ^ α)).cast : ZMod p)) :
    Function.Surjective (oddPrimePowRep s) := by
  refine MarshallQuotient.ind fun a ↦ ?_
  by_cases ha : a = 0
  · subst ha; exact ⟨none, rfl⟩
  · obtain ⟨j, u, rfl⟩ := oddPrimePow_eq_pow_mul_unit hp ha
    obtain ⟨v, rfl⟩ | ⟨v, rfl⟩ := oddPrimePow_unit_sq_or_mul_sq hp hp2 hα hs u
    · refine ⟨some (j, false), ?_⟩
      rw [oddPrimePowRep_some_false, eq_comm, mk_eq_mk_iff]
      exact ⟨v, by simp only [Units.val_pow_eq_pow_val]⟩
    · refine ⟨some (j, true), ?_⟩
      rw [oddPrimePowRep_some_true, eq_comm, mk_eq_mk_iff]
      exact ⟨v, by simp only [Units.val_pow_eq_pow_val, Units.val_mul, mul_assoc]⟩

/-- For an odd prime `p`, `α ≥ 1`, and a unit `s` whose reduction modulo `p` is a nonsquare,
`MarshallQuotient.oddPrimePowRep s` is a bijection onto `MarshallQuotient (p ^ α)`. -/
theorem oddPrimePowRep_bijective {p α : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (hα : 1 ≤ α) (s : (ZMod (p ^ α))ˣ) (hs : ¬ IsSquare ((s : ZMod (p ^ α)).cast : ZMod p)) :
    Function.Bijective (oddPrimePowRep s) :=
  ⟨oddPrimePowRep_injective hp s hs, oddPrimePowRep_surjective hp hp2 hα s hs⟩

/-- Explicit enumeration of `MarshallQuotient (p ^ α)` for an odd prime `p`, `α ≥ 1`, and any unit
`s : (ZMod (p ^ α))ˣ` reducing to a nonsquare modulo `p`. -/
theorem oddPrimePow_eq_set {p α : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) (hα : 1 ≤ α)
    (s : (ZMod (p ^ α))ˣ) (hs : ¬ IsSquare ((s : ZMod (p ^ α)).cast : ZMod p)) :
    (Set.univ : Set (MarshallQuotient (p ^ α))) =
      insert 0 (⋃ j ∈ Finset.range α,
        {mk (p ^ α) ((p : ZMod (p ^ α)) ^ j),
         mk (p ^ α) ((p : ZMod (p ^ α)) ^ j * (s : ZMod (p ^ α)))}) := by
  ext q
  simp only [Set.mem_univ, Set.mem_insert_iff, Set.mem_iUnion, Finset.mem_range,
    Set.mem_singleton_iff, exists_prop, true_iff]
  obtain ⟨x, rfl⟩ := oddPrimePowRep_surjective hp hp2 hα s hs q
  rcases x with _ | ⟨j, _ | _⟩
  · exact .inl rfl
  · exact .inr ⟨j, j.isLt, .inl rfl⟩
  · exact .inr ⟨j, j.isLt, .inr rfl⟩

/-- Exact cardinality of `MarshallQuotient (p ^ α)` for an odd prime `p` and `α ≥ 1`:
`Nat.card (MarshallQuotient (p ^ α)) = 2 * α + 1`. -/
theorem oddPrimePow_card {p α : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) (hα : 1 ≤ α) :
    Nat.card (MarshallQuotient (p ^ α)) = 2 * α + 1 := by
  obtain ⟨s, hs⟩ := oddPrimePow_exists_nonSquare hp hp2 hα
  have hcard := Nat.card_congr (Equiv.ofBijective (oddPrimePowRep s)
    (oddPrimePowRep_bijective hp hp2 hα s hs))
  rw [← hcard, Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool]
  omega

/-! ### Section 2: Odd Prime Specialization -/

/-- The class `mk n s` of a nonsquare `s : ZMod n` is nonzero in `MarshallQuotient n`. -/
theorem zero_ne_mk_nonSquare {n : ℕ} {s : ZMod n} (hs : ¬ IsSquare s) :
    (0 : MarshallQuotient n) ≠ mk n s := by
  intro h
  have hs0 : s = 0 := mk_eq_zero_iff.mp h.symm
  exact hs (hs0 ▸ IsSquare.zero)

/-- The class `mk n s` of a nonsquare `s : ZMod n` is distinct from `1` in
`MarshallQuotient n`. -/
theorem one_ne_mk_nonSquare {n : ℕ} {s : ZMod n} (hs : ¬ IsSquare s) :
    (1 : MarshallQuotient n) ≠ mk n s := by
  intro h
  obtain ⟨u, hu⟩ := mk_eq_mk_iff'.mp h
  rw [one_mul] at hu
  exact hs ⟨(u : ZMod n), by rw [hu, sq]⟩

/-- For an odd prime `p` and any nonsquare `s : ZMod p`, `MarshallQuotient p` consists of the three
elements `{0, 1, mk p s}`. -/
theorem oddPrime_eq_triple {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) {s : ZMod p}
    (hs : ¬ IsSquare s) :
    (Set.univ : Set (MarshallQuotient p)) = {0, 1, mk p s} := by
  have : Fact p.Prime := ⟨hp⟩
  have hs_ne : s ≠ 0 := by rintro rfl; exact hs IsSquare.zero
  let e : ZMod (p ^ 1) ≃+* ZMod p := ZMod.ringEquivCongr (pow_one p)
  let s₁ : (ZMod (p ^ 1))ˣ := Units.mapEquiv e.symm.toMulEquiv (IsUnit.mk0 s hs_ne).unit
  have he_cast : ∀ x : ZMod (p ^ 1), (x.cast : ZMod p) = e x := fun x ↦ by
    have hhom : ZMod.castHom (dvd_pow_self p one_ne_zero) (ZMod p) = e.toRingHom :=
      RingHom.ext_zmod _ _
    exact (ZMod.castHom_apply (R := ZMod p) (n := p ^ 1) (h := dvd_pow_self p one_ne_zero)
      x).symm.trans (RingHom.congr_fun hhom x)
  have hs₁_cast : ((s₁ : ZMod (p ^ 1)).cast : ZMod p) = s := by
    rw [he_cast]
    change e (e.symm ((IsUnit.mk0 s hs_ne).unit : ZMod p)) = s
    rw [e.apply_symm_apply, IsUnit.unit_spec]
  have hs₁ : ¬ IsSquare ((s₁ : ZMod (p ^ 1)).cast : ZMod p) := hs₁_cast ▸ hs
  have hset := oddPrimePow_eq_set hp hp2 (le_refl 1) s₁ hs₁
  let eM : KrasnerEquiv (MarshallQuotient (p ^ 1)) (MarshallQuotient p) :=
    _root_.MarshallQuotient.ringEquivCongr e (sqUnitsSubmonoid (p ^ 1)) (sqUnitsSubmonoid p)
      fun u ↦ by
        simp only [mem_sqUnitsSubmonoid_iff]
        constructor
        · rintro ⟨v, hv⟩
          refine ⟨Units.mapEquiv e.toMulEquiv v, ?_⟩
          have hev := congrArg e hv
          rw [map_pow] at hev
          exact hev
        · rintro ⟨v, hv⟩
          refine ⟨Units.mapEquiv e.symm.toMulEquiv v, ?_⟩
          have hev := congrArg e.symm hv
          rw [RingEquiv.symm_apply_apply, map_pow] at hev
          exact hev
  ext q
  simp only [Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff, true_iff]
  have hmem : eM.symm q ∈ (Set.univ : Set (MarshallQuotient (p ^ 1))) := Set.mem_univ _
  rw [hset] at hmem
  simp only [Set.mem_insert_iff, Set.mem_iUnion, Finset.mem_range, Nat.lt_one_iff,
    Set.mem_singleton_iff, exists_prop] at hmem
  have hq : q = eM (eM.symm q) := (eM.apply_symm_apply q).symm
  rw [hq]
  rcases hmem with h0 | ⟨j, rfl, h1 | hs_mem⟩
  · exact .inl (by rw [h0, eM.map_zero])
  · exact .inr (.inl (by rw [h1, pow_zero, mk_one, eM.map_one]))
  · refine .inr (.inr ?_)
    rw [hs_mem, pow_zero, one_mul, mk_def, _root_.MarshallQuotient.ringEquivCongr_mk, ← mk_def]
    change mk p (e (e.symm ((IsUnit.mk0 s hs_ne).unit : ZMod p))) = mk p s
    rw [e.apply_symm_apply, IsUnit.unit_spec]

/-- For an odd prime `p`, `MarshallQuotient p` has cardinality `3`. -/
theorem oddPrime_card {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) :
    Nat.card (MarshallQuotient p) = 3 := by
  have hcard := oddPrimePow_card hp hp2 (le_refl 1)
  simpa only [pow_one, mul_one] using hcard

/-! ### Section 3: Trivial Quotient Characterization (`n ∣ 24`) -/

private theorem zmod24_units_sq_eq_one : ∀ w : (ZMod 24)ˣ, w ^ 2 = 1 := by decide

private theorem zmod16_unit_three_sq_ne_one :
    (ZMod.unitOfCoprime 3 (by decide) : (ZMod 16)ˣ) ^ 2 ≠ 1 := by decide

private theorem dvd_24_of_forall_unit_sq_eq_one {n : ℕ} [NeZero n]
    (h : ∀ u : (ZMod n)ˣ, u ^ 2 = 1) : n ∣ 24 := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd 24 n).mpr fun p e hp hpe ↦ ?_
  have hv : ∀ v : (ZMod (p ^ e))ˣ, v ^ 2 = 1 := fun v ↦ by
    obtain ⟨u, rfl⟩ := ZMod.unitsMap_surjective hpe v
    rw [← map_pow, h u, map_one]
  by_cases hp2 : p = 2
  · subst hp2
    by_cases he3 : e ≤ 3
    · exact (pow_dvd_pow 2 he3).trans (by decide)
    · exfalso
      have h16 : 2 ^ 4 ∣ 2 ^ e := pow_dvd_pow 2 (by omega)
      have : NeZero (2 ^ e) := ⟨pow_ne_zero e (by decide)⟩
      obtain ⟨v, hv3⟩ := ZMod.unitsMap_surjective h16 (ZMod.unitOfCoprime 3 (by decide))
      have hsq : (ZMod.unitOfCoprime 3 (by decide) : (ZMod 16)ˣ) ^ 2 = 1 := by
        rw [← hv3, ← map_pow, hv v, map_one]
      exact zmod16_unit_three_sq_ne_one hsq
  · rcases eq_or_ne e 0 with rfl | he0
    · simp
    · have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
      have hcyc : IsCyclic (ZMod (p ^ e))ˣ := ZMod.isCyclic_units_of_prime_pow p hp hp2 e
      have hexp : Monoid.exponent (ZMod (p ^ e))ˣ ∣ 2 :=
        Monoid.exponent_dvd_of_forall_pow_eq_one hv
      have hcard_dvd : (p ^ e).totient ∣ 2 := by
        rwa [IsCyclic.exponent_eq_card, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
          at hexp
      have hle : (p ^ e).totient ≤ 2 := Nat.le_of_dvd (by decide) hcard_dvd
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he0
      rw [Nat.totient_prime_pow_succ hp] at hle
      have hp3 : 3 ≤ p := by have := hp.two_le; omega
      have hk0 : k = 0 := by
        by_contra hk
        have hpk : 3 ≤ p ^ k := le_trans hp3 (Nat.le_self_pow hk p)
        have : 3 * 2 ≤ p ^ k * (p - 1) := Nat.mul_le_mul hpk (by omega)
        omega
      subst hk0
      have hp_eq : p = 3 := by
        simp only [pow_zero, one_mul] at hle
        omega
      subst hp_eq
      decide

private theorem forall_unit_sq_eq_one_of_dvd_24 {n : ℕ} (hn : n ∣ 24) (u : (ZMod n)ˣ) :
    u ^ 2 = 1 := by
  obtain ⟨v, rfl⟩ := ZMod.unitsMap_surjective hn u
  rw [← map_pow, zmod24_units_sq_eq_one v, map_one]

/-- Four-way characterization of when the Marshall quotient `MarshallQuotient n` (`n ≠ 0`) has
trivial equivalence relation (`mk n` injective, `sqUnitsSubgroup n = ⊥`, all units square to `1`,
and `n ∣ 24`). -/
theorem tfae_trivial_quotient (n : ℕ) [NeZero n] :
    List.TFAE [
      ∀ a b : ZMod n, mk n a = mk n b ↔ a = b,
      sqUnitsSubgroup n = ⊥,
      ∀ u : (ZMod n)ˣ, u ^ 2 = 1,
      n ∣ 24] := by
  tfae_have 1 → 2 := fun h ↦ (Subgroup.eq_bot_iff_forall _).mpr fun x hx ↦ by
    obtain ⟨u, rfl⟩ := mem_sqUnitsSubgroup_iff.mp hx
    have hmk : mk n ((u ^ 2 : (ZMod n)ˣ) : ZMod n) = mk n 1 :=
      mk_eq_mk_iff.mpr ⟨u, by rw [one_mul, Units.val_pow_eq_pow_val]⟩
    exact Units.ext ((h _ 1).mp hmk)
  tfae_have 2 → 3 := fun h u ↦
    Subgroup.mem_bot.mp (h ▸ mem_sqUnitsSubgroup_iff.mpr ⟨u, rfl⟩)
  tfae_have 3 → 1 := fun h a b ↦ by
    rw [mk_eq_mk_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨u, rfl⟩
      rw [← Units.val_pow_eq_pow_val, h u, Units.val_one, mul_one]
    · rintro rfl
      exact ⟨1, by simp⟩
  tfae_have 3 → 4 := dvd_24_of_forall_unit_sq_eq_one
  tfae_have 4 → 3 := forall_unit_sq_eq_one_of_dvd_24
  tfae_finish

/-- Whenever `n ∣ 24`, the Marshall quotient `MarshallQuotient n` is canonically isomorphic as a
Krasner hyperring (`KrasnerEquiv`) to the ordinary discrete ring `DiscreteHyper (ZMod n)`. -/
def discreteEquivOfDvd24 {n : ℕ} (hn : n ∣ 24) :
    KrasnerEquiv (MarshallQuotient n) (DiscreteHyper (ZMod n)) :=
  (_root_.MarshallQuotient.ringEquivCongr (RingEquiv.refl (ZMod n)) (sqUnitsSubmonoid n) ⊥
    fun u ↦ by
      rw [mem_sqUnitsSubmonoid_iff, Submonoid.mem_bot, DiscreteHyper.ext_iff,
        DiscreteHyper.val_one, RingEquiv.refl_apply]
      constructor
      · rintro ⟨v, rfl⟩
        rw [← Units.val_pow_eq_pow_val, forall_unit_sq_eq_one_of_dvd_24 hn v, Units.val_one]
      · rintro rfl
        exact ⟨1, by simp⟩).trans _root_.MarshallQuotient.botKrasnerEquiv

/-- Forward evaluation of `MarshallQuotient.discreteEquivOfDvd24` on a class `mk n a`. -/
@[simp, grind =] theorem discreteEquivOfDvd24_mk {n : ℕ} (hn : n ∣ 24) (a : ZMod n) :
    discreteEquivOfDvd24 hn (mk n a) = ⟨a⟩ := rfl

/-- Inverse evaluation of `MarshallQuotient.discreteEquivOfDvd24` on a wrapped residue. -/
@[simp, grind =] theorem discreteEquivOfDvd24_symm_apply {n : ℕ} (hn : n ∣ 24)
    (x : DiscreteHyper (ZMod n)) :
    (discreteEquivOfDvd24 hn).symm x = mk n x.val := rfl

/-- `MarshallQuotient.discreteEquivOfDvd24` preserves `1`. -/
theorem discreteEquivOfDvd24_one {n : ℕ} (hn : n ∣ 24) :
    discreteEquivOfDvd24 hn 1 = 1 :=
  KrasnerEquiv.map_one _

/-- For `n ≠ 0`, `MarshallQuotient n` is isomorphic to the discrete ring `DiscreteHyper (ZMod n)`
as a Krasner hyperring if and only if `n ∣ 24`. -/
theorem exists_discreteEquiv_iff_dvd_24 (n : ℕ) [NeZero n] :
    Nonempty (KrasnerEquiv (MarshallQuotient n) (DiscreteHyper (ZMod n))) ↔ n ∣ 24 := by
  constructor
  · rintro ⟨e⟩
    have hf_surj : Function.Surjective (fun a : ZMod n ↦ (e (mk n a)).val) := fun b ↦ by
      obtain ⟨a, ha⟩ := mk_surjective n (e.symm ⟨b⟩)
      exact ⟨a, by dsimp only; rw [ha, e.apply_symm_apply]⟩
    have hf_inj : Function.Injective (fun a : ZMod n ↦ (e (mk n a)).val) :=
      Finite.injective_iff_surjective.mpr hf_surj
    have hmk_inj : Function.Injective (mk n) := fun a b hab ↦
      hf_inj (by dsimp only; rw [hab])
    have hiff : (∀ a b : ZMod n, mk n a = mk n b ↔ a = b) ↔ n ∣ 24 :=
      (tfae_trivial_quotient n).out 1 4
    exact hiff.mp fun a b ↦ ⟨fun h ↦ hmk_inj h, congrArg (mk n)⟩
  · intro hn
    exact ⟨discreteEquivOfDvd24 hn⟩

end MarshallQuotient
end Papers.arxiv_2608_22435

end
