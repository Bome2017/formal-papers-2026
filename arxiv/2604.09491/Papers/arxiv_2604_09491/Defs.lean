module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Roldan, "Graph Energy Maximisation
   for Integral Circulant Graphs of Order $n = p^2q^3$", arXiv:2604.09491,
   https://arxiv.org/abs/2604.09491. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.DirichletCharacter.RamanujanSum

import Mathlib.Data.Nat.Factorization.PrimePow

/-!
# Core Definitions and Divisor Bijections for `n = p^2 * q^3`

This module defines the exponent-pair indexing, divisor set `dStar`, alternating geometric sums,
prime-power Ramanujan table entries, parity-grouped Kronecker factors, and closed-form energy
polynomial for integral circulant graphs of order `n = p ^ 2 * q ^ 3` (`arXiv:2604.09491`).

## Main declarations

* `Papers.arxiv_2604_09491.fullExpPairs`, `Papers.arxiv_2604_09491.properExpPairs`,
  `Papers.arxiv_2604_09491.expPairToDiv`: exponent grid `{0, 1, 2} × {0, 1, 2, 3}`, its
  11-element proper subset, and `d_{a,b} = p ^ a * q ^ b`.
* `Papers.arxiv_2604_09491.image_fullExpPairs_eq_divisors`,
  `Papers.arxiv_2604_09491.image_properExpPairs_eq_properDivisors`: bijections onto the divisors
  and proper divisors of `p ^ 2 * q ^ 3` for distinct primes `p, q`.
* `Papers.arxiv_2604_09491.dStarExpPairs`, `Papers.arxiv_2604_09491.dStarFinset`,
  `Papers.arxiv_2604_09491.dStar`: the distinguished six-element divisor set
  `{1, p^2, pq, q^2, p^2 q^2, pq^3}`.
* `Papers.arxiv_2604_09491.altGeomSum`, `Papers.arxiv_2604_09491.alphaFactor`,
  `Papers.arxiv_2604_09491.pRamFactor`, `Papers.arxiv_2604_09491.qRamFactor`,
  `Papers.arxiv_2604_09491.piFactor`, `Papers.arxiv_2604_09491.xiFactor`,
  `Papers.arxiv_2604_09491.phiFactor`, `Papers.arxiv_2604_09491.psiFactor`: Kronecker
  factorization ingredients from Section 2.
* `Papers.arxiv_2604_09491.closedFormEnergy`: closed-form energy polynomial from Theorem 1.2.

## Source correspondence

`icg_p2q3_arxiv__1_.tex` (`arXiv:2604.09491`):
* `\label{thm:kronecker}`: `dStar`, `expPairToDiv`, `altGeomSum`, `alphaFactor`.
* `\label{thm:formula}`: `closedFormEnergy`.
* `\label{sec:pattern}`: `fullExpPairs`, `properExpPairs`,
  `pRamFactor`, `qRamFactor`, `piFactor`, `xiFactor`, `phiFactor`, `psiFactor`.

## Formalization Notes

None in this module.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2604_09491

/-! ### 1. Exponent-Pair Indexing and Divisor Bijections -/

/-- The full exponent grid `{0, 1, 2} × {0, 1, 2, 3}` parametrizing divisors of `p ^ 2 * q ^ 3`. -/
def fullExpPairs : Finset (ℕ × ℕ) :=
  (Finset.range 3) ×ˢ (Finset.range 4)

/-- Definitional expansion of `fullExpPairs`. -/
theorem fullExpPairs_def :
    fullExpPairs = (Finset.range 3) ×ˢ (Finset.range 4) := rfl

/-- The 11-element proper-divisor exponent grid `{0, 1, 2} × {0, 1, 2, 3} \ {(2, 3)}`. -/
def properExpPairs : Finset (ℕ × ℕ) :=
  fullExpPairs.erase (2, 3)

/-- Definitional expansion of `properExpPairs`. -/
theorem properExpPairs_def :
    properExpPairs = fullExpPairs.erase (2, 3) := rfl

/-- Membership characterization for `fullExpPairs`. -/
@[simp]
theorem mem_fullExpPairs_iff {x : ℕ × ℕ} :
    x ∈ fullExpPairs ↔ x.1 ≤ 2 ∧ x.2 ≤ 3 := by
  simp only [fullExpPairs_def, Finset.mem_product, Finset.mem_range]
  omega

/-- Membership characterization for `properExpPairs`. -/
@[simp]
theorem mem_properExpPairs_iff {x : ℕ × ℕ} :
    x ∈ properExpPairs ↔ x.1 ≤ 2 ∧ x.2 ≤ 3 ∧ x ≠ (2, 3) := by
  simp only [properExpPairs_def, Finset.mem_erase, mem_fullExpPairs_iff]
  tauto

/-- `fullExpPairs` has cardinality `12`. -/
theorem card_fullExpPairs : fullExpPairs.card = 12 := by decide

/-- `properExpPairs` has cardinality `11`. -/
theorem card_properExpPairs : properExpPairs.card = 11 := by decide

/-- The divisor `d_{a,b} = p ^ a * q ^ b` indexed by an exponent pair `(a, b)`. -/
def expPairToDiv (p q : ℕ) (x : ℕ × ℕ) : ℕ :=
  p ^ x.1 * q ^ x.2

/-- Definitional expansion of `expPairToDiv`. -/
theorem expPairToDiv_def (p q : ℕ) (x : ℕ × ℕ) :
    expPairToDiv p q x = p ^ x.1 * q ^ x.2 := rfl

/-- Evaluation of `expPairToDiv` on `(a, b)`. -/
@[simp]
theorem expPairToDiv_apply (p q a b : ℕ) :
    expPairToDiv p q (a, b) = p ^ a * q ^ b := rfl

/-- For distinct primes `p, q`, `p ^ a₁ * q ^ b₁ = p ^ a₂ * q ^ b₂` implies
`(a₁, b₁) = (a₂, b₂)`. -/
theorem expPairToDiv_injective {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    Function.Injective (expPairToDiv p q) := by
  have hp_le : ∀ {a₁ a₂ b₁ b₂ : ℕ}, p ^ a₁ * q ^ b₁ = p ^ a₂ * q ^ b₂ → a₁ ≤ a₂ := by
    intro a₁ a₂ b₁ b₂ h
    by_contra! hlt
    have hdvd : p ∣ q ^ b₂ := by
      have hmul_dvd : p * p ^ a₂ ∣ q ^ b₂ * p ^ a₂ := by
        rw [mul_comm (q ^ b₂) (p ^ a₂), ← h, ← pow_succ']
        exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow p hlt) _
      exact (Nat.mul_dvd_mul_iff_right (pow_pos hp.pos a₂)).mp hmul_dvd
    exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hdvd))
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  simp only [expPairToDiv_apply] at h
  have ha : a₁ = a₂ := le_antisymm (hp_le h) (hp_le h.symm)
  subst ha
  have hb : b₁ = b₂ := Nat.pow_right_injective hq.two_le (Nat.mul_left_cancel (pow_pos hp.pos _) h)
  subst hb
  rfl

/-- `p ^ 2 * q ^ 3` is nonzero when `p` and `q` are primes. -/
theorem p2q3_ne_zero {p q : ℕ} (hp : p.Prime) (hq : q.Prime) : p ^ 2 * q ^ 3 ≠ 0 :=
  mul_ne_zero (pow_ne_zero 2 hp.ne_zero) (pow_ne_zero 3 hq.ne_zero)

private lemma mem_divisors_p2q3_iff {p q d : ℕ} (hp : p.Prime) (hq : q.Prime) :
    d ∈ (p ^ 2 * q ^ 3).divisors ↔ ∃ a ≤ 2, ∃ b ≤ 3, d = p ^ a * q ^ b := by
  have hne : p ^ 2 * q ^ 3 ≠ 0 := p2q3_ne_zero hp hq
  rw [Nat.mem_divisors]
  constructor
  · rintro ⟨hd, _⟩
    obtain ⟨u, v, hu, hv, rfl⟩ := Nat.dvd_mul.mp hd
    obtain ⟨a, ha, rfl⟩ := (Nat.dvd_prime_pow hp).mp hu
    obtain ⟨b, hb, rfl⟩ := (Nat.dvd_prime_pow hq).mp hv
    exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨mul_dvd_mul (Nat.pow_dvd_pow p ha) (Nat.pow_dvd_pow q hb), hne⟩

/-- `expPairToDiv p q` maps `fullExpPairs` surjectively onto `(p ^ 2 * q ^ 3).divisors`. -/
theorem image_fullExpPairs_eq_divisors {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    fullExpPairs.image (expPairToDiv p q) = (p ^ 2 * q ^ 3).divisors := by
  ext d
  rw [Finset.mem_image, mem_divisors_p2q3_iff hp hq]
  constructor
  · rintro ⟨⟨a, b⟩, hab, rfl⟩
    rw [mem_fullExpPairs_iff] at hab
    exact ⟨a, hab.1, b, hab.2, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨(a, b), mem_fullExpPairs_iff.mpr ⟨ha, hb⟩, rfl⟩

/-- `expPairToDiv p q` maps `properExpPairs` bijectively onto `(p ^ 2 * q ^ 3).properDivisors`. -/
theorem image_properExpPairs_eq_properDivisors {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) :
    properExpPairs.image (expPairToDiv p q) = (p ^ 2 * q ^ 3).properDivisors := by
  have hinj := expPairToDiv_injective hp hq hpq
  have hfull := image_fullExpPairs_eq_divisors hp hq
  rw [properExpPairs_def, Finset.image_erase hinj, hfull, expPairToDiv_apply]
  ext d
  simp only [Finset.mem_erase, Nat.mem_divisors, Nat.mem_properDivisors]
  constructor
  · rintro ⟨hne, hdvd, hnz⟩
    exact ⟨hdvd, lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hnz) hdvd) hne⟩
  · rintro ⟨hdvd, hlt⟩
    exact ⟨hlt.ne, hdvd, p2q3_ne_zero hp hq⟩

/-- For distinct primes `p, q`, `p ^ 2 * q ^ 3` has `11` proper divisors. -/
theorem card_properDivisors_p2q3 {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    (p ^ 2 * q ^ 3).properDivisors.card = 11 := by
  rw [← image_properExpPairs_eq_properDivisors hp hq hpq,
    Finset.card_image_of_injective _ (expPairToDiv_injective hp hq hpq), card_properExpPairs]

/-! ### 2. The Distinguished Divisor Set `D*` -/

/-- The six exponent pairs defining `D*`: `(0,0), (2,0), (1,1), (0,2), (2,2), (1,3)`. -/
def dStarExpPairs : Finset (ℕ × ℕ) :=
  {(0, 0), (2, 0), (1, 1), (0, 2), (2, 2), (1, 3)}

/-- Definitional expansion of `dStarExpPairs`. -/
theorem dStarExpPairs_def :
    dStarExpPairs = {(0, 0), (2, 0), (1, 1), (0, 2), (2, 2), (1, 3)} := rfl

/-- `dStarExpPairs` is a nonempty subset of `properExpPairs` with cardinality `6`. -/
theorem dStarExpPairs_subset_properExpPairs : dStarExpPairs ⊆ properExpPairs := by decide

/-- `dStarExpPairs` is nonempty. -/
theorem dStarExpPairs_nonempty : dStarExpPairs.Nonempty := by decide

/-- `dStarExpPairs` has cardinality `6`. -/
theorem card_dStarExpPairs : dStarExpPairs.card = 6 := by decide

/-- The finite divisor set `D*` as a `Finset ℕ`. -/
def dStarFinset (p q : ℕ) : Finset ℕ :=
  dStarExpPairs.image (expPairToDiv p q)

/-- Definitional expansion of `dStarFinset`. -/
theorem dStarFinset_def (p q : ℕ) :
    dStarFinset p q = dStarExpPairs.image (expPairToDiv p q) := rfl

/-- The distinguished proper-divisor set `D* = {1, p^2, p*q, q^2, p^2*q^2, p*q^3}` as a `Set ℕ`
for `SimpleGraph.icgGraph`. -/
def dStar (p q : ℕ) : Set ℕ :=
  {1, p ^ 2, p * q, q ^ 2, p ^ 2 * q ^ 2, p * q ^ 3}

/-- Definitional expansion of `dStar`. -/
theorem dStar_def (p q : ℕ) :
    dStar p q = {1, p ^ 2, p * q, q ^ 2, p ^ 2 * q ^ 2, p * q ^ 3} := rfl

/-- `dStar p q` coincides with `(dStarFinset p q : Set ℕ)`. -/
theorem dStar_eq_coe_dStarFinset (p q : ℕ) :
    dStar p q = (dStarFinset p q : Set ℕ) := by
  ext d
  simp [dStar_def, dStarFinset_def, dStarExpPairs_def]

/-- Decidable membership predicate for `dStar p q`. -/
instance instDecidablePredMemDStar (p q : ℕ) : DecidablePred (· ∈ dStar p q) :=
  fun d ↦ inferInstanceAs <|
    Decidable (d = 1 ∨ d ∈ ({p ^ 2, p * q, q ^ 2, p ^ 2 * q ^ 2, p * q ^ 3} : Set ℕ))

/-- For distinct primes `p, q`, `dStarFinset p q` is contained in `(p ^ 2 * q ^ 3).properDivisors`.
-/
theorem dStarFinset_subset_properDivisors {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    dStarFinset p q ⊆ (p ^ 2 * q ^ 3).properDivisors := by
  rw [← image_properExpPairs_eq_properDivisors hp hq hpq, dStarFinset_def]
  exact Finset.image_subset_image dStarExpPairs_subset_properExpPairs

/-- `dStarFinset p q` is always nonempty (`1 ∈ dStarFinset p q`). -/
theorem dStarFinset_nonempty (p q : ℕ) : (dStarFinset p q).Nonempty :=
  dStarExpPairs_nonempty.image (expPairToDiv p q)

/-- For distinct primes `p, q`, `dStarFinset p q` has exact cardinality `6`. -/
theorem card_dStarFinset {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    (dStarFinset p q).card = 6 := by
  rw [dStarFinset_def, Finset.card_image_of_injective _ (expPairToDiv_injective hp hq hpq),
    card_dStarExpPairs]

/-- `dStar p q` is contained in the proper divisors of `p ^ 2 * q ^ 3` for distinct primes `p, q`.
-/
theorem dStar_subset_properDivisors {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    dStar p q ⊆ ((p ^ 2 * q ^ 3).properDivisors : Set ℕ) := by
  rw [dStar_eq_coe_dStarFinset]
  exact Finset.coe_subset.mpr (dStarFinset_subset_properDivisors hp hq hpq)

/-- `dStar p q` is nonempty (`1 ∈ dStar p q`). -/
theorem dStar_nonempty (p q : ℕ) : (dStar p q).Nonempty :=
  ⟨1, by simp [dStar_def]⟩

/-! ### 3. Kronecker Factors, Ramanujan Table Entries, and Closed-Form Energy -/

/-- Partial alternating geometric sum `S_b(q) = ∑ k ∈ range (b + 1), (-q) ^ k`. -/
def altGeomSum (q b : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (b + 1), (-(q : ℤ)) ^ k

/-- Definitional expansion of `altGeomSum`. -/
theorem altGeomSum_def (q b : ℕ) :
    altGeomSum q b = ∑ k ∈ Finset.range (b + 1), (-(q : ℤ)) ^ k := rfl

@[simp]
theorem altGeomSum_zero (q : ℕ) : altGeomSum q 0 = 1 := by
  simp [altGeomSum_def]

@[simp]
theorem altGeomSum_one (q : ℕ) : altGeomSum q 1 = 1 - (q : ℤ) := by
  simp [altGeomSum_def, Finset.sum_range_succ]; ring

@[simp]
theorem altGeomSum_two (q : ℕ) : altGeomSum q 2 = 1 - (q : ℤ) + (q : ℤ) ^ 2 := by
  simp [altGeomSum_def, Finset.sum_range_succ]; ring

@[simp]
theorem altGeomSum_three (q : ℕ) :
    altGeomSum q 3 = 1 - (q : ℤ) + (q : ℤ) ^ 2 - (q : ℤ) ^ 3 := by
  simp [altGeomSum_def, Finset.sum_range_succ]; ring

/-- The `p`-dependent Kronecker factor `α_a` for `a ∈ {0, 1, 2}` (`0` otherwise):
`α_0 = -2`, `α_1 = 2(p - 1)`, `α_2 = -(p^2 - 2p + 2)`. -/
def alphaFactor (p : ℕ) : ℕ → ℤ
  | 0 => -2
  | 1 => 2 * ((p : ℤ) - 1)
  | 2 => -((p : ℤ) ^ 2 - 2 * p + 2)
  | _ + 3 => 0

@[simp]
theorem alphaFactor_zero (p : ℕ) : alphaFactor p 0 = -2 := rfl

@[simp]
theorem alphaFactor_one (p : ℕ) : alphaFactor p 1 = 2 * ((p : ℤ) - 1) := rfl

@[simp]
theorem alphaFactor_two (p : ℕ) : alphaFactor p 2 = -((p : ℤ) ^ 2 - 2 * p + 2) := rfl

/-- The `p`-factor `A_{a,c} = c(p^a, p^{2-c})` in the multiplicative eigenvalue expansion. -/
def pRamFactor (p a c : ℕ) : ℤ :=
  ZMod.intRamanujanSum (p ^ (2 - c)) (p ^ a : ℤ)

theorem pRamFactor_def (p a c : ℕ) :
    pRamFactor p a c = ZMod.intRamanujanSum (p ^ (2 - c)) (p ^ a : ℤ) := rfl

/-- The `q`-factor `B_{b,f} = c(q^b, q^{3-f})` in the multiplicative eigenvalue expansion. -/
def qRamFactor (q b f : ℕ) : ℤ :=
  ZMod.intRamanujanSum (q ^ (3 - f)) (q ^ b : ℤ)

theorem qRamFactor_def (q b f : ℕ) :
    qRamFactor q b f = ZMod.intRamanujanSum (q ^ (3 - f)) (q ^ b : ℤ) := rfl

/-- Even-`p`-exponent parity factor `Π_a = A_{a,0} + A_{a,2}`. -/
def piFactor (p a : ℕ) : ℤ :=
  pRamFactor p a 0 + pRamFactor p a 2

theorem piFactor_def (p a : ℕ) :
    piFactor p a = pRamFactor p a 0 + pRamFactor p a 2 := rfl

/-- Odd-`p`-exponent parity factor `Ξ_a = A_{a,1}`. -/
def xiFactor (p a : ℕ) : ℤ :=
  pRamFactor p a 1

theorem xiFactor_def (p a : ℕ) :
    xiFactor p a = pRamFactor p a 1 := rfl

/-- Even-`p`-exponent `q`-parity factor `Φ_b = B_{b,0} + B_{b,2}`. -/
def phiFactor (q b : ℕ) : ℤ :=
  qRamFactor q b 0 + qRamFactor q b 2

theorem phiFactor_def (q b : ℕ) :
    phiFactor q b = qRamFactor q b 0 + qRamFactor q b 2 := rfl

/-- Odd-`p`-exponent `q`-parity factor `Ψ_b = B_{b,1} + B_{b,3}`. -/
def psiFactor (q b : ℕ) : ℤ :=
  qRamFactor q b 1 + qRamFactor q b 3

theorem psiFactor_def (q b : ℕ) :
    psiFactor q b = qRamFactor q b 1 + qRamFactor q b 3 := rfl

/-- The closed-form bivariate energy polynomial for `ICG(p^2 q^3, D*)`:
`(5p^2 - 8p + 4)(q - 1)(3q^2 - 2q + 1) + (p - 1)(2p - 1)(q^3 - 2q^2 + 2q - 2)
  + (p^2 - 2p + 2)(q - 1)(q^2 + 1) + (p - 1)q^3`. -/
def closedFormEnergy (p q : ℕ) : ℤ :=
  (5 * (p : ℤ) ^ 2 - 8 * p + 4) * ((q : ℤ) - 1) * (3 * (q : ℤ) ^ 2 - 2 * q + 1) +
    ((p : ℤ) - 1) * (2 * p - 1) * ((q : ℤ) ^ 3 - 2 * (q : ℤ) ^ 2 + 2 * q - 2) +
    ((p : ℤ) ^ 2 - 2 * p + 2) * ((q : ℤ) - 1) * ((q : ℤ) ^ 2 + 1) +
    ((p : ℤ) - 1) * (q : ℤ) ^ 3

theorem closedFormEnergy_def (p q : ℕ) :
    closedFormEnergy p q =
      (5 * (p : ℤ) ^ 2 - 8 * p + 4) * ((q : ℤ) - 1) * (3 * (q : ℤ) ^ 2 - 2 * q + 1) +
        ((p : ℤ) - 1) * (2 * p - 1) * ((q : ℤ) ^ 3 - 2 * (q : ℤ) ^ 2 + 2 * q - 2) +
        ((p : ℤ) ^ 2 - 2 * p + 2) * ((q : ℤ) - 1) * ((q : ℤ) ^ 2 + 1) +
        ((p : ℤ) - 1) * (q : ℤ) ^ 3 := rfl

/-! ### 4. Intended-Domain Non-Vacuity Witnesses at `(p, q) = (3, 5)` -/

/-- At `(p, q) = (3, 5)`, `n = 3 ^ 2 * 5 ^ 3 = 1125` has `11` proper divisors and `dStar 3 5` is a
six-element proper divisor set with `closedFormEnergy 3 5 = 8200`. -/
theorem intendedDomain_witness_three_five :
    3 ^ 2 * 5 ^ 3 = 1125 ∧
      (3 ^ 2 * 5 ^ 3 : ℕ).properDivisors.card = 11 ∧
      (dStarFinset 3 5).card = 6 ∧
      closedFormEnergy 3 5 = 8200 := by
  refine ⟨by norm_num, ?_, ?_, by norm_num [closedFormEnergy_def]⟩
  · exact card_properDivisors_p2q3 (by decide) (by decide) (by decide)
  · exact card_dStarFinset (by decide) (by decide) (by decide)

end Papers.arxiv_2604_09491
