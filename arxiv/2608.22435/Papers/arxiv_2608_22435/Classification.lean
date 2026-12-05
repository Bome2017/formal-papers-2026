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

public import Papers.arxiv_2608_22435.Hyperbolic
public import Papers.arxiv_2608_22435.PrimePower
public import Papers.arxiv_2608_22435.Reality

import Mathlib.Algebra.Field.ZMod

/-!
# Arithmetically Elementary Quotients and Hyperbolic Invertible Parts `U(n)`

This module completes the classification results for the Marshall quotients
`M(n) = Papers.arxiv_2608_22435.MarshallQuotient n` (`n ≥ 1`) and their invertible-plus-zero
subsets `U(n) = Papers.arxiv_2608_22435.MarshallQuotient.unitPart n`:

1. **Arithmetically elementary quotients**: definition of `IsArithElementary n` (either the
   quotient relation on `M(n)` is equality, or `n` is prime) and proof that `M(n)` is
   arithmetically elementary if and only if `n ∣ 24` or `n` is prime.
2. **Hyperbolic unit-part hyperfields**: proof that `U(n)` is an induced hyperfield and hyperbolic
   if and only if `n` is a prime with `7 ≤ n`.
3. **Concrete classification witnesses**: joint non-degeneracy checks across `M(7)`, `M(9)`, and
   `M(24)`.

## Main declarations

- `Papers.arxiv_2608_22435.MarshallQuotient.IsArithElementary`,
  `Papers.arxiv_2608_22435.MarshallQuotient.isArithElementary_def`,
  `Papers.arxiv_2608_22435.MarshallQuotient.isArithElementary_iff`: predicate for arithmetically
  elementary quotients.
- `Papers.arxiv_2608_22435.MarshallQuotient.isArithElementary_iff_dvd_24_or_prime`:
  classification `IsArithElementary n ↔ n ∣ 24 ∨ Nat.Prime n` for `n ≥ 1`.
- `Papers.arxiv_2608_22435.MarshallQuotient.isHyperbolic_unitPart_of_prime_iff`,
  `Papers.arxiv_2608_22435.MarshallQuotient.isInducedHyperfield_and_isHyperbolic_unitPart_iff`,
  `Papers.arxiv_2608_22435.MarshallQuotient.isHyperfield_and_isHyperbolic_unitPart_iff`:
  classification of when the hyperfield `U(n)` is hyperbolic (`Nat.Prime n ∧ 7 ≤ n`).
- `Papers.arxiv_2608_22435.MarshallQuotient.classification_nondegenerate_witnesses`: concrete
  witnesses at `n = 7`, `n = 9`, and `n = 24`.

## Source correspondence

- Source paper: `new-version.tex` (`arXiv:2608.22435`):
  - `\label{defn:arith-elementary}`:
    `Papers.arxiv_2608_22435.MarshallQuotient.IsArithElementary`.
  - `\label{teo:arith-elementary}`:
    `Papers.arxiv_2608_22435.MarshallQuotient.isArithElementary_iff_dvd_24_or_prime`.
  - `\label{cor:unit-hyp}`:
    `Papers.arxiv_2608_22435.MarshallQuotient.isHyperbolic_unitPart_of_prime_iff`,
    `Papers.arxiv_2608_22435.MarshallQuotient.isInducedHyperfield_and_isHyperbolic_unitPart_iff`,
    `Papers.arxiv_2608_22435.MarshallQuotient.isHyperfield_and_isHyperbolic_unitPart_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_22435.MarshallQuotient

/-! ### Section 1: Arithmetically Elementary Quotients -/

/-- A Marshall quotient `M(n)` is arithmetically elementary if either its quotient relation is
equality (`mk n` is injective, so `M(n)` is the ordinary ring `ZMod n`) or `n` is prime (so `M(n)`
is the square-class quotient of a finite field). -/
def IsArithElementary (n : ℕ) : Prop :=
  (∀ a b : ZMod n, mk n a = mk n b ↔ a = b) ∨ Nat.Prime n

/-- Definitional unfolding of `MarshallQuotient.IsArithElementary`. -/
lemma isArithElementary_def (n : ℕ) :
    IsArithElementary n = ((∀ a b : ZMod n, mk n a = mk n b ↔ a = b) ∨ Nat.Prime n) := rfl

/-- Characterization of `MarshallQuotient.IsArithElementary`. -/
@[grind =] lemma isArithElementary_iff {n : ℕ} :
    IsArithElementary n ↔ (∀ a b : ZMod n, mk n a = mk n b ↔ a = b) ∨ Nat.Prime n := Iff.rfl

/-- For `n ≥ 1`, `M(n)` is arithmetically elementary if and only if `n ∣ 24` or `n` is prime. -/
theorem isArithElementary_iff_dvd_24_or_prime (n : ℕ) [NeZero n] :
    IsArithElementary n ↔ n ∣ 24 ∨ Nat.Prime n := by
  have htriv : (∀ a b : ZMod n, mk n a = mk n b ↔ a = b) ↔ n ∣ 24 :=
    (tfae_trivial_quotient n).out 1 4
  rw [isArithElementary_iff, htriv]

/-! ### Section 2: Hyperbolic Unit-Part Hyperfields -/

private noncomputable def unitPartEquivUniv {n : ℕ} (huniv : unitPart n = Set.univ)
    (hS : Multiring.IsSubmultiring (unitPart n)) :
    KrasnerEquiv hS.toSubmultiring (MarshallQuotient n) where
  toFun := Subtype.val
  invFun q := ⟨q, by change q ∈ unitPart n; rw [huniv]; exact Set.mem_univ q⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_zero' := rfl
  image_hadd' x y := by
    have hcoe : (Subtype.val : hS.toSubmultiring → MarshallQuotient n) =
        ⇑hS.toSubmultiring.subtypeHom := rfl
    rw [hcoe, hS.toSubmultiring.subtypeHom.image_hadd, hS.toSubmultiring.subtypeHom_apply,
      hS.toSubmultiring.subtypeHom_apply]
  map_mul' _ _ := rfl

private lemma unitPart_eq_univ_of_prime {p : ℕ} (hp : Nat.Prime p) :
    unitPart p = Set.univ := by
  have : Fact p.Prime := ⟨hp⟩
  refine Set.eq_univ_iff_forall.mpr (MarshallQuotient.ind fun a ↦ ?_)
  rw [mem_unitPart_mk_iff]
  rcases eq_or_ne a 0 with rfl | ha
  · exact .inr rfl
  · exact .inl ha.isUnit

/-- When `p` is prime, the induced hyperfield `U(p)` is hyperbolic if and only if `7 ≤ p`. -/
theorem isHyperbolic_unitPart_of_prime_iff {p : ℕ} (hp : Nat.Prime p)
    (hS : Multiring.IsSubmultiring (unitPart p)) :
    Multiring.IsHyperbolic hS.toSubmultiring ↔ 7 ≤ p := by
  let e := unitPartEquivUniv (unitPart_eq_univ_of_prime hp) hS
  exact (e.isHyperbolic_iff rfl).trans (isHyperbolic_prime_iff hp)

/-- For `n ≥ 1`, `U(n)` is an induced hyperfield and hyperbolic if and only if `n` is a prime with
`7 ≤ n`. -/
theorem isInducedHyperfield_and_isHyperbolic_unitPart_iff (n : ℕ) [NeZero n] :
    (Multiring.IsInducedHyperfield (unitPart n) ∧
      ∃ hS : Multiring.IsSubmultiring (unitPart n), Multiring.IsHyperbolic hS.toSubmultiring) ↔
      Nat.Prime n ∧ 7 ≤ n := by
  constructor
  · rintro ⟨hHF, hS, hhyp⟩
    have hp : Nat.Prime n := (isInducedHyperfield_unitPart_iff n).mp hHF
    exact ⟨hp, (isHyperbolic_unitPart_of_prime_iff hp hS).mp hhyp⟩
  · rintro ⟨hp, hp7⟩
    have hHF : Multiring.IsInducedHyperfield (unitPart n) :=
      (isInducedHyperfield_unitPart_iff n).mpr hp
    refine ⟨hHF, hHF.1, (isHyperbolic_unitPart_of_prime_iff hp hHF.1).mpr hp7⟩

/-- For `n ≥ 1`, `U(n)` carries an induced `KrasnerHyperfield` structure (extending the induced
submultiring operations) that is hyperbolic if and only if `n` is a prime with `7 ≤ n`. -/
theorem isHyperfield_and_isHyperbolic_unitPart_iff (n : ℕ) [NeZero n] :
    (∃ hS : Multiring.IsSubmultiring (unitPart n),
      (∃ hK : KrasnerHyperfield hS.toSubmultiring,
        hK.toHyperAdd = (inferInstance : HyperAdd hS.toSubmultiring) ∧
          hK.toZero = (inferInstance : Zero hS.toSubmultiring) ∧
          hK.toOne = (inferInstance : One hS.toSubmultiring) ∧
          hK.toNeg = (inferInstance : Neg hS.toSubmultiring) ∧
          hK.toMul = (inferInstance : Mul hS.toSubmultiring)) ∧
        Multiring.IsHyperbolic hS.toSubmultiring) ↔
      Nat.Prime n ∧ 7 ≤ n := by
  constructor
  · rintro ⟨hS, hK, hhyp⟩
    have hp : Nat.Prime n := (isHyperfieldSubmultiring_unitPart_iff n).mp ⟨hS, hK⟩
    exact ⟨hp, (isHyperbolic_unitPart_of_prime_iff hp hS).mp hhyp⟩
  · rintro ⟨hp, hp7⟩
    obtain ⟨hS, hK⟩ := (isHyperfieldSubmultiring_unitPart_iff n).mpr hp
    exact ⟨hS, hK, (isHyperbolic_unitPart_of_prime_iff hp hS).mpr hp7⟩

/-! ### Section 3: Non-Degenerate Classification Witnesses -/

/-- Non-degenerate classification witnesses across `n = 7`, `n = 9`, and `n = 24`:
`M(7)` is arithmetically elementary, hyperbolic, non-real-reduced, non-formally-real, and `U(7)`
is a hyperbolic non-real-reduced induced hyperfield; `M(9)` is neither arithmetically elementary nor
hyperbolic and `U(9)` is not a submultiring; `M(24)` is trivial (`≃ ZMod 24`) and non-hyperbolic.
-/
theorem classification_nondegenerate_witnesses :
    (IsArithElementary 7 ∧ Multiring.IsHyperbolic (MarshallQuotient 7) ∧
      ¬ Multiring.IsRealReduced (MarshallQuotient 7) ∧
      ¬ Multiring.IsFormallyReal (MarshallQuotient 7) ∧
      Multiring.IsInducedHyperfield (unitPart 7) ∧
      (∃ hS : Multiring.IsSubmultiring (unitPart 7), Multiring.IsHyperbolic hS.toSubmultiring) ∧
      ¬ ∃ hS : Multiring.IsSubmultiring (unitPart 7),
        ∃ hK : KrasnerHyperfield hS.toSubmultiring,
          hK.toHyperAdd = (inferInstance : HyperAdd hS.toSubmultiring) ∧
            hK.toZero = (inferInstance : Zero hS.toSubmultiring) ∧
            hK.toOne = (inferInstance : One hS.toSubmultiring) ∧
            hK.toNeg = (inferInstance : Neg hS.toSubmultiring) ∧
            hK.toMul = (inferInstance : Mul hS.toSubmultiring) ∧
            @KrasnerHyperfield.IsRealReduced hS.toSubmultiring hK) ∧
      (¬ IsArithElementary 9 ∧ ¬ Multiring.IsHyperbolic (MarshallQuotient 9) ∧
        ¬ Multiring.IsSubmultiring (unitPart 9)) ∧
      (IsArithElementary 24 ∧
        Nonempty (KrasnerEquiv (MarshallQuotient 24) (DiscreteHyper (ZMod 24))) ∧
        ¬ Multiring.IsHyperbolic (MarshallQuotient 24)) := by
  refine ⟨⟨(isArithElementary_iff_dvd_24_or_prime 7).mpr (.inr (by decide)),
      (isHyperbolic_iff 7).mpr (by decide), not_isRealReduced 7,
      not_isFormallyReal (by decide), ?_, ?_, not_isInducedRealReducedHyperfield_unitPart 7⟩,
    ⟨?_, ?_, ?_⟩,
    ⟨(isArithElementary_iff_dvd_24_or_prime 24).mpr (.inl (dvd_refl 24)),
      ⟨discreteEquivOfDvd24 (dvd_refl 24)⟩, ?_⟩⟩
  · exact (isInducedHyperfield_unitPart_iff 7).mpr (by decide)
  · obtain ⟨_, hS, hhyp⟩ :=
      (isInducedHyperfield_and_isHyperbolic_unitPart_iff 7).mpr ⟨by decide, by decide⟩
    exact ⟨hS, hhyp⟩
  · rw [isArithElementary_iff_dvd_24_or_prime 9]; decide
  · rw [isHyperbolic_iff 9]; decide
  · rw [isSubmultiring_unitPart_iff 9]; decide
  · rw [isHyperbolic_iff 24]; decide

end Papers.arxiv_2608_22435.MarshallQuotient

end
