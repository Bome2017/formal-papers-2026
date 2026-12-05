module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Himaghna Roy Choudhury, Shicheng Wei,
   "Prime Quadruplets and Jump Conditions on Arithmetic Functions", arXiv:2606.10331,
   https://arxiv.org/abs/2606.10331. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Divisor.CompositeSequence.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.AlmostPrime
public import Mathlib.NumberTheory.ArithmeticFunction.Misc

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Definitions and Jump-Condition Predicate (`arXiv:2606.10331`)

Foundational predicates and open conjectures for Himaghna Roy Choudhury and Shicheng Wei,
*Prime Quadruplets and Jump Conditions on Arithmetic Functions* (`arXiv:2606.10331`, Section 1
and Section 2).

## Main declarations

- `Papers.arxiv_2606_10331.SatisfiesJumpConditions`,
  `Papers.arxiv_2606_10331.satisfiesJumpConditions_def`,
  `Papers.arxiv_2606_10331.satisfiesJumpConditions_iff`,
  `Papers.arxiv_2606_10331.satisfiesJumpConditions_iff_tsub`: simultaneous jump conditions
  `φ(n + 12) = φ(n) + 12` and `σ(n + 12) = σ(n) + 12`.
- `Papers.arxiv_2606_10331.IsCompositeJumpSolution`,
  `Papers.arxiv_2606_10331.isCompositeJumpSolution_def`,
  `Papers.arxiv_2606_10331.isCompositeJumpSolution_iff`: composite natural numbers `n`
  (`Nat.IsComposite n`, equivalently `n ≥ 4` non-prime) satisfying both jump conditions.
- `Papers.arxiv_2606_10331.IsPrimeQuadruplet`,
  `Papers.arxiv_2606_10331.isPrimeQuadruplet_def`,
  `Papers.arxiv_2606_10331.isPrimeQuadruplet_iff`,
  `Papers.arxiv_2606_10331.IsPrimeQuadruplet.five_le`,
  `Papers.arxiv_2606_10331.IsPrimeQuadruplet.five_or_modEq_eleven_mod_thirty`: prime
  quadruplets `(p, p + 2, p + 6, p + 8)` and residue/lower-bound consequences.
- `Papers.arxiv_2606_10331.McCranieConjecture`,
  `Papers.arxiv_2606_10331.mcCranieConjecture_def`,
  `Papers.arxiv_2606_10331.mcCranieConjecture_iff`: McCranie's open conjecture that every
  composite solution has the form `n = p * (p + 8)` for a prime quadruplet with `p ≥ 5`.
- `Papers.arxiv_2606_10331.StephanResidueConjecture`,
  `Papers.arxiv_2606_10331.PrimeQuadrupletsInfinite`,
  `Papers.arxiv_2606_10331.primeQuadrupletsInfinite_def`,
  `Papers.arxiv_2606_10331.primeQuadrupletsInfinite_iff`: Stephan's corrected `65 mod 72`
  residue statement and the Hardy–Littlewood `k = 4` infinitude statement for prime quadruplets.
- Minimality, non-redundancy, and benchmark witnesses
  (`smallest_isCompositeJumpSolution_65`, `isCompositeJumpSolution_65`,
  `satisfiesJumpConditions_prime_add_twelve`, `isComposite_totient_jump_not_sigma_45`,
  `not_stephan_printed_64_mod_72`, `(5, 7, 11, 13)`, `(11, 13, 17, 19)`).

## Source correspondence

- `main.tex` (`arXiv:2606.10331`, `\label{sec:intro}` and
  `\label{sec:semiprime-char}`):
  - Eq. `\eqref{eq:stephan33}` (corrected `65 mod 72`) and smallest solution `n = 65`:
    `Papers.arxiv_2606_10331.StephanResidueConjecture`,
    `Papers.arxiv_2606_10331.smallest_isCompositeJumpSolution_65`,
    `Papers.arxiv_2606_10331.isCompositeJumpSolution_65`,
    `Papers.arxiv_2606_10331.not_stephan_printed_64_mod_72`.
  - Conjecture `\ref{McCranie}`:
    `Papers.arxiv_2606_10331.McCranieConjecture`.
  - Section 2 Definition 2.1 (prime quadruplet):
    `Papers.arxiv_2606_10331.IsPrimeQuadruplet`.
  - Prime quadruplet OEIS `A007530` and sanity/non-redundancy witnesses:
    `Papers.arxiv_2606_10331.satisfiesJumpConditions_5_not_composite`,
    `Papers.arxiv_2606_10331.satisfiesJumpConditions_prime_add_twelve`,
    `Papers.arxiv_2606_10331.isComposite_totient_jump_not_sigma_45`,
    `Papers.arxiv_2606_10331.isPrimeQuadruplet_5`,
    `Papers.arxiv_2606_10331.isPrimeQuadruplet_11`.

## Formalization Notes

None (the authors themselves note Stephan's `64 mod 72` typographical error in Eq.
`\eqref{eq:stephan33}` and repair it to `65 mod 72`).
-/

@[expose] public section

namespace Papers.arxiv_2606_10331

open ArithmeticFunction Nat
open scoped ArithmeticFunction.sigma

/-! ### 1. Simultaneous Jump Conditions and Composite Solutions -/

/-- A natural number `n` satisfies the simultaneous jump conditions when
`Nat.totient (n + 12) = Nat.totient n + 12` and
`ArithmeticFunction.sigma 1 (n + 12) = ArithmeticFunction.sigma 1 n + 12`. -/
def SatisfiesJumpConditions (n : ℕ) : Prop :=
  φ (n + 12) = φ n + 12 ∧ σ 1 (n + 12) = σ 1 n + 12

/-- Definitional equality for `SatisfiesJumpConditions`. -/
lemma satisfiesJumpConditions_def (n : ℕ) :
    SatisfiesJumpConditions n =
      (φ (n + 12) = φ n + 12 ∧ σ 1 (n + 12) = σ 1 n + 12) :=
  rfl

/-- Unfolding equivalence for `SatisfiesJumpConditions`. -/
@[simp, grind =]
theorem satisfiesJumpConditions_iff {n : ℕ} :
    SatisfiesJumpConditions n ↔
      φ (n + 12) = φ n + 12 ∧ σ 1 (n + 12) = σ 1 n + 12 :=
  Iff.rfl

/-- Subtraction form of `SatisfiesJumpConditions` in `ℕ` (exact since `12 ≠ 0`). -/
theorem satisfiesJumpConditions_iff_tsub {n : ℕ} :
    SatisfiesJumpConditions n ↔
      φ (n + 12) - φ n = 12 ∧ σ 1 (n + 12) - σ 1 n = 12 := by
  rw [satisfiesJumpConditions_iff]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, by omega⟩

/-- Decidability of `SatisfiesJumpConditions` on `ℕ`. -/
instance instDecidablePredSatisfiesJumpConditions :
    DecidablePred SatisfiesJumpConditions :=
  fun n ↦ decidable_of_iff
    (φ (n + 12) = φ n + 12 ∧ σ 1 (n + 12) = σ 1 n + 12)
    satisfiesJumpConditions_iff.symm

/-- `n` is a composite jump solution when `n` is composite (`1 < n` and `¬ n.Prime`, so `n ≥ 4`)
and satisfies both simultaneous jump conditions. -/
def IsCompositeJumpSolution (n : ℕ) : Prop :=
  PaperLib.Nat.IsComposite n ∧ SatisfiesJumpConditions n

/-- Definitional equality for `IsCompositeJumpSolution`. -/
lemma isCompositeJumpSolution_def (n : ℕ) :
    IsCompositeJumpSolution n = (PaperLib.Nat.IsComposite n ∧ SatisfiesJumpConditions n) :=
  rfl

/-- Unfolding equivalence for `IsCompositeJumpSolution`. -/
@[simp, grind =]
theorem isCompositeJumpSolution_iff {n : ℕ} :
    IsCompositeJumpSolution n ↔ PaperLib.Nat.IsComposite n ∧ SatisfiesJumpConditions n :=
  Iff.rfl

/-- Decidability of `IsCompositeJumpSolution` on `ℕ`. -/
instance instDecidablePredIsCompositeJumpSolution :
    DecidablePred IsCompositeJumpSolution :=
  fun n ↦ decidable_of_iff
    (PaperLib.Nat.IsComposite n ∧ SatisfiesJumpConditions n)
    isCompositeJumpSolution_iff.symm

/-- Every composite jump solution satisfies `4 ≤ n`. -/
theorem IsCompositeJumpSolution.four_le {n : ℕ} (hn : IsCompositeJumpSolution n) :
    4 ≤ n :=
  hn.1.four_le

/-- Every composite jump solution satisfies `PaperLib.Nat.IsComposite n`. -/
theorem IsCompositeJumpSolution.isComposite {n : ℕ}
    (hn : IsCompositeJumpSolution n) : PaperLib.Nat.IsComposite n :=
  hn.1

/-- Every composite jump solution satisfies `SatisfiesJumpConditions n`. -/
theorem IsCompositeJumpSolution.satisfiesJumpConditions {n : ℕ}
    (hn : IsCompositeJumpSolution n) : SatisfiesJumpConditions n :=
  hn.2

/-- Every composite jump solution satisfies `φ (n + 12) = φ n + 12`. -/
theorem IsCompositeJumpSolution.totient_jump {n : ℕ}
    (hn : IsCompositeJumpSolution n) : φ (n + 12) = φ n + 12 :=
  hn.2.1

/-- Every composite jump solution satisfies `σ 1 (n + 12) = σ 1 n + 12`. -/
theorem IsCompositeJumpSolution.sigma_jump {n : ℕ}
    (hn : IsCompositeJumpSolution n) : σ 1 (n + 12) = σ 1 n + 12 :=
  hn.2.2

/-! ### 2. Prime Quadruplets and Open Conjectures -/

/-- A prime quadruplet starting at `p` means that `p`, `p + 2`, `p + 6`, and `p + 8` are all
prime. -/
def IsPrimeQuadruplet (p : ℕ) : Prop :=
  p.Prime ∧ (p + 2).Prime ∧ (p + 6).Prime ∧ (p + 8).Prime

/-- Definitional equality for `IsPrimeQuadruplet`. -/
lemma isPrimeQuadruplet_def (p : ℕ) :
    IsPrimeQuadruplet p =
      (p.Prime ∧ (p + 2).Prime ∧ (p + 6).Prime ∧ (p + 8).Prime) :=
  rfl

/-- Unfolding equivalence for `IsPrimeQuadruplet`. -/
@[simp, grind =]
theorem isPrimeQuadruplet_iff {p : ℕ} :
    IsPrimeQuadruplet p ↔
      p.Prime ∧ (p + 2).Prime ∧ (p + 6).Prime ∧ (p + 8).Prime :=
  Iff.rfl

/-- Decidability of `IsPrimeQuadruplet` on `ℕ`. -/
instance instDecidablePredIsPrimeQuadruplet : DecidablePred IsPrimeQuadruplet :=
  fun p ↦ decidable_of_iff
    (p.Prime ∧ (p + 2).Prime ∧ (p + 6).Prime ∧ (p + 8).Prime)
    isPrimeQuadruplet_iff.symm

/-- Every prime quadruplet `(p, p + 2, p + 6, p + 8)` automatically satisfies `5 ≤ p`. -/
theorem IsPrimeQuadruplet.five_le {p : ℕ} (hp : IsPrimeQuadruplet p) : 5 ≤ p := by
  rcases hp with ⟨hp0, hp2, hp6, _⟩
  by_contra hlt
  push Not at hlt
  have h2le : 2 ≤ p := hp0.two_le
  interval_cases p
  · exact absurd hp2 (by decide)
  · exact absurd hp6 (by decide)
  · exact absurd hp0 (by decide)

/-- Every prime quadruplet starting at `p` yields an odd prime `p ≥ 5`. -/
theorem IsPrimeQuadruplet.two_lt {p : ℕ} (hp : IsPrimeQuadruplet p) : 2 < p :=
  lt_of_lt_of_le (by decide : 2 < 5) hp.five_le

/-- Every prime quadruplet yields a squarefree semiprime product `n = p * (p + 8)` (so in
particular `p * (p + 8)` is composite). -/
theorem IsPrimeQuadruplet.isComposite_mul {p : ℕ} (hp : IsPrimeQuadruplet p) :
    PaperLib.Nat.IsComposite (p * (p + 8)) :=
  PaperLib.Nat.isComposite_of_mul hp.1.one_lt hp.2.2.2.one_lt

/-- Every prime quadruplet yields a semiprime `p * (p + 8)`. -/
theorem IsPrimeQuadruplet.isSemiprime_mul {p : ℕ} (hp : IsPrimeQuadruplet p) :
    (p * (p + 8)).IsSemiprime :=
  hp.1.mul_isAlmostPrime_two hp.2.2.2

/-- Every prime quadruplet yields a squarefree product `p * (p + 8)`. -/
theorem IsPrimeQuadruplet.squarefree_mul {p : ℕ} (hp : IsPrimeQuadruplet p) :
    Squarefree (p * (p + 8)) := by
  refine Nat.squarefree_mul_iff.mpr ⟨?_, hp.1.squarefree, hp.2.2.2.squarefree⟩
  exact (Nat.coprime_primes hp.1 hp.2.2.2).mpr (by omega)

/-- Every prime quadruplet yields a squarefree semiprime `n + 12 = (p + 2) * (p + 6)`. -/
theorem IsPrimeQuadruplet.squarefree_add_twelve {p : ℕ} (hp : IsPrimeQuadruplet p) :
    Squarefree (p * (p + 8) + 12) := by
  have hmul : p * (p + 8) + 12 = (p + 2) * (p + 6) := by ring
  rw [hmul]
  refine Nat.squarefree_mul_iff.mpr ⟨?_, hp.2.1.squarefree, hp.2.2.1.squarefree⟩
  exact (Nat.coprime_primes hp.2.1 hp.2.2.1).mpr (by omega)

/-- Every prime quadruplet `(p, p + 2, p + 6, p + 8)` starts either at `p = 5` or at
`p % 30 = 11`. -/
theorem IsPrimeQuadruplet.five_or_modEq_eleven_mod_thirty {p : ℕ} (hp : IsPrimeQuadruplet p) :
    p = 5 ∨ p % 30 = 11 := by
  have hp5 : 5 ≤ p := hp.five_le
  rcases eq_or_ne p 5 with rfl | hne5
  · exact Or.inl rfl
  · right
    have hp_gt5 : 5 < p := lt_of_le_of_ne hp5 hne5.symm
    rcases hp with ⟨hp0, hp2, hp6, hp8⟩
    have hmod2 : p % 2 = 1 := hp0.eq_two_or_odd.resolve_left (by omega)
    have hmod3 : p % 3 = 2 := by
      have h0 : p % 3 ≠ 0 := fun h ↦ by
        rcases hp0.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h) with h' | h' <;> omega
      have h1 : p % 3 ≠ 1 := fun h ↦ by
        rcases hp2.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero (by omega)) with
          h' | h' <;> omega
      omega
    have hmod5 : p % 5 = 1 := by
      have h0 : p % 5 ≠ 0 := fun h ↦ by
        rcases hp0.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero h) with h' | h' <;> omega
      have h3 : p % 5 ≠ 3 := fun h ↦ by
        rcases hp2.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero (by omega)) with
          h' | h' <;> omega
      have h4 : p % 5 ≠ 4 := fun h ↦ by
        rcases hp6.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero (by omega)) with
          h' | h' <;> omega
      have h2 : p % 5 ≠ 2 := fun h ↦ by
        rcases hp8.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero (by omega)) with
          h' | h' <;> omega
      omega
    omega

/-- McCranie's open conjecture: every composite integer `n` satisfying both simultaneous jump
conditions has the form `n = p * (p + 8)` where `(p, p + 2, p + 6, p + 8)` is a prime quadruplet
with `p ≥ 5`. -/
def McCranieConjecture : Prop :=
  ∀ n : ℕ, IsCompositeJumpSolution n →
    ∃ p : ℕ, 5 ≤ p ∧ IsPrimeQuadruplet p ∧ n = p * (p + 8)

/-- Definitional equality for `McCranieConjecture`. -/
lemma mcCranieConjecture_def :
    McCranieConjecture =
      (∀ n : ℕ, IsCompositeJumpSolution n →
        ∃ p : ℕ, 5 ≤ p ∧ IsPrimeQuadruplet p ∧ n = p * (p + 8)) :=
  rfl

/-- Unfolding equivalence for `McCranieConjecture`. -/
@[simp, grind =]
theorem mcCranieConjecture_iff :
    McCranieConjecture ↔
      ∀ n : ℕ, IsCompositeJumpSolution n →
        ∃ p : ℕ, 5 ≤ p ∧ IsPrimeQuadruplet p ∧ n = p * (p + 8) :=
  Iff.rfl

/-- Stephan's corrected residue claim: every composite jump solution satisfies `n ≡ 65 [MOD 72]`. -/
def StephanResidueConjecture : Prop :=
  ∀ n : ℕ, IsCompositeJumpSolution n → n ≡ 65 [MOD 72]

/-- Definitional equality for `StephanResidueConjecture`. -/
lemma stephanResidueConjecture_def :
    StephanResidueConjecture = (∀ n : ℕ, IsCompositeJumpSolution n → n ≡ 65 [MOD 72]) :=
  rfl

/-- Unfolding equivalence for `StephanResidueConjecture`. -/
@[simp, grind =]
theorem stephanResidueConjecture_iff :
    StephanResidueConjecture ↔ ∀ n : ℕ, IsCompositeJumpSolution n → n ≡ 65 [MOD 72] :=
  Iff.rfl

/-- The Hardy–Littlewood prime `4`-tuple infinitude statement for prime quadruplets: there are
infinitely many `p : ℕ` with `IsPrimeQuadruplet p`. -/
def PrimeQuadrupletsInfinite : Prop :=
  Set.Infinite {p : ℕ | IsPrimeQuadruplet p}

/-- Definitional equality for `PrimeQuadrupletsInfinite`. -/
lemma primeQuadrupletsInfinite_def :
    PrimeQuadrupletsInfinite = Set.Infinite {p : ℕ | IsPrimeQuadruplet p} :=
  rfl

/-- Unfolding equivalence for `PrimeQuadrupletsInfinite`. -/
@[simp, grind =]
theorem primeQuadrupletsInfinite_iff :
    PrimeQuadrupletsInfinite ↔ Set.Infinite {p : ℕ | IsPrimeQuadruplet p} :=
  Iff.rfl

/-- Unfolding characterization of `PrimeQuadrupletsInfinite` via unbounded existence. -/
theorem primeQuadrupletsInfinite_iff_forall :
    PrimeQuadrupletsInfinite ↔ ∀ N : ℕ, ∃ p : ℕ, N ≤ p ∧ IsPrimeQuadruplet p :=
  Set.infinite_iff_exists_gt.trans
    ⟨fun h N ↦ let ⟨p, hp, hlt⟩ := h N; ⟨p, hlt.le, hp⟩,
     fun h N ↦ let ⟨p, hle, hp⟩ := h (N + 1); ⟨p, hp, by omega⟩⟩

/-! ### 3. Concrete Non-Vacuity and Sanity Witnesses -/

/-- Smallest composite jump solution `n = 65 = 5 * 13`, with `φ(65) = 48`, `φ(77) = 60`,
`σ(65) = 84`, and `σ(77) = 96`. -/
theorem isCompositeJumpSolution_65 : IsCompositeJumpSolution 65 := by
  decide

/-- Every composite integer `n < 65` fails the simultaneous jump conditions, confirming that `65`
is the smallest composite jump solution. -/
theorem smallest_isCompositeJumpSolution_65 : ∀ n < 65, ¬ IsCompositeJumpSolution n := by
  decide

/-- Any prime `p` for which `p + 12` is also prime satisfies the simultaneous jump conditions,
showing why compositeness is required in `IsCompositeJumpSolution` and `McCranieConjecture`. -/
theorem satisfiesJumpConditions_prime_add_twelve {p : ℕ} (hp : p.Prime)
    (hp12 : (p + 12).Prime) : SatisfiesJumpConditions p := by
  have hsig (t : ℕ) (ht : t.Prime) : σ 1 t = t + 1 := by
    rw [ArithmeticFunction.sigma_one_apply, ht.divisors,
      Finset.sum_pair ht.ne_one.symm, add_comm]
  rw [satisfiesJumpConditions_iff, Nat.totient_prime hp, Nat.totient_prime hp12,
    hsig p hp, hsig (p + 12) hp12]
  have hp1 : 1 ≤ p := hp.one_le
  omega

/-- Composite non-redundancy witness: `n = 45` is composite and satisfies `φ(45 + 12) = φ(45) + 12`,
yet fails `σ(45 + 12) = σ(45) + 12`. -/
theorem isComposite_totient_jump_not_sigma_45 :
    PaperLib.Nat.IsComposite 45 ∧ φ (45 + 12) = φ 45 + 12 ∧ σ 1 (45 + 12) ≠ σ 1 45 + 12 := by
  decide

/-- The prime `n = 5` satisfies both jump conditions (`φ(17) = φ(5) + 12` and
`σ(17) = σ(5) + 12`) yet is not composite, demonstrating why compositeness is required in
`McCranieConjecture`. -/
theorem satisfiesJumpConditions_5_not_composite :
    SatisfiesJumpConditions 5 ∧ ¬ IsCompositeJumpSolution 5 := by
  decide

/-- Negative witness: `4` is composite but fails the jump conditions. -/
theorem not_isCompositeJumpSolution_4 : ¬ IsCompositeJumpSolution 4 := by
  decide

/-- Refutation of the literal printed `64 mod 72` residue typo using the composite solution
`n = 65`. -/
theorem not_stephan_printed_64_mod_72 :
    ¬ (∀ n : ℕ, IsCompositeJumpSolution n → n ≡ 64 [MOD 72]) := by
  intro h
  exact absurd (h 65 isCompositeJumpSolution_65) (by decide)

/-- Positive prime quadruplet witness: `(5, 7, 11, 13)`. -/
theorem isPrimeQuadruplet_5 : IsPrimeQuadruplet 5 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Positive prime quadruplet witness: `(11, 13, 17, 19)`. -/
theorem isPrimeQuadruplet_11 : IsPrimeQuadruplet 11 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Negative witness: `p = 3` does not start a prime quadruplet because `3 + 6 = 9` is not prime. -/
theorem not_isPrimeQuadruplet_3 : ¬ IsPrimeQuadruplet 3 := by
  decide

/-- Negative witness: `p = 7` does not start a prime quadruplet because `7 + 2 = 9` is not prime. -/
theorem not_isPrimeQuadruplet_7 : ¬ IsPrimeQuadruplet 7 := by
  decide

end Papers.arxiv_2606_10331
