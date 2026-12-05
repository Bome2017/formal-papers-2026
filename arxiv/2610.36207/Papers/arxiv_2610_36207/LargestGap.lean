/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Carter, Kevin O'Bryant, Terence Tao,
   "On the diameter and distribution of Sidon sets", arXiv:2610.36207,
   https://arxiv.org/abs/2610.36207. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_36207.GapBounds
public import Papers.arxiv_2610_36207.LowerBounds

/-!
# Largest-Gap Bounds and Open Distribution Conjectures for Dense $\gamma$-Golomb Rulers

Formalization of the maximum-gap upper bounds for dense $\gamma$-Golomb rulers and the open
distribution conjectures from `main.tex` (`arXiv:2610.36207`),
verified under standard Lean axioms:

* Unconditional WT-triple maximum-gap bound `maxGap_le_of_isWTTriple`, strong WT-triple largest-gap
  theorem `maxGap_le_of_isStrongWTTriple`, and explicit `(4 - b)`
  corollary `maxGap_le_four_sub`.
* Open conjectures sharpening the uniform-distribution and maximum-gap constants by `√2` (`conjud`)
  and positing superlinear `k^{3/2}` lower bounds on the maximum adjacent gap, together with
  `_def` and `@[simp]` `_iff` API lemmas.

## Main declarations

* `Papers.arxiv_2610_36207.four_le_sqrt_eight_mul_add_of_isWTTriple`: universal lower bound
  `4 ≤ √(8 * β * (α + υ))` for every WT-triple `(υ, α, β)`.
* `Papers.arxiv_2610_36207.maxGap_le_of_isWTTriple`: unconditional maximum-gap upper bound for
  any WT-triple `(υ, α, β)`.
* `Papers.arxiv_2610_36207.maxGap_le_of_isStrongWTTriple`: maximum-gap upper bound under the
  cardinality threshold of `\label{thm:Largest Gap}`.
* `Papers.arxiv_2610_36207.maxGap_le_four_sub`: unconditional `(4 - b) * k^{3/2} / γ + 2`
  maximum-gap bound.
* `Papers.arxiv_2610_36207.StrongWTTripleUniformDistribConjecture`,
  `Papers.arxiv_2610_36207.StrongWTTripleMaxGapConjecture`,
  `Papers.arxiv_2610_36207.DenseGolombMaxGapLowerBoundConjecture`: open distribution conjectures
  as `Prop` predicates with untagged `_def` and `@[simp]` `_iff` characterizations.

## Source correspondence

Corresponds to Corollary `\label{cor:largest gap}` (`main.tex` lines 349–353, Section
`\label{sec:introduction}`), Theorem `\label{thm:Largest Gap}` (`main.tex` lines 510–514, Section
`\label{sec:applications}`), and the open distribution conjectures in Sections
`\label{sec:applications}` (`conjud`, `main.tex` lines 965–970) and `\label{sec:questions}`
(`main.tex` lines 1319–1325) of `main.tex` (`arXiv:2610.36207`).

## Formalization Notes

* In the proof of `\label{thm:Largest Gap}` (`main.tex` lines 948–951), the sum of the two
  stretching deficits has sign `2 + a_k - g` rather than `2 + a_k + g`. Combining the
  unconditional two-table bound `maxGap_le_two_mul_sqrt_two_sub` with
  `IsWTTriple.two_le_add_mul` yields the stated bound unconditionally for every WT-triple
  (and in particular under the hypotheses of `\label{thm:Largest Gap}`).
-/

public section

namespace Papers.arxiv_2610_36207

open Finset
open scoped Finset

section LargestGap

/-- Every WT-triple `(υ, α, β)` satisfies `4 ≤ √(8 * β * (α + υ))`, so `0 < √(8 * β * (α + υ)) - b`
whenever `b < 4` (and in particular across the entire non-vacuous density regime `b ≤ 2`). -/
theorem four_le_sqrt_eight_mul_add_of_isWTTriple {υ α β : ℝ} (hWT : IsWTTriple υ α β) :
    (4 : ℝ) ≤ Real.sqrt (8 * β * (α + υ)) :=
  Real.le_sqrt_of_sq_le (by linarith [IsWTTriple.two_le_add_mul hWT])

private lemma two_mul_sqrt_two_le_four : 2 * Real.sqrt 2 ≤ (4 : ℝ) := by
  have hsq : (2 * Real.sqrt 2) ^ 2 ≤ (4 : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  nlinarith [Real.sqrt_nonneg 2]

/-- **Unconditional WT-triple maximum-gap bound**: for any `γ ≥ 1`, any WT-triple `(υ, α, β)`,
and any `γ`-Golomb ruler `A : Finset ℤ` with `(addDiam A : ℝ) ≤ (#A ^ 2 - b * #A ^ (3 / 2)) / γ`,
one has `(maxGap A : ℝ) ≤ (√(8 * β * (α + υ)) - b) * #A ^ (3 / 2) / γ + 2`. -/
theorem maxGap_le_of_isWTTriple {γ : ℕ} (hγ : 1 ≤ γ) {A : Finset ℤ}
    (hG : IsAddGolomb γ (A : Set ℤ)) {υ α β : ℝ} (hWT : IsWTTriple υ α β) {b : ℝ}
    (hb : (addDiam A : ℝ) ≤ ((#A : ℝ) ^ 2 - b * (#A : ℝ) ^ (3 / 2 : ℝ)) / (γ : ℝ)) :
    (maxGap A : ℝ) ≤
      (Real.sqrt (8 * β * (α + υ)) - b) * (#A : ℝ) ^ (3 / 2 : ℝ) / (γ : ℝ) + 2 := by
  have h4_le : (4 : ℝ) ≤ Real.sqrt (8 * β * (α + υ)) :=
    four_le_sqrt_eight_mul_add_of_isWTTriple hWT
  have h2s2_le : 2 * Real.sqrt 2 ≤ Real.sqrt (8 * β * (α + υ)) :=
    two_mul_sqrt_two_le_four.trans h4_le
  have hg_pos : (0 : ℝ) < (γ : ℝ) := by exact_mod_cast (Nat.zero_lt_one.trans_le hγ)
  rcases lt_or_ge #A 2 with hlt | hge
  · have hmax0 : maxGap A = 0 := maxGap_eq_zero_of_card_le_one (by omega)
    rw [hmax0, Nat.cast_zero]
    rcases Nat.eq_zero_or_pos #A with h0 | hpos
    · rw [h0]; simp
    · have h1 : #A = 1 := by omega
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
      simp only [addDiam_singleton, Nat.cast_zero, card_singleton, Nat.cast_one, one_pow,
        Real.one_rpow, mul_one] at hb ⊢
      have hb_le1 : b ≤ 1 := by
        have hnum : 0 ≤ 1 - b := by
          have := mul_le_mul_of_nonneg_right hb hg_pos.le
          rw [zero_mul, div_mul_cancel₀ _ hg_pos.ne'] at this
          exact this
        linarith
      have hterm_nn : 0 ≤ (Real.sqrt (8 * β * (α + υ)) - b) / (γ : ℝ) :=
        div_nonneg (by linarith) hg_pos.le
      linarith
  · have hbase := maxGap_le_two_mul_sqrt_two_sub hγ hge hG hb
    have hpow_nn : 0 ≤ (#A : ℝ) ^ (3 / 2 : ℝ) / (γ : ℝ) :=
      div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) hg_pos.le
    have hstep : (2 * Real.sqrt 2 - b) * (#A : ℝ) ^ (3 / 2 : ℝ) / (γ : ℝ) ≤
        (Real.sqrt (8 * β * (α + υ)) - b) * (#A : ℝ) ^ (3 / 2 : ℝ) / (γ : ℝ) := by
      rw [mul_div_assoc, mul_div_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) hpow_nn
    linarith

/-- **Largest gap in a dense `γ`-Golomb ruler**: for any `γ ≥ 1`, strong WT-triple `(υ, α, β)`,
and `γ`-Golomb ruler `A : Finset ℤ` with `(addDiam A : ℝ) ≤ (#A ^ 2 - b * #A ^ (3 / 2)) / γ` and
`4 * (1 + υ * √(β / (2 * (α + υ)))) ^ 2 ≤ #A`, one has
`(maxGap A : ℝ) ≤ (√(8 * β * (α + υ)) - b) * #A ^ (3 / 2) / γ + 2`. -/
theorem maxGap_le_of_isStrongWTTriple {γ : ℕ} (hγ : 1 ≤ γ) {A : Finset ℤ}
    (hG : IsAddGolomb γ (A : Set ℤ)) {υ α β : ℝ} (hWT : IsStrongWTTriple υ α β)
    {b : ℝ} (hb : (addDiam A : ℝ) ≤ ((#A : ℝ) ^ 2 - b * (#A : ℝ) ^ (3 / 2 : ℝ)) / (γ : ℝ))
    (hk0 : 4 * (1 + υ * Real.sqrt (β / (2 * (α + υ)))) ^ 2 ≤ (#A : ℝ)) :
    (maxGap A : ℝ) ≤
      (Real.sqrt (8 * β * (α + υ)) - b) * (#A : ℝ) ^ (3 / 2 : ℝ) / (γ : ℝ) + 2 := by
  have h2 : 2 ≤ #A := by
    have h1 : (1 : ℝ) ≤ 1 + υ * Real.sqrt (β / (2 * (α + υ))) :=
      le_add_of_nonneg_right
        (mul_nonneg (IsStrongWTTriple.pos_upsilon hWT).le (Real.sqrt_nonneg _))
    have h4 : (4 : ℝ) ≤ (#A : ℝ) := by nlinarith [hk0, h1]
    have h4nat : 4 ≤ #A := by exact_mod_cast h4
    omega
  have hbase := maxGap_le_two_mul_sqrt_two_sub hγ h2 hG hb
  have h2s2_le : 2 * Real.sqrt 2 ≤ Real.sqrt (8 * β * (α + υ)) :=
    two_mul_sqrt_two_le_four.trans
      (four_le_sqrt_eight_mul_add_of_isWTTriple (IsStrongWTTriple.isWTTriple hWT))
  have hg_pos : (0 : ℝ) < (γ : ℝ) := by exact_mod_cast (Nat.zero_lt_one.trans_le hγ)
  have hpow_nn : 0 ≤ (#A : ℝ) ^ (3 / 2 : ℝ) / (γ : ℝ) :=
    div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) hg_pos.le
  have hstep : (2 * Real.sqrt 2 - b) * (#A : ℝ) ^ (3 / 2 : ℝ) / (γ : ℝ) ≤
      (Real.sqrt (8 * β * (α + υ)) - b) * (#A : ℝ) ^ (3 / 2 : ℝ) / (γ : ℝ) := by
    rw [mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) hpow_nn
  linarith

/-- **Unconditional explicit largest-gap bound**: for every `γ ≥ 1`, `b : ℝ`, and `γ`-Golomb
ruler `A : Finset ℤ` with `max 9 (2 * γ + 2) ≤ #A` and
`(addDiam A : ℝ) ≤ (#A ^ 2 - b * #A ^ (3 / 2)) / γ`, one has
`(maxGap A : ℝ) ≤ (4 - b) * #A ^ (3 / 2) / γ + 2`. -/
theorem maxGap_le_four_sub {γ : ℕ} (hγ : 1 ≤ γ) {A : Finset ℤ}
    (hG : IsAddGolomb γ (A : Set ℤ)) (hk : max 9 (2 * γ + 2) ≤ #A) {b : ℝ}
    (hb : (addDiam A : ℝ) ≤ ((#A : ℝ) ^ 2 - b * (#A : ℝ) ^ (3 / 2 : ℝ)) / (γ : ℝ)) :
    (maxGap A : ℝ) ≤ (4 - b) * (#A : ℝ) ^ (3 / 2 : ℝ) / (γ : ℝ) + 2 := by
  have hk9 : (9 : ℝ) ≤ (#A : ℝ) := by exact_mod_cast (le_max_left 9 (2 * γ + 2)).trans hk
  have hk0 : 4 * (1 + (1 : ℝ) * Real.sqrt ((1 : ℝ) / (2 * ((1 : ℝ) + 1)))) ^ 2 ≤ (#A : ℝ) := by
    have hsqrt : Real.sqrt ((1 : ℝ) / (2 * ((1 : ℝ) + 1))) = 1 / 2 := by
      rw [show (1 : ℝ) / (2 * ((1 : ℝ) + 1)) = (1 / 2) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [hsqrt]
    linarith
  have h := maxGap_le_of_isStrongWTTriple hγ hG isStrongWTTriple_one_one_one hb hk0
  have hsqrt16 : Real.sqrt (8 * (1 : ℝ) * ((1 : ℝ) + 1)) = 4 := by
    rw [show 8 * (1 : ℝ) * ((1 : ℝ) + 1) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rwa [hsqrt16] at h

end LargestGap

section DistributionConjectures

/-- Open conjecture sharpening the strong WT-triple uniform-distribution constant by a factor of
`√2`, replacing `√(8 * α * β)` with `2 * √(α * β)`. -/
def StrongWTTripleUniformDistribConjecture : Prop :=
  ∀ {υ α β : ℝ}, IsStrongWTTriple υ α β →
    ∀ (b : ℝ) {γ : ℕ}, 1 ≤ γ → ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 / 2 →
      ∃ C : ℝ, ∀ (A : Finset ℤ) (hA_ne : A.Nonempty), A.min' hA_ne = 0 →
        IsAddGolomb γ (A : Set ℤ) →
        (addDiam A : ℝ) ≤ ((#A : ℝ) ^ 2 - b * (#A : ℝ) ^ (3 / 2 : ℝ)) / (γ : ℝ) →
        ∀ j : Fin #A,
          min ((j.1 : ℝ) + 1) ((#A : ℝ) - ((j.1 : ℝ) + 1)) ≤ δ * ((#A : ℝ) + 1) →
          |(A.orderEmbOfFin rfl j : ℝ) -
              (((j.1 : ℝ) + 1) / (#A : ℝ)) *
                (A.orderEmbOfFin rfl ⟨#A - 1, Nat.sub_lt hA_ne.card_pos zero_lt_one⟩ : ℝ)| <
            (#A : ℝ) ^ (7 / 4 : ℝ) * (Real.sqrt (δ * (1 - δ)) / (γ : ℝ)) *
              Real.sqrt (2 * Real.sqrt (α * β) - b) +
            C * (#A : ℝ) ^ (3 / 2 : ℝ)

/-- Definitional unfolding of `StrongWTTripleUniformDistribConjecture`. -/
theorem strongWTTripleUniformDistribConjecture_def :
    StrongWTTripleUniformDistribConjecture =
      (∀ {υ α β : ℝ}, IsStrongWTTriple υ α β →
        ∀ (b : ℝ) {γ : ℕ}, 1 ≤ γ → ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 / 2 →
          ∃ C : ℝ, ∀ (A : Finset ℤ) (hA_ne : A.Nonempty), A.min' hA_ne = 0 →
            IsAddGolomb γ (A : Set ℤ) →
            (addDiam A : ℝ) ≤ ((#A : ℝ) ^ 2 - b * (#A : ℝ) ^ (3 / 2 : ℝ)) / (γ : ℝ) →
            ∀ j : Fin #A,
              min ((j.1 : ℝ) + 1) ((#A : ℝ) - ((j.1 : ℝ) + 1)) ≤ δ * ((#A : ℝ) + 1) →
              |(A.orderEmbOfFin rfl j : ℝ) -
                  (((j.1 : ℝ) + 1) / (#A : ℝ)) *
                    (A.orderEmbOfFin rfl ⟨#A - 1, Nat.sub_lt hA_ne.card_pos zero_lt_one⟩ : ℝ)| <
                (#A : ℝ) ^ (7 / 4 : ℝ) * (Real.sqrt (δ * (1 - δ)) / (γ : ℝ)) *
                  Real.sqrt (2 * Real.sqrt (α * β) - b) +
                C * (#A : ℝ) ^ (3 / 2 : ℝ)) := by
  rfl

/-- Logical characterization of `StrongWTTripleUniformDistribConjecture`. -/
@[simp]
theorem strongWTTripleUniformDistribConjecture_iff :
    StrongWTTripleUniformDistribConjecture ↔
      ∀ {υ α β : ℝ}, IsStrongWTTriple υ α β →
        ∀ (b : ℝ) {γ : ℕ}, 1 ≤ γ → ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 / 2 →
          ∃ C : ℝ, ∀ (A : Finset ℤ) (hA_ne : A.Nonempty), A.min' hA_ne = 0 →
            IsAddGolomb γ (A : Set ℤ) →
            (addDiam A : ℝ) ≤ ((#A : ℝ) ^ 2 - b * (#A : ℝ) ^ (3 / 2 : ℝ)) / (γ : ℝ) →
            ∀ j : Fin #A,
              min ((j.1 : ℝ) + 1) ((#A : ℝ) - ((j.1 : ℝ) + 1)) ≤ δ * ((#A : ℝ) + 1) →
              |(A.orderEmbOfFin rfl j : ℝ) -
                  (((j.1 : ℝ) + 1) / (#A : ℝ)) *
                    (A.orderEmbOfFin rfl ⟨#A - 1, Nat.sub_lt hA_ne.card_pos zero_lt_one⟩ : ℝ)| <
                (#A : ℝ) ^ (7 / 4 : ℝ) * (Real.sqrt (δ * (1 - δ)) / (γ : ℝ)) *
                  Real.sqrt (2 * Real.sqrt (α * β) - b) +
                C * (#A : ℝ) ^ (3 / 2 : ℝ) := by
  rw [strongWTTripleUniformDistribConjecture_def]

/-- Open conjecture sharpening the largest-gap constant in `maxGap_le_of_isStrongWTTriple` by a
factor of `√2`, replacing `√(8 * β * (α + υ))` with `2 * √(β * (α + υ))` up to `O_{γ, b}(k)`. -/
def StrongWTTripleMaxGapConjecture : Prop :=
  ∀ {υ α β : ℝ}, IsStrongWTTriple υ α β →
    ∀ (b : ℝ) {γ : ℕ}, 1 ≤ γ →
      ∃ C : ℝ, ∀ (A : Finset ℤ), IsAddGolomb γ (A : Set ℤ) →
        (addDiam A : ℝ) ≤ ((#A : ℝ) ^ 2 - b * (#A : ℝ) ^ (3 / 2 : ℝ)) / (γ : ℝ) →
        4 * (1 + υ * Real.sqrt (β / (2 * (α + υ)))) ^ 2 ≤ (#A : ℝ) →
        (maxGap A : ℝ) ≤
          (2 * Real.sqrt (β * (α + υ)) - b) * (#A : ℝ) ^ (3 / 2 : ℝ) / (γ : ℝ) + C * (#A : ℝ)

/-- Definitional unfolding of `StrongWTTripleMaxGapConjecture`. -/
theorem strongWTTripleMaxGapConjecture_def :
    StrongWTTripleMaxGapConjecture =
      (∀ {υ α β : ℝ}, IsStrongWTTriple υ α β →
        ∀ (b : ℝ) {γ : ℕ}, 1 ≤ γ →
          ∃ C : ℝ, ∀ (A : Finset ℤ), IsAddGolomb γ (A : Set ℤ) →
            (addDiam A : ℝ) ≤ ((#A : ℝ) ^ 2 - b * (#A : ℝ) ^ (3 / 2 : ℝ)) / (γ : ℝ) →
            4 * (1 + υ * Real.sqrt (β / (2 * (α + υ)))) ^ 2 ≤ (#A : ℝ) →
            (maxGap A : ℝ) ≤
              (2 * Real.sqrt (β * (α + υ)) - b) * (#A : ℝ) ^ (3 / 2 : ℝ) / (γ : ℝ) +
                C * (#A : ℝ)) := by
  rfl

/-- Logical characterization of `StrongWTTripleMaxGapConjecture`. -/
@[simp]
theorem strongWTTripleMaxGapConjecture_iff :
    StrongWTTripleMaxGapConjecture ↔
      ∀ {υ α β : ℝ}, IsStrongWTTriple υ α β →
        ∀ (b : ℝ) {γ : ℕ}, 1 ≤ γ →
          ∃ C : ℝ, ∀ (A : Finset ℤ), IsAddGolomb γ (A : Set ℤ) →
            (addDiam A : ℝ) ≤ ((#A : ℝ) ^ 2 - b * (#A : ℝ) ^ (3 / 2 : ℝ)) / (γ : ℝ) →
            4 * (1 + υ * Real.sqrt (β / (2 * (α + υ)))) ^ 2 ≤ (#A : ℝ) →
            (maxGap A : ℝ) ≤
              (2 * Real.sqrt (β * (α + υ)) - b) * (#A : ℝ) ^ (3 / 2 : ℝ) / (γ : ℝ) +
                C * (#A : ℝ) := by
  rw [strongWTTripleMaxGapConjecture_def]

/-- Open conjecture on superlinear lower bounds for the maximum adjacent gap: for every `b : ℝ`,
there exists `c > 0` such that for every `γ ≥ 1` and every `ε > 0`, all sufficiently large
`γ`-Golomb rulers `A : Finset ℤ` with `(addDiam A : ℝ) ≤ (#A ^ 2 - b * #A ^ (3 / 2)) / γ` satisfy
`(c / γ - ε) * #A ^ (3 / 2) ≤ maxGap A`. -/
def DenseGolombMaxGapLowerBoundConjecture : Prop :=
  ∀ b : ℝ, ∃ c : ℝ, 0 < c ∧ ∀ {γ : ℕ}, 1 ≤ γ → ∀ ε : ℝ, 0 < ε →
    ∃ K₀ : ℕ, ∀ (A : Finset ℤ), K₀ ≤ #A → IsAddGolomb γ (A : Set ℤ) →
      (addDiam A : ℝ) ≤ ((#A : ℝ) ^ 2 - b * (#A : ℝ) ^ (3 / 2 : ℝ)) / (γ : ℝ) →
      (c / (γ : ℝ) - ε) * (#A : ℝ) ^ (3 / 2 : ℝ) ≤ (maxGap A : ℝ)

/-- Definitional unfolding of `DenseGolombMaxGapLowerBoundConjecture`. -/
theorem denseGolombMaxGapLowerBoundConjecture_def :
    DenseGolombMaxGapLowerBoundConjecture =
      (∀ b : ℝ, ∃ c : ℝ, 0 < c ∧ ∀ {γ : ℕ}, 1 ≤ γ → ∀ ε : ℝ, 0 < ε →
        ∃ K₀ : ℕ, ∀ (A : Finset ℤ), K₀ ≤ #A → IsAddGolomb γ (A : Set ℤ) →
          (addDiam A : ℝ) ≤ ((#A : ℝ) ^ 2 - b * (#A : ℝ) ^ (3 / 2 : ℝ)) / (γ : ℝ) →
          (c / (γ : ℝ) - ε) * (#A : ℝ) ^ (3 / 2 : ℝ) ≤ (maxGap A : ℝ)) := by
  rfl

/-- Logical characterization of `DenseGolombMaxGapLowerBoundConjecture`. -/
@[simp]
theorem denseGolombMaxGapLowerBoundConjecture_iff :
    DenseGolombMaxGapLowerBoundConjecture ↔
      ∀ b : ℝ, ∃ c : ℝ, 0 < c ∧ ∀ {γ : ℕ}, 1 ≤ γ → ∀ ε : ℝ, 0 < ε →
        ∃ K₀ : ℕ, ∀ (A : Finset ℤ), K₀ ≤ #A → IsAddGolomb γ (A : Set ℤ) →
          (addDiam A : ℝ) ≤ ((#A : ℝ) ^ 2 - b * (#A : ℝ) ^ (3 / 2 : ℝ)) / (γ : ℝ) →
          (c / (γ : ℝ) - ε) * (#A : ℝ) ^ (3 / 2 : ℝ) ≤ (maxGap A : ℝ) := by
  rw [denseGolombMaxGapLowerBoundConjecture_def]

end DistributionConjectures

end Papers.arxiv_2610_36207
