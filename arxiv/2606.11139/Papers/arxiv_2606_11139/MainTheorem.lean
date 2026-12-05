module

/- Source paper attribution (adapted work):
   Adapted from: Zichao Dong, Minghui Ouyang, and Lan Wei, "Sharp bounds on k-wise
   generalizations of oddtowns and eventowns", arXiv:2606.11139 (2026-06-09),
   https://arxiv.org/abs/2606.11139. Copyright (c) 2026 Zichao Dong, Minghui Ouyang,
   and Lan Wei, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted
   from the source preprint; no endorsement by the original authors is implied.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2606_11139.Basic
public import Papers.arxiv_2606_11139.CanonicalVectors

import PaperLib.Combinatorics.SetFamily.LinearAlgebra
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_2606_11139.AlphaVille
import Papers.arxiv_2606_11139.Errata
import Papers.arxiv_2606_11139.UpperBounds
import TauCeti.InformationTheory.Coding.EuclideanDual

/-!
# Sharp Asymptotics for α-Towns, Problem VI.1 Optimal Constant, and Concluding Remarks

This module completes the formalization of Dong, Ouyang, and Wei
(`odd_even_town.tex`, `arXiv:2606.11139`):

1. **Main Theorem (`\label{thm:main}`, lines 234–244)**: combines the asymptotic lower bounds
   (`Papers.arxiv_2606_11139.LowerBounds`), upper bounds
   (`Papers.arxiv_2606_11139.UpperBounds`), and repaired level-`0` classification
   (`Papers.arxiv_2606_11139.Errata`) into sharp asymptotic equivalences
   (`Papers.arxiv_2606_11139.townMax_isEquivalent_grade_one`,
   `Papers.arxiv_2606_11139.townMax_isEquivalent_grade_two`,
   `Papers.arxiv_2606_11139.townMax_isEquivalent_of_pos_level`), the full 4-case theorem for
   `2 ≤ k` (`Papers.arxiv_2606_11139.thm_main_repaired`), and the unified theorem for all `1 ≤ k`
   (`Papers.arxiv_2606_11139.thm_main_all_k`).
2. **Johnston--O'Neill Question 1 & Wei--Zhang--Ge Problem VI.1 (lines 176–178)**: characterizes
   `n ^ (1 / 2) =O[Filter.atTop] townMax α n` as `canonicalLevel α ≤ 2`
   (`Papers.arxiv_2606_11139.isBigO_sqrt_iff_canonicalLevel_le_two`), proves the exact count
   `2 ^ min k 5` (`Papers.arxiv_2606_11139.card_isBigO_sqrt_eq`), and deduces the optimal
   constant `C = 2 ^ 5 = 32` (`Papers.arxiv_2606_11139.card_isBigO_sqrt_le_thirtyTwo`,
   `Papers.arxiv_2606_11139.card_isBigO_sqrt_eq_thirtyTwo`).
3. **Concluding remarks (`\label{sec:remark}`, lines 742–775)**: formalizes the mod-`3` target
   `Papers.arxiv_2606_11139.johnstonOneillMod3Target`, proves the quadratic upper bound
   `Papers.arxiv_2606_11139.modTownMax_johnstonOneill_le` (`≤ 2 + n + n.choose 2`) via
   `Finset.card_le_sum_choose_of_isModIntersectingOf`, deduces
   `Papers.arxiv_2606_11139.modTownMax_johnstonOneill_isBigO_sq`, proves the constructive linear
   lower bound `Papers.arxiv_2606_11139.modTownMax_johnstonOneill_linear_lower` using odd-weight
   halfspaces on `Fin (2 * s + 1) → ZMod 2` disjointly joined with `Fin (4 ^ s - 1) \ {a}`, and
   states canonical `Prop` specifications for the three open asymptotic problems.
4. **Joint intended-domain non-vacuity witnesses**: witnesses for
   `Papers.arxiv_2606_11139.thm_main_repaired` at `k = 4` (`lv = 2, grd = 1`) and `k = 5`
   (`lv = 2, grd = 2`), joint witnesses for `Papers.arxiv_2606_11139.villeMax_bddAbove_iff` at
   `k = 4, ℓ = 4` and `k = 4, ℓ = 3`, and sanity checks for the open problem predicates.

## Main declarations

- `Papers.arxiv_2606_11139.townMax_isEquivalent_grade_one`,
  `Papers.arxiv_2606_11139.townMax_isEquivalent_grade_two`,
  `Papers.arxiv_2606_11139.townMax_isEquivalent_of_pos_level`,
  `Papers.arxiv_2606_11139.thm_main_repaired`, `Papers.arxiv_2606_11139.thm_main_all_k`.
- `Papers.arxiv_2606_11139.isBigO_sqrt_iff_canonicalLevel_le_two`,
  `Papers.arxiv_2606_11139.card_isBigO_sqrt_eq`,
  `Papers.arxiv_2606_11139.natCard_isBigO_sqrt_eq`,
  `Papers.arxiv_2606_11139.card_isBigO_sqrt_le_thirtyTwo`,
  `Papers.arxiv_2606_11139.card_isBigO_sqrt_eq_thirtyTwo`.
- `Papers.arxiv_2606_11139.johnstonOneillMod3Target`,
  `Papers.arxiv_2606_11139.johnstonOneillMod3Target_def`,
  `Papers.arxiv_2606_11139.johnstonOneillMod3Target_zero`,
  `Papers.arxiv_2606_11139.johnstonOneillMod3Target_one`,
  `Papers.arxiv_2606_11139.johnstonOneillMod3Target_two`,
  `Papers.arxiv_2606_11139.modTownMax_johnstonOneill_le`,
  `Papers.arxiv_2606_11139.modTownMax_johnstonOneill_isBigO_sq`,
  `Papers.arxiv_2606_11139.modTownMax_johnstonOneill_linear_lower`.
- `Papers.arxiv_2606_11139.PartialAlphaTownAsymptoticsProblem`,
  `Papers.arxiv_2606_11139.partialAlphaTownAsymptoticsProblem_def`,
  `Papers.arxiv_2606_11139.partialAlphaTownAsymptoticsProblem_iff`,
  `Papers.arxiv_2606_11139.isEquivalent_of_partialAlphaTownAsymptoticsProblem`.
- `Papers.arxiv_2606_11139.UnboundedAlphaVilleAsymptoticsProblem`,
  `Papers.arxiv_2606_11139.unboundedAlphaVilleAsymptoticsProblem_def`,
  `Papers.arxiv_2606_11139.unboundedAlphaVilleAsymptoticsProblem_iff`,
  `Papers.arxiv_2606_11139.unboundedAlphaVilleAsymptoticsProblem_rpow_le`.
- `Papers.arxiv_2606_11139.JohnstonOneillMod3AsymptoticsProblem`,
  `Papers.arxiv_2606_11139.johnstonOneillMod3AsymptoticsProblem_def`,
  `Papers.arxiv_2606_11139.johnstonOneillMod3AsymptoticsProblem_iff`,
  `Papers.arxiv_2606_11139.johnstonOneillMod3AsymptoticsProblem_bounds`.
- `Papers.arxiv_2606_11139.thm_main_repaired_grade_one_witness`,
  `Papers.arxiv_2606_11139.thm_main_repaired_grade_two_witness`,
  `Papers.arxiv_2606_11139.villeMax_bddAbove_fin_four_witnesses`,
  `Papers.arxiv_2606_11139.not_johnstonOneillMod3AsymptoticsProblem_one`.

## Source correspondence

From `odd_even_town.tex` (`arXiv:2606.11139`, 2026-06-09):

- Johnston--O'Neill Question 1 & Wei--Zhang--Ge Problem VI.1 (lines 176–178):
  `Papers.arxiv_2606_11139.isBigO_sqrt_iff_canonicalLevel_le_two`,
  `Papers.arxiv_2606_11139.card_isBigO_sqrt_eq`,
  `Papers.arxiv_2606_11139.card_isBigO_sqrt_le_thirtyTwo`,
  `Papers.arxiv_2606_11139.card_isBigO_sqrt_eq_thirtyTwo`.
- Main Theorem (`\label{thm:main}`, lines 234–244):
  `Papers.arxiv_2606_11139.townMax_isEquivalent_grade_one`,
  `Papers.arxiv_2606_11139.townMax_isEquivalent_grade_two`,
  `Papers.arxiv_2606_11139.townMax_isEquivalent_of_pos_level`,
  `Papers.arxiv_2606_11139.thm_main_repaired`,
  `Papers.arxiv_2606_11139.thm_main_all_k`.
- Concluding remarks (`\label{sec:remark}`, lines 742–775):
  `Papers.arxiv_2606_11139.johnstonOneillMod3Target`,
  `Papers.arxiv_2606_11139.modTownMax_johnstonOneill_le`,
  `Papers.arxiv_2606_11139.modTownMax_johnstonOneill_isBigO_sq`,
  `Papers.arxiv_2606_11139.modTownMax_johnstonOneill_linear_lower`,
  `Papers.arxiv_2606_11139.PartialAlphaTownAsymptoticsProblem`,
  `Papers.arxiv_2606_11139.UnboundedAlphaVilleAsymptoticsProblem`,
  `Papers.arxiv_2606_11139.JohnstonOneillMod3AsymptoticsProblem`.
-/

@[expose] public section

open scoped Nat

namespace Papers.arxiv_2606_11139

/-! ### 1. Main Theorem (`\label{thm:main}`) -/

section MainTheorem

private lemma isEquivalent_of_sandwich {u v : ℕ → ℝ}
    (hv : ∀ᶠ n : ℕ in Filter.atTop, 0 < v n)
    (hlb : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop, (1 - ε) * v n ≤ u n)
    (hub : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop, u n ≤ (1 + ε) * v n) :
    Asymptotics.IsEquivalent Filter.atTop u v := by
  rw [Asymptotics.isEquivalent_iff_tendsto_one (hv.mono fun _ hn ↦ hn.ne'),
    Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hv, hlb (ε / 2) (half_pos hε), hub (ε / 2) (half_pos hε)] with n hvn hln hun
  have h1 : 1 - ε / 2 ≤ u n / v n := (le_div_iff₀ hvn).mpr hln
  have h2 : u n / v n ≤ 1 + ε / 2 := (div_le_iff₀ hvn).mpr hun
  rw [Real.dist_eq, Pi.div_apply, abs_lt]
  constructor <;> linarith

/-- Sharp asymptotic equivalence (`\label{thm:main}`, grade-`1` case): when `0 < canonicalLevel α`
and `canonicalGrade α = 1`, `townMax α n` is asymptotically equivalent to
`((canonicalLevel α)! : ℝ) ^ (1 / canonicalLevel α) * n ^ (1 / canonicalLevel α)` as `n → ∞`. -/
theorem townMax_isEquivalent_grade_one {k : ℕ} {α : Fin k → ZMod 2}
    (ht : 0 < canonicalLevel α) (hg : canonicalGrade α = 1) :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ ↦ (townMax α n : ℝ))
      (fun n : ℕ ↦ ((canonicalLevel α)! : ℝ) ^ (1 / (canonicalLevel α : ℝ)) *
        (n : ℝ) ^ (1 / (canonicalLevel α : ℝ))) := by
  refine isEquivalent_of_sandwich ?_ (fun ε hε ↦ ?_) (fun ε hε ↦ ?_)
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    exact mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) _)
      (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _)
  · filter_upwards [townMax_lower_bound_grade_one ht hg hε] with n hn
    simpa only [mul_assoc] using hn
  · filter_upwards [townMax_upper_bound_grade_one ht hg hε] with n hn
    simpa only [mul_assoc] using hn

/-- Sharp asymptotic equivalence (`\label{thm:main}`, grade-`2` case): when `0 < canonicalLevel α`
and `canonicalGrade α = 2`, `townMax α n` is asymptotically equivalent to
`(((canonicalLevel α)! : ℝ) / 2) ^ (1 / canonicalLevel α) * n ^ (1 / canonicalLevel α)` as
`n → ∞`. -/
theorem townMax_isEquivalent_grade_two {k : ℕ} {α : Fin k → ZMod 2}
    (ht : 0 < canonicalLevel α) (hg : canonicalGrade α = 2) :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ ↦ (townMax α n : ℝ))
      (fun n : ℕ ↦ (((canonicalLevel α)! : ℝ) / 2) ^ (1 / (canonicalLevel α : ℝ)) *
        (n : ℝ) ^ (1 / (canonicalLevel α : ℝ))) := by
  refine isEquivalent_of_sandwich ?_ (fun ε hε ↦ ?_) (fun ε hε ↦ ?_)
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    exact mul_pos (Real.rpow_pos_of_pos (div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
      two_pos) _) (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _)
  · filter_upwards [townMax_lower_bound_grade_two ht hg hε] with n hn
    simpa only [mul_assoc] using hn
  · filter_upwards [townMax_upper_bound_grade_two ht hg hε] with n hn
    simpa only [mul_assoc] using hn

/-- Unified sharp asymptotic equivalence (`\label{thm:main}`, positive-level case): for every
`α : Fin k → ZMod 2` with `0 < canonicalLevel α`, `townMax α n` is asymptotically equivalent to
`c ^ (1 / canonicalLevel α) * n ^ (1 / canonicalLevel α)` where `c = (canonicalLevel α)!` when
`canonicalGrade α = 1` and `c = (canonicalLevel α)! / 2` otherwise (`canonicalGrade α = 2`). -/
theorem townMax_isEquivalent_of_pos_level {k : ℕ} {α : Fin k → ZMod 2}
    (ht : 0 < canonicalLevel α) :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ ↦ (townMax α n : ℝ))
      (fun n : ℕ ↦
        (if canonicalGrade α = 1 then ((canonicalLevel α)! : ℝ)
          else ((canonicalLevel α)! : ℝ) / 2) ^ (1 / (canonicalLevel α : ℝ)) *
        (n : ℝ) ^ (1 / (canonicalLevel α : ℝ))) := by
  rcases canonicalGrade_eq_one_or_two_of_pos ht with hg1 | hg2
  · simpa [hg1] using townMax_isEquivalent_grade_one ht hg1
  · simpa [hg2] using townMax_isEquivalent_grade_two ht hg2

/-- Repaired four-case classification (`\label{thm:main}`) for all `2 ≤ k` and
`α : Fin k → ZMod 2`, giving exact formulas and asymptotic equivalences in both level-`0` cases
and sharp asymptotic equivalences in both positive-level cases. -/
theorem thm_main_repaired {k : ℕ} (hk : 2 ≤ k) (α : Fin k → ZMod 2) :
    (canonicalLevel α = 0 ∧ α = 0 ∧
      (∀ n : ℕ, townMax α n = 2 ^ (n / 2)) ∧
      Asymptotics.IsEquivalent Filter.atTop
        (fun n : ℕ ↦ (townMax α n : ℝ))
        (fun n : ℕ ↦ ((2 ^ (n / 2) : ℕ) : ℝ))) ∨
    (canonicalLevel α = 0 ∧ α = (fun _ ↦ 1) ∧
      (∀ n : ℕ, 1 ≤ n → townMax α n = 2 ^ ((n - 1) / 2)) ∧
      Asymptotics.IsEquivalent Filter.atTop
        (fun n : ℕ ↦ (townMax α n : ℝ))
        (fun n : ℕ ↦ ((2 ^ ((n - 1) / 2) : ℕ) : ℝ))) ∨
    (0 < canonicalLevel α ∧ canonicalGrade α = 1 ∧
      Asymptotics.IsEquivalent Filter.atTop
        (fun n : ℕ ↦ (townMax α n : ℝ))
        (fun n : ℕ ↦ ((canonicalLevel α)! : ℝ) ^ (1 / (canonicalLevel α : ℝ)) *
          (n : ℝ) ^ (1 / (canonicalLevel α : ℝ)))) ∨
    (0 < canonicalLevel α ∧ canonicalGrade α = 2 ∧
      Asymptotics.IsEquivalent Filter.atTop
        (fun n : ℕ ↦ (townMax α n : ℝ))
        (fun n : ℕ ↦ (((canonicalLevel α)! : ℝ) / 2) ^ (1 / (canonicalLevel α : ℝ)) *
          (n : ℝ) ^ (1 / (canonicalLevel α : ℝ)))) := by
  rcases Nat.eq_zero_or_pos (canonicalLevel α) with h0 | ht
  · rcases thm_main_level_zero_repaired hk α h0 with ⟨hα, hex, heq⟩ | ⟨hα, hex, heq⟩
    · exact Or.inl ⟨h0, hα, hex, heq⟩
    · exact Or.inr (Or.inl ⟨h0, hα, hex, heq⟩)
  · rcases canonicalGrade_eq_one_or_two_of_pos ht with hg1 | hg2
    · exact Or.inr (Or.inr (Or.inl ⟨ht, hg1, townMax_isEquivalent_grade_one ht hg1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨ht, hg2, townMax_isEquivalent_grade_two ht hg2⟩))

/-- Unified classification for all `1 ≤ k` and `α : Fin k → ZMod 2`, separating the `k = 1`
level-`0` regime (`townMax α n = 2 ^ (n - 1)` for `1 ≤ n`) from the four `2 ≤ k` cases. -/
theorem thm_main_all_k {k : ℕ} (hk : 1 ≤ k) (α : Fin k → ZMod 2) :
    (k = 1 ∧ canonicalLevel α = 0 ∧
      (∀ n : ℕ, 1 ≤ n → townMax α n = 2 ^ (n - 1)) ∧
      Asymptotics.IsEquivalent Filter.atTop
        (fun n : ℕ ↦ (townMax α n : ℝ))
        (fun n : ℕ ↦ ((2 ^ (n - 1) : ℕ) : ℝ))) ∨
    (2 ≤ k ∧ canonicalLevel α = 0 ∧ α = 0 ∧
      (∀ n : ℕ, townMax α n = 2 ^ (n / 2)) ∧
      Asymptotics.IsEquivalent Filter.atTop
        (fun n : ℕ ↦ (townMax α n : ℝ))
        (fun n : ℕ ↦ ((2 ^ (n / 2) : ℕ) : ℝ))) ∨
    (2 ≤ k ∧ canonicalLevel α = 0 ∧ α = (fun _ ↦ 1) ∧
      (∀ n : ℕ, 1 ≤ n → townMax α n = 2 ^ ((n - 1) / 2)) ∧
      Asymptotics.IsEquivalent Filter.atTop
        (fun n : ℕ ↦ (townMax α n : ℝ))
        (fun n : ℕ ↦ ((2 ^ ((n - 1) / 2) : ℕ) : ℝ))) ∨
    (0 < canonicalLevel α ∧ canonicalGrade α = 1 ∧
      Asymptotics.IsEquivalent Filter.atTop
        (fun n : ℕ ↦ (townMax α n : ℝ))
        (fun n : ℕ ↦ ((canonicalLevel α)! : ℝ) ^ (1 / (canonicalLevel α : ℝ)) *
          (n : ℝ) ^ (1 / (canonicalLevel α : ℝ)))) ∨
    (0 < canonicalLevel α ∧ canonicalGrade α = 2 ∧
      Asymptotics.IsEquivalent Filter.atTop
        (fun n : ℕ ↦ (townMax α n : ℝ))
        (fun n : ℕ ↦ (((canonicalLevel α)! : ℝ) / 2) ^ (1 / (canonicalLevel α : ℝ)) *
          (n : ℝ) ^ (1 / (canonicalLevel α : ℝ)))) := by
  by_cases hk1 : k = 1
  · subst hk1
    have h0 : canonicalLevel α = 0 := by
      have h2 := two_mul_canonicalLevel_le α
      omega
    refine Or.inl ⟨rfl, h0, ?_, ?_⟩
    · intro n hn
      rcases (canonicalLevel_eq_zero_iff α).mp h0 with rfl | rfl
      · exact townMax_fin_one_zero hn
      · exact townMax_fin_one_one hn
    · refine Filter.EventuallyEq.isEquivalent ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      rcases (canonicalLevel_eq_zero_iff α).mp h0 with rfl | rfl
      · rw [townMax_fin_one_zero hn]
      · rw [townMax_fin_one_one hn]
  · have hk2 : 2 ≤ k := by omega
    rcases thm_main_repaired hk2 α with
        ⟨h0, hα, hex, heq⟩ | ⟨h0, hα, hex, heq⟩ | ⟨ht, hg, heq⟩ | ⟨ht, hg, heq⟩
    · exact Or.inr (Or.inl ⟨hk2, h0, hα, hex, heq⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hk2, h0, hα, hex, heq⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ht, hg, heq⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨ht, hg, heq⟩)))

end MainTheorem

/-! ### 2. Optimal Constant `C = 2 ^ 5 = 32` for `Ω(√n)` -/

section OptimalConstant

private lemma two_pow_pred_half_ge_nat_of_nine_le {n : ℕ} (hn : 9 ≤ n) :
    n ≤ 2 ^ ((n - 1) / 2) := by
  have hsq : ∀ v : ℕ, 4 ≤ v → v ^ 2 ≤ 2 ^ v := fun v hv ↦ by
    induction v, hv using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      have hlin : 2 * k + 1 ≤ k ^ 2 := by nlinarith
      calc (k + 1) ^ 2 = k ^ 2 + (2 * k + 1) := by ring
        _ ≤ 2 * k ^ 2 := by omega
        _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (k + 1) := by rw [pow_succ']
  let u : ℕ := (n - 1) / 2
  have hu : 4 ≤ u := by dsimp [u]; omega
  have hn_le : n ≤ u ^ 2 := by
    have h2u : n ≤ 2 * u + 2 := by dsimp [u]; omega
    nlinarith
  exact hn_le.trans (hsq u hu)

/-- Characterization of `Ω(√n)` growth: for every `k` and `α : Fin k → ZMod 2`,
`n ^ (1 / 2) =O[Filter.atTop] townMax α n` if and only if `canonicalLevel α ≤ 2`. -/
theorem isBigO_sqrt_iff_canonicalLevel_le_two {k : ℕ} (α : Fin k → ZMod 2) :
    ((fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / 2)) =O[Filter.atTop]
      fun n : ℕ ↦ (townMax α n : ℝ)) ↔ canonicalLevel α ≤ 2 := by
  constructor
  · intro hO
    by_contra hgt
    have ht3 : 3 ≤ canonicalLevel α := Nat.lt_of_not_ge hgt
    have htpos : 0 < canonicalLevel α := by omega
    rw [Asymptotics.isBigO_iff] at hO
    obtain ⟨C, hC⟩ := hO
    let C' : ℝ := max C 1
    have hC'_pos : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
    let t : ℕ := canonicalLevel α
    let K : ℝ := (if canonicalGrade α = 1 then (t ! : ℝ) else (t ! : ℝ) / 2) ^ (1 / (t : ℝ))
    have hexp_pos : (0 : ℝ) < 1 / 2 - 1 / (t : ℝ) := by
      rw [sub_pos, one_div_lt_one_div (Nat.cast_pos.mpr htpos) (by norm_num)]
      exact_mod_cast (by omega : 2 < t)
    have htend := ((tendsto_rpow_atTop hexp_pos).comp tendsto_natCast_atTop_atTop).eventually
      (Filter.eventually_gt_atTop (2 * C' * K))
    obtain ⟨n, hnC, hnub, hntend, hn1⟩ :=
      (hC.and ((townMax_upper_bound htpos (ε := 1) one_pos).and
        (htend.and (Filter.eventually_ge_atTop 1)))).exists
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have htown_nn : 0 ≤ (townMax α n : ℝ) := Nat.cast_nonneg _
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _), Real.norm_of_nonneg htown_nn] at hnC
    have hC_le : (n : ℝ) ^ ((1 : ℝ) / 2) ≤ C' * (townMax α n : ℝ) :=
      hnC.trans (mul_le_mul_of_nonneg_right (le_max_left C 1) htown_nn)
    have hub_n : (townMax α n : ℝ) ≤ 2 * K * (n : ℝ) ^ (1 / (t : ℝ)) := by
      simpa [K, t, one_add_one_eq_two] using hnub
    have hcombined : (n : ℝ) ^ ((1 : ℝ) / 2) ≤ (2 * C' * K) * (n : ℝ) ^ (1 / (t : ℝ)) :=
      hC_le.trans ((mul_le_mul_of_nonneg_left hub_n hC'_pos.le).trans_eq (by ring))
    have hdiv : (n : ℝ) ^ (1 / 2 - 1 / (t : ℝ)) ≤ 2 * C' * K := by
      rw [Real.rpow_sub hn_pos]
      exact (div_le_iff₀ (Real.rpow_pos_of_pos hn_pos _)).mpr hcombined
    dsimp only [Function.comp_apply] at hntend; linarith
  · intro hle
    rcases Nat.eq_zero_or_pos (canonicalLevel α) with h0 | htpos
    · refine Asymptotics.IsBigO.of_bound 1 ?_
      filter_upwards [Filter.eventually_ge_atTop 9] with n hn9
      have hn1 : 1 ≤ n := by omega
      have hpow_le : 2 ^ ((n - 1) / 2) ≤ townMax α n := by
        rcases (canonicalLevel_eq_zero_iff α).mp h0 with rfl | rfl
        · exact (Nat.pow_le_pow_right (by omega) (by omega : (n - 1) / 2 ≤ n / 2)).trans
            (by simpa [card_evenPairFamily] using
              (isAlphaTown_zero_evenPairFamily k n).card_le_townMax)
        · exact (by simpa [card_allOnesFamily hn1] using
            (isAlphaTown_one_allOnesFamily k hn1).card_le_townMax)
      have hrpow_le_n : (n : ℝ) ^ ((1 : ℝ) / 2) ≤ (n : ℝ) :=
        (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn1) (by norm_num)).trans_eq
          (Real.rpow_one _)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _),
        Real.norm_of_nonneg (Nat.cast_nonneg _), one_mul]
      exact hrpow_le_n.trans
        (by exact_mod_cast (two_pow_pred_half_ge_nat_of_nine_le hn9).trans hpow_le)
    · let t : ℕ := canonicalLevel α
      let K : ℝ := (if canonicalGrade α = 1 then (t ! : ℝ) else (t ! : ℝ) / 2) ^ (1 / (t : ℝ))
      have hK_pos : 0 < K := by
        have hsf : (0 : ℝ) < (t ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos t)
        dsimp [K]; split_ifs <;> positivity
      refine Asymptotics.IsBigO.of_bound (2 / K) ?_
      filter_upwards [townMax_lower_bound htpos (ε := 1 / 2) (by norm_num),
        Filter.eventually_ge_atTop 1] with n hlb hn1
      have hexp : (1 : ℝ) / 2 ≤ 1 / (t : ℝ) :=
        (one_div_le_one_div (by norm_num) (Nat.cast_pos.mpr htpos)).mpr (by exact_mod_cast hle)
      have hrpow_le : (n : ℝ) ^ ((1 : ℝ) / 2) ≤ (n : ℝ) ^ (1 / (t : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn1) hexp
      have hlb' : (1 - 1 / 2 : ℝ) * K * (n : ℝ) ^ (1 / (t : ℝ)) ≤ (townMax α n : ℝ) := by
        dsimp [K, t]; split_ifs with hg <;> simpa [hg] using hlb
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _),
        Real.norm_of_nonneg (Nat.cast_nonneg _)]
      calc (n : ℝ) ^ ((1 : ℝ) / 2) ≤ (n : ℝ) ^ (1 / (t : ℝ)) := hrpow_le
        _ = (2 / K) * ((1 - 1 / 2 : ℝ) * K * (n : ℝ) ^ (1 / (t : ℝ))) := by field_simp; ring
        _ ≤ (2 / K) * (townMax α n : ℝ) := mul_le_mul_of_nonneg_left hlb' (by positivity)

/-- Exact count of vectors `α : Fin k → ZMod 2` satisfying
`n ^ (1 / 2) =O[Filter.atTop] townMax α n`: the count equals `2 ^ min k 5`. -/
theorem card_isBigO_sqrt_eq {k : ℕ}
    [DecidablePred (fun α : Fin k → ZMod 2 ↦
      (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / 2)) =O[Filter.atTop]
        fun n : ℕ ↦ (townMax α n : ℝ))] :
    (Finset.univ.filter (fun α : Fin k → ZMod 2 ↦
      (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / 2)) =O[Filter.atTop]
        fun n : ℕ ↦ (townMax α n : ℝ))).card = 2 ^ min k 5 := by
  have hfilt : (Finset.univ.filter (fun α : Fin k → ZMod 2 ↦
      (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / 2)) =O[Filter.atTop]
        fun n : ℕ ↦ (townMax α n : ℝ))) =
      Finset.univ.filter (fun α : Fin k → ZMod 2 ↦ canonicalLevel α ≤ 2) := by
    ext α
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact isBigO_sqrt_iff_canonicalLevel_le_two α
  rw [hfilt, card_filter_canonicalLevel_le k 2]

/-- Optimal constant `C = 2 ^ 5 = 32` for `Ω(√n)` extremal growth: for every `k : ℕ`, at most
`2 ^ 5` vectors `α : Fin k → ZMod 2` satisfy `n ^ (1 / 2) =O[Filter.atTop] townMax α n`. -/
theorem card_isBigO_sqrt_le_thirtyTwo {k : ℕ}
    [DecidablePred (fun α : Fin k → ZMod 2 ↦
      (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / 2)) =O[Filter.atTop]
        fun n : ℕ ↦ (townMax α n : ℝ))] :
    (Finset.univ.filter (fun α : Fin k → ZMod 2 ↦
      (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / 2)) =O[Filter.atTop]
        fun n : ℕ ↦ (townMax α n : ℝ))).card ≤ 2 ^ 5 := by
  rw [card_isBigO_sqrt_eq]
  exact Nat.pow_le_pow_right (by omega) (min_le_right k 5)

/-- Sharpness of `C = 32`: for every `5 ≤ k`, exactly `32` vectors `α : Fin k → ZMod 2` satisfy
`n ^ (1 / 2) =O[Filter.atTop] townMax α n`. -/
theorem card_isBigO_sqrt_eq_thirtyTwo {k : ℕ} (hk : 5 ≤ k)
    [DecidablePred (fun α : Fin k → ZMod 2 ↦
      (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / 2)) =O[Filter.atTop]
        fun n : ℕ ↦ (townMax α n : ℝ))] :
    (Finset.univ.filter (fun α : Fin k → ZMod 2 ↦
      (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / 2)) =O[Filter.atTop]
        fun n : ℕ ↦ (townMax α n : ℝ))).card = 32 := by
  rw [card_isBigO_sqrt_eq, min_eq_right hk]
  norm_num

/-- Decidability-free `Nat.card` count of vectors `α : Fin k → ZMod 2` satisfying
`n ^ (1 / 2) =O[Filter.atTop] townMax α n`. -/
theorem natCard_isBigO_sqrt_eq (k : ℕ) :
    Nat.card {α : Fin k → ZMod 2 //
      (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / 2)) =O[Filter.atTop]
        fun n : ℕ ↦ (townMax α n : ℝ)} = 2 ^ min k 5 := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact card_isBigO_sqrt_eq

end OptimalConstant

/-! ### 3. Concluding Remarks (`\label{sec:remark}`) -/

section ConcludingRemarks

/-- Target residue family `I = ({0}, {0}, {1, 2})` modulo `3` from Johnston and O'Neill. -/
def johnstonOneillMod3Target : Fin 3 → Set (ZMod 3) := ![{0}, {0}, {1, 2}]

/-- Definitional unfolding of `Finset.johnstonOneillMod3Target`. -/
theorem johnstonOneillMod3Target_def :
    johnstonOneillMod3Target = ![{0}, {0}, {1, 2}] := rfl

/-- Coordinate `0` of `Finset.johnstonOneillMod3Target` is `{0}`. -/
@[simp, grind =]
theorem johnstonOneillMod3Target_zero : johnstonOneillMod3Target 0 = {0} := rfl

/-- Coordinate `1` of `Finset.johnstonOneillMod3Target` is `{0}`. -/
@[simp, grind =]
theorem johnstonOneillMod3Target_one : johnstonOneillMod3Target 1 = {0} := rfl

/-- Coordinate `2` of `Finset.johnstonOneillMod3Target` is `{1, 2}`. -/
@[simp, grind =]
theorem johnstonOneillMod3Target_two : johnstonOneillMod3Target 2 = {1, 2} := rfl

private lemma johnstonOneill_inter_pair_eq_zero {n : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hℱ : IsModTown johnstonOneillMod3Target ℱ) {F₀ F₁ : Finset (Fin n)} (hF₀ : F₀ ∈ ℱ)
    (hF₁ : F₁ ∈ ℱ) (hne : F₀ ≠ F₁) : ((F₀ ∩ F₁).card : ZMod 3) = 0 := by
  have h2 := hℱ 1 {F₀, F₁} (Finset.insert_nonempty _ _)
    (Finset.insert_subset_iff.mpr ⟨hF₀, Finset.singleton_subset_iff.mpr hF₁⟩)
    (Finset.card_pair hne)
  have hinf2 : ({F₀, F₁} : Finset (Finset (Fin n))).inf'
      (Finset.insert_nonempty _ _) id = F₀ ∩ F₁ := by
    rw [Finset.inf'_insert (Finset.singleton_nonempty _), Finset.inf'_singleton]; rfl
  rwa [hinf2, johnstonOneillMod3Target_one, Set.mem_singleton_iff] at h2

private lemma johnstonOneill_inter_triple_mem {n : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hℱ : IsModTown johnstonOneillMod3Target ℱ) {F₀ F₁ F₂ : Finset (Fin n)}
    (hF₀ : F₀ ∈ ℱ) (hF₁ : F₁ ∈ ℱ) (hF₂ : F₂ ∈ ℱ)
    (hne01 : F₀ ≠ F₁) (hne02 : F₀ ≠ F₂) (hne12 : F₁ ≠ F₂) :
    (((F₀ ∩ F₁) ∩ (F₀ ∩ F₂)).card : ZMod 3) ∈ ({1, 2} : Finset (ZMod 3)) := by
  let s3 : Finset (Finset (Fin n)) := {F₀, F₁, F₂}
  have hs3_card : s3.card = 2 + 1 := by
    rw [Finset.card_insert_of_notMem (by simp [hne01, hne02]), Finset.card_pair hne12]
  have h3 := hℱ 2 s3 (Finset.insert_nonempty _ _)
    (Finset.insert_subset_iff.mpr ⟨hF₀, Finset.insert_subset_iff.mpr
      ⟨hF₁, Finset.singleton_subset_iff.mpr hF₂⟩⟩) hs3_card
  have hinf3 : s3.inf' (Finset.insert_nonempty _ _) id = (F₀ ∩ F₁) ∩ (F₀ ∩ F₂) := by
    have h1 : s3.inf' (Finset.insert_nonempty _ _) id = F₀ ∩ (F₁ ∩ F₂) := by
      dsimp [s3]
      rw [Finset.inf'_insert (Finset.insert_nonempty F₁ {F₂}),
        Finset.inf'_insert (Finset.singleton_nonempty F₂), Finset.inf'_singleton]; rfl
    rw [h1]; ext x; simp [and_left_comm]
  rw [hinf3, johnstonOneillMod3Target_two] at h3
  simpa using h3

/-- Quadratic upper bound for the Johnston--O'Neill mod-`3` target: for every `n : ℕ`,
`modTownMax johnstonOneillMod3Target n ≤ 2 + n + n.choose 2`. -/
theorem modTownMax_johnstonOneill_le (n : ℕ) :
    modTownMax johnstonOneillMod3Target n ≤ 2 + n + n.choose 2 := by
  classical
  rw [modTownMax_le_iff]
  intro ℱ hℱ
  rcases ℱ.eq_empty_or_nonempty with rfl | ⟨F₀, hF₀⟩
  · simp
  · let ℱ' : Finset (Finset (Fin n)) := ℱ.erase F₀
    let interF₀ : Finset (Fin n) → Finset (Fin n) := fun F ↦ F₀ ∩ F
    have hinj : Set.InjOn interF₀ (ℱ' : Set (Finset (Fin n))) := by
      intro F₁ hF₁ F₂ hF₂ hEq
      by_contra hne
      have h2 := johnstonOneill_inter_pair_eq_zero hℱ hF₀ (Finset.erase_subset F₀ ℱ hF₁)
        fun h ↦ (Finset.mem_erase.mp hF₁).1 h.symm
      have h3 := johnstonOneill_inter_triple_mem hℱ hF₀ (Finset.erase_subset F₀ ℱ hF₁)
        (Finset.erase_subset F₀ ℱ hF₂) (fun h ↦ (Finset.mem_erase.mp hF₁).1 h.symm)
        (fun h ↦ (Finset.mem_erase.mp hF₂).1 h.symm) hne
      have hinter_eq : (F₀ ∩ F₁) ∩ (F₀ ∩ F₂) = F₀ ∩ F₁ := by
        change interF₀ F₁ ∩ interF₀ F₂ = interF₀ F₁; rw [← hEq, Finset.inter_self]
      rw [hinter_eq, h2] at h3
      exact absurd h3 (by decide)
    let 𝒜 : Finset (Finset (Fin n)) := ℱ'.image interF₀
    let L : Finset (ZMod 3) := {1, 2}
    have hmod : Set.IsModIntersectingOf 3 (L : Set (ZMod 3)) (𝒜 : Set (Finset (Fin n))) := by
      rw [Set.isModIntersectingOf_iff]
      intro A hA B hB hAB
      obtain ⟨F₁, hF₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hA)
      obtain ⟨F₂, hF₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hB)
      exact johnstonOneill_inter_triple_mem hℱ hF₀ (Finset.erase_subset F₀ ℱ hF₁)
        (Finset.erase_subset F₀ ℱ hF₂) (fun h ↦ (Finset.mem_erase.mp hF₁).1 h.symm)
        (fun h ↦ (Finset.mem_erase.mp hF₂).1 h.symm) (fun h ↦ hAB (congrArg interF₀ h))
    have hdiag : ∀ A ∈ 𝒜, (A.card : ZMod 3) ∉ L := by
      intro A hA
      obtain ⟨F₁, hF₁, rfl⟩ := Finset.mem_image.mp hA
      rw [johnstonOneill_inter_pair_eq_zero hℱ hF₀ (Finset.erase_subset F₀ ℱ hF₁)
        fun h ↦ (Finset.mem_erase.mp hF₁).1 h.symm]
      decide
    have h3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have hbound := Finset.card_le_sum_choose_of_isModIntersectingOf hmod hdiag
    have hLcard : L.card = 2 := Finset.card_pair (by decide)
    rw [hLcard, Fintype.card_fin, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, Nat.choose_zero_right, Nat.choose_one_right] at hbound
    have hcard_eq : ℱ.card = 𝒜.card + 1 := by
      rw [Finset.card_image_of_injOn hinj, Finset.card_erase_add_one hF₀]
    omega

/-- Quadratic `O(n ^ 2)` bound for `modTownMax johnstonOneillMod3Target n`. -/
theorem modTownMax_johnstonOneill_isBigO_sq :
    (fun n : ℕ ↦ (modTownMax johnstonOneillMod3Target n : ℝ)) =O[Filter.atTop]
      fun n : ℕ ↦ (n : ℝ) ^ 2 := by
  refine Asymptotics.IsBigO.of_bound 4 ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn1
  have hle_nat : modTownMax johnstonOneillMod3Target n ≤ 4 * n ^ 2 := by
    have h1 := modTownMax_johnstonOneill_le n
    have hchoose : n.choose 2 ≤ n ^ 2 := by
      rw [Nat.choose_two_right]
      exact (Nat.div_le_self _ _).trans
        ((Nat.mul_le_mul_left n (Nat.sub_le n 1)).trans_eq (sq n).symm)
    nlinarith
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
  exact_mod_cast hle_nat

private lemma modTownMax_mono_ground {m k n₁ n₂ : ℕ} (hn : n₁ ≤ n₂)
    (I : Fin k → Set (ZMod m)) : modTownMax I n₁ ≤ modTownMax I n₂ := by
  obtain ⟨ℱ, hℱ, hcard⟩ := exists_isModTown_card_eq_modTownMax I n₁
  have h := (hℱ.map (Fin.castLEEmb hn)).card_le_modTownMax
  rwa [Finset.card_map, hcard] at h

private lemma oddWeightVec_card (r : ℕ) :
    Fintype.card {a : Fin (r + 1) → ZMod 2 // ∑ i : Fin (r + 1), a i = 1} = 2 ^ r := by
  let e : {a : Fin (r + 1) → ZMod 2 // ∑ i : Fin (r + 1), a i = 1} ≃ (Fin r → ZMod 2) :=
    { toFun := fun a ↦ Fin.tail a.1
      invFun := fun v ↦ ⟨Fin.cons (1 - ∑ j : Fin r, v j) v, by
        rw [Fin.sum_univ_succ]; simp⟩
      left_inv := fun a ↦ Subtype.ext <| by
        ext i
        refine Fin.cases ?_ (fun j ↦ rfl) i
        have ha := a.2
        rw [Fin.sum_univ_succ] at ha
        simp only [Fin.cons_zero, Fin.tail]
        exact (eq_sub_of_add_eq ha).symm
      right_inv := fun v ↦ by ext j; rfl }
  rw [Fintype.card_congr e, Fintype.card_fun, ZMod.card, Fintype.card_fin]

private lemma linearIndependent_of_oddWeightVec_injective {r d : ℕ} (hd : d ≤ 3)
    (u : Fin d → {a : Fin r → ZMod 2 // ∑ i : Fin r, a i = 1}) (hu : Function.Injective u) :
    LinearIndependent (ZMod 2) (fun j ↦ (u j).1) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hsum : ∑ j : Fin d, c j = 0 := by
    have h0 := congrArg (fun v : Fin r → ZMod 2 ↦ ∑ i : Fin r, v i) hc
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      Finset.sum_const_zero] at h0
    rw [Finset.sum_comm] at h0
    simpa only [← Finset.mul_sum, (u _).2, mul_one] using h0
  have hpair : ∀ j₁ j₂ : Fin d, j₁ ≠ j₂ → (u j₁).1 + (u j₂).1 ≠ 0 := fun j₁ j₂ hne heq ↦ by
    have hu_eq : (u j₁).1 = (u j₂).1 := by
      ext i
      have hi := congrFun heq i
      simp only [Pi.add_apply, Pi.zero_apply] at hi
      rw [← zero_add ((u j₂).1 i), ← CharTwo.add_self_eq_zero ((u j₁).1 i), add_assoc, hi,
        add_zero]
    exact hne (hu (Subtype.ext hu_eq))
  rcases d with _ | _ | _ | _ | d
  · intro j; exact j.elim0
  · intro j; fin_cases j; simpa using hsum
  · rw [Fin.sum_univ_two] at hc hsum
    have h2 : ∀ x y : ZMod 2, x + y = 0 → (x = 0 ∧ y = 0) ∨ (x = 1 ∧ y = 1) := by decide
    rcases h2 (c 0) (c 1) hsum with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · intro j; fin_cases j <;> [exact h0; exact h1]
    · simp only [h0, h1, one_smul] at hc; exact absurd hc (hpair 0 1 (by decide))
  · rw [Fin.sum_univ_three] at hc hsum
    have h3 : ∀ x y z : ZMod 2, x + y + z = 0 →
        (x = 0 ∧ y = 0 ∧ z = 0) ∨ (x = 0 ∧ y = 1 ∧ z = 1) ∨
          (x = 1 ∧ y = 0 ∧ z = 1) ∨ (x = 1 ∧ y = 1 ∧ z = 0) := by decide
    rcases h3 (c 0) (c 1) (c 2) hsum with
        ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
    · intro j; fin_cases j <;> [exact h0; exact h1; exact h2]
    · simp only [h0, h1, h2, zero_smul, zero_add, one_smul] at hc
      exact absurd hc (hpair 1 2 (by decide))
    · simp only [h0, h1, h2, zero_smul, add_zero, one_smul] at hc
      exact absurd hc (hpair 0 2 (by decide))
    · simp only [h0, h1, h2, zero_smul, add_zero, one_smul] at hc
      exact absurd hc (hpair 0 1 (by decide))
  · omega

private lemma card_filter_dotProduct_eq_one {r d : ℕ} (u : Fin d → Fin r → ZMod 2)
    (hu : LinearIndependent (ZMod 2) u) :
    (Finset.univ.filter (fun x : Fin r → ZMod 2 ↦ ∀ j : Fin d, u j ⬝ᵥ x = 1)).card =
      2 ^ (r - d) := by
  classical
  let L : (Fin r → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2) :=
    { toFun := fun x j ↦ u j ⬝ᵥ x
      map_add' := fun x y ↦ by ext j; simp [dotProduct_add]
      map_smul' := fun c x ↦ by ext j; simp [dotProduct_smul] }
  let W : Submodule (ZMod 2) (Fin r → ZMod 2) := Submodule.span (ZMod 2) (Set.range u)
  have hker : LinearMap.ker L = W.euclideanDual := by
    ext x
    rw [LinearMap.mem_ker, Submodule.mem_euclideanDual_span, funext_iff]
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, Set.mem_range,
      forall_exists_index]
    exact ⟨fun h y j hy ↦ hy ▸ h j, fun h j ↦ h j rfl⟩
  have hfinW : Module.finrank (ZMod 2) W = d := by rw [finrank_span_eq_card hu, Fintype.card_fin]
  have hdual := W.finrank_add_finrank_euclideanDual
  rw [Fintype.card_fin, ← hker, hfinW] at hdual
  have hker_dim : Module.finrank (ZMod 2) (LinearMap.ker L) = r - d := by omega
  have hrk := LinearMap.finrank_range_add_finrank_ker L
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrk
  have hrange : LinearMap.range L = ⊤ := Submodule.eq_top_of_finrank_eq
    (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]; omega)
  obtain ⟨x₀, hx₀⟩ := (LinearMap.range_eq_top.mp hrange) (fun _ ↦ 1)
  let e : {x : Fin r → ZMod 2 // ∀ j : Fin d, u j ⬝ᵥ x = 1} ≃ LinearMap.ker L :=
    { toFun := fun x ↦ ⟨x.1 - x₀, LinearMap.mem_ker.mpr (by
        rw [map_sub, hx₀]; ext j
        simpa [L, LinearMap.coe_mk, AddHom.coe_mk] using sub_eq_zero.mpr (x.2 j))⟩
      invFun := fun y ↦ ⟨y.1 + x₀, fun j ↦ by
        have hy := congrFun (LinearMap.mem_ker.mp y.2) j
        have h1 := congrFun hx₀ j
        simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hy h1
        rw [dotProduct_add, hy, h1, zero_add]⟩
      left_inv := fun x ↦ Subtype.ext (sub_add_cancel x.1 x₀)
      right_inv := fun y ↦ Subtype.ext (add_sub_cancel_right y.1 x₀) }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_eq_nat_card,
    Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod, hker_dim]

private lemma three_dvd_four_pow_sub_one (s : ℕ) : 3 ∣ 4 ^ s - 1 := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hpos : 1 ≤ 4 ^ s := Nat.one_le_pow s 4 (by omega)
    rw [show 4 ^ (s + 1) - 1 = 4 * (4 ^ s - 1) + 3 by rw [pow_succ']; omega]
    exact dvd_add (dvd_mul_of_dvd_right ih 4) dvd_rfl

private lemma johnstonOneill_pow_four_lower (s : ℕ) (hs : 1 ≤ s) :
    4 ^ s - 1 ≤ modTownMax johnstonOneillMod3Target (3 * 4 ^ s - 1) := by
  classical
  have h2to4 : ∀ u : ℕ, 2 ^ (2 * u) = 4 ^ u := fun u ↦ by rw [pow_mul]; norm_num
  let r : ℕ := 2 * s + 1
  let m : ℕ := 4 ^ s - 1
  have hm_le : m ≤ 2 ^ (2 * s) := by simp [m, h2to4 s]
  have hm3 : 3 ∣ m := three_dvd_four_pow_sub_one s
  have hm_ge3 : 3 ≤ m := by
    have h4 : 4 ≤ 4 ^ s := by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 4) hs
    omega
  let OddVec := {a : Fin r → ZMod 2 // ∑ i : Fin r, a i = 1}
  have hcard_odd : Fintype.card OddVec = 2 ^ (2 * s) := by simpa [r] using oddWeightVec_card (2 * s)
  let eqv : OddVec ≃ Fin (2 ^ (2 * s)) := Fintype.equivFinOfCardEq hcard_odd
  let e : Fin m ↪ OddVec := (Fin.castLEEmb hm_le).trans eqv.symm.toEmbedding
  let S : Fin m → Finset (Fin r → ZMod 2) := fun a ↦
    Finset.univ.filter (fun x : Fin r → ZMod 2 ↦ (e a).1 ⬝ᵥ x = 1)
  let T : Fin m → Finset (Fin m) := fun a ↦ Finset.univ.erase a
  let F : Fin m → Finset ((Fin r → ZMod 2) ⊕ Fin m) := fun a ↦ (S a).disjSum (T a)
  have hFinj : Function.Injective F := fun a b hEq ↦ by
    by_contra hne
    have hmem : Sum.inr a ∈ F b :=
      Finset.inr_mem_disjSum.mpr (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)
    rw [← hEq] at hmem
    exact (Finset.mem_erase.mp (Finset.inr_mem_disjSum.mp hmem)).1 rfl
  let ℱ : Finset (Finset ((Fin r → ZMod 2) ⊕ Fin m)) := Finset.univ.image F
  have hℱ_card : ℱ.card = m := by
    rw [Finset.card_image_of_injOn (fun a _ b _ h ↦ hFinj h), Finset.card_univ, Fintype.card_fin]
  have hℱ_town : IsModTown johnstonOneillMod3Target ℱ := by
    rw [isModTown_iff]
    intro i t ht htSub htcard
    have htSub' : t ⊆ Finset.univ.image F := htSub
    let A : Finset (Fin m) := Finset.univ.filter (fun a ↦ F a ∈ t)
    have hA_img : A.image F = t := by
      ext B
      simp only [Finset.mem_image, A, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨a, ha, heq⟩ ↦ heq ▸ ha, fun hB ↦ ?_⟩
      obtain ⟨a, _, heq⟩ := Finset.mem_image.mp (htSub' hB)
      exact ⟨a, heq ▸ hB, heq⟩
    have hA : A.Nonempty := by rw [← hA_img] at ht; exact Finset.image_nonempty.mp ht
    have hAcard : A.card = i.1 + 1 := by
      rw [← hA_img, Finset.card_image_of_injOn (fun a _ b _ h ↦ hFinj h)] at htcard
      exact htcard
    have hinf_eq : t.inf' ht id = (A.inf' hA S).disjSum (A.inf' hA T) := by
      have hinf1 : t.inf' ht id = (A.image F).inf' (hA.image F) id :=
        Finset.inf'_congr ht hA_img.symm fun _ _ ↦ rfl
      rw [hinf1, Finset.inf'_image]; ext z; rcases z with x | b <;>
        simp [F, Finset.mem_inf', Finset.inl_mem_disjSum, Finset.inr_mem_disjSum]
    have hT_card : (A.inf' hA T).card = m - (i.1 + 1) := by
      have hTeq : A.inf' hA T = Finset.univ \ A := by
        ext b
        simp only [Finset.mem_inf', T, Finset.mem_erase, Finset.mem_univ, and_true,
          Finset.mem_sdiff, true_and, ne_eq]
        exact ⟨fun h hb ↦ h b hb rfl, fun hb a ha heq ↦ hb (heq ▸ ha)⟩
      rw [hTeq, Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ,
        Fintype.card_fin, hAcard]
    have hS_card : (A.inf' hA S).card = 2 ^ (r - (i.1 + 1)) := by
      let eqA : Fin (i.1 + 1) ≃ A := (Fintype.equivFinOfCardEq (by simp [hAcard])).symm
      let u : Fin (i.1 + 1) → OddVec := fun j ↦ e (eqA j).1
      have hlin := linearIndependent_of_oddWeightVec_injective (by omega : i.1 + 1 ≤ 3) u
        (e.injective.comp (Subtype.coe_injective.comp eqA.injective))
      have hSeq : A.inf' hA S =
          Finset.univ.filter (fun x : Fin r → ZMod 2 ↦ ∀ j : Fin (i.1 + 1), (u j).1 ⬝ᵥ x = 1) := by
        ext x; simp only [Finset.mem_inf', S, Finset.mem_filter, Finset.mem_univ, true_and, u]
        exact ⟨fun h j ↦ h (eqA j).1 (eqA j).2,
          fun h a ha ↦ by simpa [eqA.apply_symm_apply ⟨a, ha⟩] using h (eqA.symm ⟨a, ha⟩)⟩
      rw [hSeq, card_filter_dotProduct_eq_one _ hlin]
    rw [hinf_eq, Finset.card_disjSum, hS_card, hT_card]
    have hm_mod : (m : ZMod 3) = 0 := (ZMod.natCast_eq_zero_iff m 3).mpr hm3
    have h4_mod : ∀ k : ℕ, ((4 ^ k : ℕ) : ZMod 3) = 1 := fun k ↦ by
      rw [Nat.cast_pow, show ((4 : ℕ) : ZMod 3) = 1 by decide, one_pow]
    fin_cases i
    · change ((2 ^ (r - (0 + 1)) + (m - (0 + 1)) : ℕ) : ZMod 3) ∈ johnstonOneillMod3Target 0
      rw [show r - (0 + 1) = 2 * s by dsimp [r], h2to4, Nat.cast_add,
        Nat.cast_sub (by omega : 1 ≤ m), hm_mod, h4_mod s, johnstonOneillMod3Target_zero,
        Set.mem_singleton_iff]
      decide
    · change ((2 ^ (r - (1 + 1)) + (m - (1 + 1)) : ℕ) : ZMod 3) ∈ johnstonOneillMod3Target 1
      rw [show r - (1 + 1) = 2 * (s - 1) + 1 by dsimp [r]; omega, pow_succ', h2to4,
        Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ m), hm_mod, h4_mod (s - 1),
        johnstonOneillMod3Target_one, Set.mem_singleton_iff]
      decide
    · change ((2 ^ (r - (2 + 1)) + (m - (2 + 1)) : ℕ) : ZMod 3) ∈ johnstonOneillMod3Target 2
      rw [show r - (2 + 1) = 2 * (s - 1) by dsimp [r]; omega, h2to4, Nat.cast_add,
        Nat.cast_sub (by omega : 3 ≤ m), hm_mod, h4_mod (s - 1), johnstonOneillMod3Target_two]
      left; decide
  have hle := hℱ_town.card_le_modTownMax_fintype
  have hcardU : Fintype.card ((Fin r → ZMod 2) ⊕ Fin m) = 3 * 4 ^ s - 1 := by
    rw [Fintype.card_sum, Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_fin]
    have hpow : 2 ^ r = 2 * 4 ^ s := by dsimp [r]; rw [pow_succ', h2to4]
    dsimp [m] at *; omega
  rwa [hℱ_card, hcardU] at hle

/-- Linear lower bound for the Johnston--O'Neill mod-`3` target: there exists `c > 0` such that
eventually `c * n ≤ modTownMax johnstonOneillMod3Target n`. -/
theorem modTownMax_johnstonOneill_linear_lower :
    ∃ c > 0, ∀ᶠ n : ℕ in Filter.atTop,
      c * (n : ℝ) ≤ (modTownMax johnstonOneillMod3Target n : ℝ) := by
  refine ⟨1 / 16, by norm_num, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 11] with n hn11
  let S : Finset ℕ := (Finset.range (n + 1)).filter (fun s ↦ 1 ≤ s ∧ 3 * 4 ^ s - 1 ≤ n)
  have h1S : 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, by omega⟩
  let s : ℕ := S.max' ⟨1, h1S⟩
  have hsS := S.max'_mem ⟨1, h1S⟩
  have hs1 : 1 ≤ s := (Finset.mem_filter.mp hsS).2.1
  have hs_le : 3 * 4 ^ s - 1 ≤ n := (Finset.mem_filter.mp hsS).2.2
  have hs_lt_n : s + 1 < n + 1 := by
    have h4 : s < 4 ^ s := Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left (by omega) s)
    omega
  have hn_lt : n < 3 * 4 ^ (s + 1) - 1 := by
    by_contra hge
    exact (fun h ↦ not_le_of_gt (Nat.lt_succ_self s) (S.le_max' (s + 1) h))
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hs_lt_n, by omega, not_lt.mp hge⟩)
  have h4s4 : 4 ≤ 4 ^ s := by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 4) hs1
  have hn_bound : n ≤ 16 * (4 ^ s - 1) := by have hpow := pow_succ' 4 s; omega
  have htown_ge := (johnstonOneill_pow_four_lower s hs1).trans (modTownMax_mono_ground hs_le _)
  have hreal_bound : (n : ℝ) ≤ 16 * ((4 ^ s - 1 : ℕ) : ℝ) := by exact_mod_cast hn_bound
  have hreal_town : ((4 ^ s - 1 : ℕ) : ℝ) ≤ (modTownMax johnstonOneillMod3Target n : ℝ) :=
    Nat.cast_le.mpr htown_ge
  linarith

/-- Open problem (`\label{sec:remark}`): a proposed asymptotic profile `h k α : ℕ → ℝ` solves
the partial `α`-town asymptotics problem if for all `1 ≤ k` and `α : Fin k → Option (ZMod 2)`,
`modTownMax` with targets `Option.elim (α i) Set.univ (fun a ↦ {a})` is asymptotically
equivalent to `h k α` as `n → ∞`. -/
def PartialAlphaTownAsymptoticsProblem
    (h : ∀ k : ℕ, (Fin k → Option (ZMod 2)) → ℕ → ℝ) : Prop :=
  ∀ {k : ℕ}, 1 ≤ k → ∀ (α : Fin k → Option (ZMod 2)),
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ ↦ (modTownMax (fun i ↦ Option.elim (α i) Set.univ (fun a ↦ {a})) n : ℝ))
      (h k α)

theorem partialAlphaTownAsymptoticsProblem_def
    (h : ∀ k : ℕ, (Fin k → Option (ZMod 2)) → ℕ → ℝ) :
    PartialAlphaTownAsymptoticsProblem h =
      (∀ {k : ℕ}, 1 ≤ k → ∀ (α : Fin k → Option (ZMod 2)),
        Asymptotics.IsEquivalent Filter.atTop
          (fun n : ℕ ↦ (modTownMax (fun i ↦ Option.elim (α i) Set.univ (fun a ↦ {a})) n : ℝ))
          (h k α)) := rfl

@[simp, grind =]
theorem partialAlphaTownAsymptoticsProblem_iff
    {h : ∀ k : ℕ, (Fin k → Option (ZMod 2)) → ℕ → ℝ} :
    PartialAlphaTownAsymptoticsProblem h ↔
      (∀ {k : ℕ}, 1 ≤ k → ∀ (α : Fin k → Option (ZMod 2)),
        Asymptotics.IsEquivalent Filter.atTop
          (fun n : ℕ ↦ (modTownMax (fun i ↦ Option.elim (α i) Set.univ (fun a ↦ {a})) n : ℝ))
          (h k α)) := Iff.rfl

/-- Open problem (`\label{sec:remark}`): a proposed asymptotic profile `h k ℓ : ℕ → ℝ` solves
the unbounded single-coordinate `α`-ville asymptotics problem if for all `2 ≤ ℓ ≤ k` where `ℓ`
is not a power of `2`, `villeMax (villeMask k ℓ) n` is asymptotically equivalent to `h k ℓ n`
as `n → ∞`. -/
def UnboundedAlphaVilleAsymptoticsProblem (h : ℕ → ℕ → ℕ → ℝ) : Prop :=
  ∀ {k ℓ : ℕ}, 2 ≤ ℓ → ℓ ≤ k → (¬ ∃ t : ℕ, ℓ = 2 ^ t) →
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ ↦ (villeMax (villeMask k ℓ) n : ℝ)) (h k ℓ)

theorem unboundedAlphaVilleAsymptoticsProblem_def (h : ℕ → ℕ → ℕ → ℝ) :
    UnboundedAlphaVilleAsymptoticsProblem h =
      (∀ {k ℓ : ℕ}, 2 ≤ ℓ → ℓ ≤ k → (¬ ∃ t : ℕ, ℓ = 2 ^ t) →
        Asymptotics.IsEquivalent Filter.atTop
          (fun n : ℕ ↦ (villeMax (villeMask k ℓ) n : ℝ)) (h k ℓ)) := rfl

@[simp, grind =]
theorem unboundedAlphaVilleAsymptoticsProblem_iff {h : ℕ → ℕ → ℕ → ℝ} :
    UnboundedAlphaVilleAsymptoticsProblem h ↔
      (∀ {k ℓ : ℕ}, 2 ≤ ℓ → ℓ ≤ k → (¬ ∃ t : ℕ, ℓ = 2 ^ t) →
        Asymptotics.IsEquivalent Filter.atTop
          (fun n : ℕ ↦ (villeMax (villeMask k ℓ) n : ℝ)) (h k ℓ)) := Iff.rfl

/-- Open problem (`\label{sec:remark}`): a function `h : ℕ → ℝ` solves the Johnston--O'Neill
mod-`3` asymptotics problem if `modTownMax johnstonOneillMod3Target n` is asymptotically
equivalent to `h n` as `n → ∞`. -/
def JohnstonOneillMod3AsymptoticsProblem (h : ℕ → ℝ) : Prop :=
  Asymptotics.IsEquivalent Filter.atTop
    (fun n : ℕ ↦ (modTownMax johnstonOneillMod3Target n : ℝ)) h

theorem johnstonOneillMod3AsymptoticsProblem_def (h : ℕ → ℝ) :
    JohnstonOneillMod3AsymptoticsProblem h =
      Asymptotics.IsEquivalent Filter.atTop
        (fun n : ℕ ↦ (modTownMax johnstonOneillMod3Target n : ℝ)) h := rfl

@[simp, grind =]
theorem johnstonOneillMod3AsymptoticsProblem_iff {h : ℕ → ℝ} :
    JohnstonOneillMod3AsymptoticsProblem h ↔
      Asymptotics.IsEquivalent Filter.atTop
        (fun n : ℕ ↦ (modTownMax johnstonOneillMod3Target n : ℝ)) h := Iff.rfl

/-- Consistency with `Finset.thm_main_all_k`: any solution `h` to
`PartialAlphaTownAsymptoticsProblem` matches `townMax β n` asymptotically on total vectors
`fun i ↦ some (β i)`. -/
theorem isEquivalent_of_partialAlphaTownAsymptoticsProblem
    {h : ∀ k : ℕ, (Fin k → Option (ZMod 2)) → ℕ → ℝ}
    (hh : PartialAlphaTownAsymptoticsProblem h) {k : ℕ} (hk : 1 ≤ k) (β : Fin k → ZMod 2) :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ ↦ (townMax β n : ℝ))
      (h k (fun i ↦ some (β i))) := by
  have heq : (fun n : ℕ ↦ (townMax β n : ℝ)) =
      fun n : ℕ ↦ (modTownMax (fun i ↦ Option.elim (some (β i)) Set.univ (fun a ↦ {a})) n : ℝ) := by
    funext n; rw [townMax_eq_modTownMax]; rfl
  rw [heq]
  exact hh hk (fun i ↦ some (β i))

/-- Any solution `h` to `UnboundedAlphaVilleAsymptoticsProblem` satisfies the `Ω(n ^ (1 / ℓ))`
lower bound whenever `2 ≤ ℓ ≤ k` and `ℓ` is not a power of `2`. -/
theorem unboundedAlphaVilleAsymptoticsProblem_rpow_le {h : ℕ → ℕ → ℕ → ℝ}
    (hh : UnboundedAlphaVilleAsymptoticsProblem h) {k ℓ : ℕ} (hℓ2 : 2 ≤ ℓ) (hℓk : ℓ ≤ k)
    (hpow : ¬ ∃ t : ℕ, ℓ = 2 ^ t) :
    ∀ᶠ n : ℕ in Filter.atTop, (1 / 2 : ℝ) * (n : ℝ) ^ (1 / (ℓ : ℝ)) ≤ h k ℓ n := by
  have h1 := (hh hℓ2 hℓk hpow).symm.isLittleO.bound (by norm_num : (0 : ℝ) < 1 / 2)
  filter_upwards [h1, eventually_villeMax_rpow_le_of_not_pow_two hℓ2 hℓk hpow] with n hn hlb
  have hv_nn : 0 ≤ (villeMax (villeMask k ℓ) n : ℝ) := Nat.cast_nonneg _
  rw [Pi.sub_apply, Real.norm_eq_abs, Real.norm_of_nonneg hv_nn] at hn
  have hdiff := (abs_sub_le_iff.mp hn).2
  linarith

/-- Any solution `h` to `JohnstonOneillMod3AsymptoticsProblem` satisfies `Ω(n) ≤ h n ≤ O(n ^ 2)`. -/
theorem johnstonOneillMod3AsymptoticsProblem_bounds {h : ℕ → ℝ}
    (hh : JohnstonOneillMod3AsymptoticsProblem h) :
    (∃ c > 0, ∀ᶠ n : ℕ in Filter.atTop, c * (n : ℝ) ≤ h n) ∧
      (h =O[Filter.atTop] fun n : ℕ ↦ (n : ℝ) ^ 2) := by
  refine ⟨?_, hh.symm.isBigO.trans modTownMax_johnstonOneill_isBigO_sq⟩
  obtain ⟨c, hc, hlin⟩ := modTownMax_johnstonOneill_linear_lower
  refine ⟨c / 2, half_pos hc, ?_⟩
  have h1 := hh.symm.isLittleO.bound (by norm_num : (0 : ℝ) < 1 / 2)
  filter_upwards [h1, hlin] with n hn hlin_n
  rw [Pi.sub_apply, Real.norm_eq_abs, Real.norm_of_nonneg (Nat.cast_nonneg _)] at hn
  have hdiff := (abs_sub_le_iff.mp hn).2
  linarith

end ConcludingRemarks

/-! ### 4. Joint Intended-Domain Non-Vacuity Witnesses -/

section Witnesses

/-- Intended-domain witness for `Finset.thm_main_repaired` at `k = 4`, `lv = 2`, `grd = 1`:
`α = truncVec 4 (canonicalVec 3)` satisfies `townMax α n ~ √2 * √n` as `n → ∞`. -/
theorem thm_main_repaired_grade_one_witness :
    let α : Fin 4 → ZMod 2 := truncVec 4 (canonicalVec 3)
    canonicalLevel α = 2 ∧ canonicalGrade α = 1 ∧
      Asymptotics.IsEquivalent Filter.atTop
        (fun n : ℕ ↦ (townMax α n : ℝ))
        (fun n : ℕ ↦ Real.sqrt 2 * Real.sqrt (n : ℝ)) := by
  let α : Fin 4 → ZMod 2 := truncVec 4 (canonicalVec 3)
  have hlev : canonicalLevel α = 2 := by
    simpa [α] using canonicalLevel_canonicalVec (3 : Fin 4)
  have hgrd : canonicalGrade α = 1 :=
    (canonicalGrade_eq_one_iff α).mpr ⟨by omega, fun hlt ↦ by omega⟩
  refine ⟨hlev, hgrd, ?_⟩
  rcases thm_main_repaired (by omega : 2 ≤ 4) α with
      ⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨_, _, heq⟩ | ⟨_, hg2, _⟩
  · omega
  · omega
  · have hrpow : (fun n : ℕ ↦ ((canonicalLevel α)! : ℝ) ^ (1 / (canonicalLevel α : ℝ)) *
        (n : ℝ) ^ (1 / (canonicalLevel α : ℝ))) =
        fun n : ℕ ↦ Real.sqrt 2 * Real.sqrt (n : ℝ) := by
      funext n
      rw [hlev, Nat.factorial_two, Nat.cast_ofNat, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
    rwa [hrpow] at heq
  · omega

/-- Intended-domain witness for `Finset.thm_main_repaired` at `k = 5`, `lv = 2`, `grd = 2`:
`α = truncVec 5 (canonicalVec 3) + truncVec 5 (canonicalVec 4)` satisfies `townMax α n ~ √n` as
`n → ∞`. -/
theorem thm_main_repaired_grade_two_witness :
    let α : Fin 5 → ZMod 2 := truncVec 5 (canonicalVec 3) + truncVec 5 (canonicalVec 4)
    canonicalLevel α = 2 ∧ canonicalGrade α = 2 ∧
      Asymptotics.IsEquivalent Filter.atTop
        (fun n : ℕ ↦ (townMax α n : ℝ))
        (fun n : ℕ ↦ Real.sqrt (n : ℝ)) := by
  let α : Fin 5 → ZMod 2 := truncVec 5 (canonicalVec 3) + truncVec 5 (canonicalVec 4)
  have hcoeff : ∀ q : Fin 5, canonicalCoeff α q =
      (if (3 : Fin 5) = q then 1 else 0) + (if (4 : Fin 5) = q then 1 else 0) := fun q ↦ by
    dsimp [α]
    rw [canonicalCoeff_add]
    exact congrArg₂ (· + ·) (canonicalCoeff_canonicalVec (3 : Fin 5) q)
      (canonicalCoeff_canonicalVec (4 : Fin 5) q)
  have hlev : canonicalLevel α = 2 := by
    refine le_antisymm ((canonicalLevel_le_iff α 2).mpr fun q hq ↦ ?_) ?_
    · rw [hcoeff q]
      fin_cases q <;> simp at hq ⊢
    · have hmem : (3 : Fin 5) ∈ Finset.univ.filter (fun p : Fin 5 ↦ canonicalCoeff α p ≠ 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hcoeff]; decide⟩
      have hsup := Finset.le_sup (f := fun p : Fin 5 ↦ (p.1 + 1) / 2) hmem
      rw [← canonicalLevel_def α] at hsup
      simpa using hsup
  have hgrd : canonicalGrade α = 2 := by
    rw [canonicalGrade_eq_two_iff]
    refine ⟨by omega, by omega, ?_, ?_⟩
    · have hp1 : (⟨2 * canonicalLevel α - 1, by omega⟩ : Fin 5) = 3 := Fin.ext (by simp [hlev])
      rw [hp1, hcoeff]; decide
    · have hp2 : (⟨2 * canonicalLevel α, by omega⟩ : Fin 5) = 4 := Fin.ext (by simp [hlev])
      rw [hp2, hcoeff]; decide
  refine ⟨hlev, hgrd, ?_⟩
  rcases thm_main_repaired (by omega : 2 ≤ 5) α with
      ⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨_, hg1, _⟩ | ⟨_, _, heq⟩
  · omega
  · omega
  · omega
  · have hrpow : (fun n : ℕ ↦ (((canonicalLevel α)! : ℝ) / 2) ^ (1 / (canonicalLevel α : ℝ)) *
        (n : ℝ) ^ (1 / (canonicalLevel α : ℝ))) =
        fun n : ℕ ↦ Real.sqrt (n : ℝ) := by
      funext n
      rw [hlev, Nat.factorial_two, Nat.cast_ofNat, div_self (by norm_num),
        Real.one_rpow, one_mul, Real.sqrt_eq_rpow]
    rwa [hrpow] at heq

/-- Joint boundedness/unboundedness witnesses for `Finset.villeMax_bddAbove_iff` at `k = 4`:
`villeMax (villeMask 4 4)` is bounded above while `villeMax (villeMask 4 3)` is unbounded. -/
theorem villeMax_bddAbove_fin_four_witnesses :
    BddAbove (Set.range (villeMax (villeMask 4 4))) ∧
      ¬ BddAbove (Set.range (villeMax (villeMask 4 3))) := by
  refine ⟨(villeMax_bddAbove_iff (k := 4) (ℓ := 4) (by omega) le_rfl).mpr ⟨2, rfl⟩, ?_⟩
  rw [villeMax_bddAbove_iff (k := 4) (ℓ := 3) (by omega) (by omega)]
  rintro ⟨t, ht⟩
  have hlt : t < 2 := by
    by_contra hge
    have h4 : 4 ≤ 2 ^ t := by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) (not_lt.mp hge)
    omega
  interval_cases t <;> omega

/-- Sanity witness for `Finset.JohnstonOneillMod3AsymptoticsProblem`: the constant function `1`
cannot solve the problem because `modTownMax johnstonOneillMod3Target n` grows at least
linearly in `n`. -/
theorem not_johnstonOneillMod3AsymptoticsProblem_one :
    ¬ JohnstonOneillMod3AsymptoticsProblem (fun _ ↦ 1) := by
  intro h
  obtain ⟨⟨c, hc, hlin⟩, _⟩ := johnstonOneillMod3AsymptoticsProblem_bounds h
  obtain ⟨n, hlin_n, hbig⟩ :=
    (hlin.and (tendsto_natCast_atTop_atTop.eventually (Filter.eventually_gt_atTop (1 / c)))).exists
  have h1 : 1 < c * (n : ℝ) := by simpa [mul_comm] using (div_lt_iff₀ hc).mp hbig
  linarith

end Witnesses

end Papers.arxiv_2606_11139

end
