module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mélodie Andrieu, "Infinite Words with very
   Low Factor Complexity: an introduction to Combinatorics on Words", arXiv:2603.07816,
   https://arxiv.org/abs/2603.07816. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.InfiniteWord
public import Papers.arxiv_2603_07816.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2603_07816.MorseHedlund
import Papers.arxiv_2603_07816.SturmianFrequencies
import Papers.arxiv_2603_07816.SturmianRenorm
import Papers.arxiv_2603_07816.SturmianStandard
import Papers.arxiv_2603_07816.Tijdeman

/-!
# Minimal Complexity of d-ary Words, Disguised Sturmians, and Rational Dependence

This module formalizes Chapter 2, Sections 2–3 (lines 1170–1220 and 1270–1274) of Mélodie
Andrieu's lecture notes *Infinite Words with very Low Factor Complexity: an introduction to
Combinatorics on Words* (`arXiv:2603.07816`) under standard Lean axioms.

## Main declarations

* Absolute minimal complexity (`th:absolute_minimum`, L1179–1185):
  `complexity_ge_card_of_isDAry`, `minimalPeriodicWord`, `minimalPeriodicWord_isDAry`,
  `oneSidedComplexity_minimalPeriodicWord`, `exists_minimal_periodic_word`.
* Minimal complexity of non-eventually-periodic `d`-ary words (Theorem L1195–1202):
  `complexity_ge_add_sub_one_of_not_eventuallyPeriodic`, `prefixThenShiftWord`,
  `prefixThenShiftWord_isDAry`, `prefixThenShiftWord_not_eventuallyPeriodic`,
  `oneSidedComplexity_prefixThenShiftWord`, `exists_non_eventuallyPeriodic_dAry_complexity`.
* Disguised Sturmian words (`exo:disguised_sturmian_word`, L1215–1220):
  `disguisedFiller`, `disguisedSubst`, `disguisedSubst3`, `disguisedSubst_three`,
  `disguisedSubst_ne_nil`, `disguisedSubst3_ne_nil`, `substInf_disguisedSubst_isDAry`,
  `substInf_disguisedSubst_not_eventuallyPeriodic`,
  `substInf_disguisedSubst_isUniformlyRecurrent`,
  `oneSidedComplexity_substInf_disguisedSubst`, `oneSidedComplexity_substInf_disguisedSubst3`.
* Morse–Hedlund implies rational dependence (`prop:MH_equiv_RI`, L1270–1274):
  `hasLetterFreqs_and_not_rationallyIndependent_of_eventuallyPeriodic`,
  `hasLetterFreqs_and_not_rationallyIndependent_of_complexity_le`.

## Source correspondence

Corresponds to `Valpo_Lecture.tex` (`arXiv:2603.07816`),
Chapter 2, Sections 2–3:
* `th:absolute_minimum` (L1179–1185): `complexity_ge_card_of_isDAry`,
  `exists_minimal_periodic_word`.
* Theorem (L1195–1202, repairing the typo `n - d - 1` to `n + d - 1`):
  `complexity_ge_add_sub_one_of_not_eventuallyPeriodic`,
  `exists_non_eventuallyPeriodic_dAry_complexity`.
* Exercise `exo:disguised_sturmian_word` (L1215–1220): `disguisedSubst3`, `disguisedSubst`,
  `substInf_disguisedSubst_isDAry`, `substInf_disguisedSubst_not_eventuallyPeriodic`,
  `substInf_disguisedSubst_isUniformlyRecurrent`, `oneSidedComplexity_substInf_disguisedSubst`,
  `oneSidedComplexity_substInf_disguisedSubst3`.
* Proposition `prop:MH_equiv_RI` (L1270–1274):
  `hasLetterFreqs_and_not_rationallyIndependent_of_complexity_le`.

## Formalization Notes

In `Valpo_Lecture.tex` line 1196, the printed formula `p_w(n) = n - d - 1` is a typographical
slip for `p_w(n) = n + d - 1`, as confirmed by the surrounding prose (L1193) and proof (L1201).
-/

public section

open Filter InfiniteWord Set Topology

namespace Papers.arxiv_2603_07816

/-! ### 1. Absolute Minimal Complexity (`th:absolute_minimum`, L1179–1185) -/

section AbsoluteMinimum

/-- Theorem `th:absolute_minimum` (first part, L1179–1181): if `w` is `d`-ary (`p_w(1) = d`),
then `p_w(n) ≥ d` for every `n ≥ 1`. -/
theorem complexity_ge_card_of_isDAry {α : Type*} [Finite α] {d : ℕ} {w : ℕ → α}
    (hw : IsDAry d w) {n : ℕ} (hn : 1 ≤ n) :
    d ≤ InfiniteWord.oneSidedComplexity w n :=
  (isDAry_iff.mp hw).symm.trans_le (oneSidedComplexity_mono w hn)

/-- The canonical periodic `d`-ary word `(0 1 ... (d - 1))^ω` on `Fin d` (`1 ≤ d`). -/
def minimalPeriodicWord (d : ℕ) (hd : 1 ≤ d) (n : ℕ) : Fin d :=
  ⟨n % d, Nat.mod_lt n hd⟩

/-- Definitional expansion of `minimalPeriodicWord`. -/
theorem minimalPeriodicWord_def (d : ℕ) (hd : 1 ≤ d) :
    minimalPeriodicWord d hd = fun n ↦ ⟨n % d, Nat.mod_lt n hd⟩ := by rfl

@[simp]
theorem minimalPeriodicWord_apply (d : ℕ) (hd : 1 ≤ d) (n : ℕ) :
    minimalPeriodicWord d hd n = ⟨n % d, Nat.mod_lt n hd⟩ := by rfl

private lemma infSlice_minimalPeriodicWord_mod (d : ℕ) (hd : 1 ≤ d) (i n : ℕ) :
    infSlice (minimalPeriodicWord d hd) i n = infSlice (minimalPeriodicWord d hd) (i % d) n :=
  List.ext_getElem (by simp) fun j _ _ ↦ by
    simp only [getElem_infSlice, minimalPeriodicWord_apply, Fin.mk.injEq]
    simp only [Nat.add_mod, Nat.mod_mod]

/-- For `n ≥ 1`, `minimalPeriodicWord d hd` has exact factor complexity `p_w(n) = d`. -/
theorem oneSidedComplexity_minimalPeriodicWord {d : ℕ} (hd : 1 ≤ d) {n : ℕ} (hn : 1 ≤ n) :
    InfiniteWord.oneSidedComplexity (minimalPeriodicWord d hd) n = d := by
  let w := minimalPeriodicWord d hd
  rw [oneSidedComplexity_def]
  have hlang : oneSidedLanguageOfLength w n = (fun r : Fin d ↦ infSlice w r.1 n) '' Set.univ := by
    ext u; simp only [mem_oneSidedLanguageOfLength_iff, Set.mem_image, Set.mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨⟨i % d, Nat.mod_lt i hd⟩,
      (infSlice_minimalPeriodicWord_mod d hd i n).symm.trans hi⟩, fun ⟨r, hr⟩ ↦ ⟨r.1, hr⟩⟩
  have hinj : Function.Injective (fun r : Fin d ↦ infSlice w r.1 n) := by
    intro r₁ r₂ heq
    have h0 := congrArg (·[0]?) heq
    rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem (by simp; omega)] at h0
    simp only [getElem_infSlice, Nat.add_zero, w, minimalPeriodicWord_apply, Option.some.injEq,
      Fin.mk.injEq, Nat.mod_eq_of_lt r₁.2, Nat.mod_eq_of_lt r₂.2] at h0
    exact Fin.ext h0
  rw [hlang, Set.ncard_image_of_injective _ hinj, Set.ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-- `minimalPeriodicWord d hd` is `d`-ary (`p_w(1) = d`). -/
theorem minimalPeriodicWord_isDAry {d : ℕ} (hd : 1 ≤ d) :
    IsDAry d (minimalPeriodicWord d hd) :=
  isDAry_iff.mpr (oneSidedComplexity_minimalPeriodicWord hd le_rfl)

/-- Theorem `th:absolute_minimum` (L1179–1185): for `d ≥ 1`, there exists a `d`-ary infinite word
with `p_w(n) = d` for every `n ≥ 1`. -/
theorem exists_minimal_periodic_word {d : ℕ} (hd : 1 ≤ d) :
    ∃ w : ℕ → Fin d, IsDAry d w ∧ ∀ n ≥ 1, InfiniteWord.oneSidedComplexity w n = d :=
  ⟨minimalPeriodicWord d hd, minimalPeriodicWord_isDAry hd,
    fun _ hn ↦ oneSidedComplexity_minimalPeriodicWord hd hn⟩

end AbsoluteMinimum

/-! ### 2. Minimal Complexity of Non-Eventually-Periodic `d`-ary Words (L1195–1202) -/

section MinimalNonEventuallyPeriodic

/-- Theorem L1195–1202 (lower bound): every non-eventually-periodic `d`-ary word (`d ≥ 2`)
satisfies `p_w(n) ≥ n + d - 1` for every `n ≥ 1`. -/
theorem complexity_ge_add_sub_one_of_not_eventuallyPeriodic {α : Type*} [Finite α] {d : ℕ}
    (hd : 2 ≤ d) {w : ℕ → α} (hw : IsDAry d w)
    (hne : ¬ InfiniteWord.IsEventuallyPeriodicOneSided w) {n : ℕ} (hn : 1 ≤ n) :
    n + d - 1 ≤ InfiniteWord.oneSidedComplexity w n := by
  have hstrict := oneSidedComplexity_strictMono_of_not_eventuallyPeriodic hne
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  suffices h : ∀ k : ℕ, k + d ≤ oneSidedComplexity w (k + 1) by have := h k; omega
  intro m
  induction m with
  | zero => rw [Nat.zero_add]; exact (isDAry_iff.mp hw).ge
  | succ m ih => have := hstrict (show m + 1 < m + 1 + 1 by omega); omega

/-- Prepending `0, 1, ..., d - 3` before a binary word `w₀` shifted into `{d - 2, d - 1} ⊆ Fin d`
(`d ≥ 2`). -/
def prefixThenShiftWord (d : ℕ) (hd : 2 ≤ d) (w₀ : ℕ → Fin 2) (n : ℕ) : Fin d :=
  if h : n < d - 2 then ⟨n, by omega⟩
  else ⟨(d - 2) + (w₀ (n - (d - 2))).1, by have := (w₀ (n - (d - 2))).2; omega⟩

/-- Definitional expansion of `prefixThenShiftWord`. -/
theorem prefixThenShiftWord_def (d : ℕ) (hd : 2 ≤ d) (w₀ : ℕ → Fin 2) :
    prefixThenShiftWord d hd w₀ = fun n ↦
      if h : n < d - 2 then ⟨n, by omega⟩
      else ⟨(d - 2) + (w₀ (n - (d - 2))).1, by have := (w₀ (n - (d - 2))).2; omega⟩ := by rfl

@[simp]
theorem prefixThenShiftWord_apply (d : ℕ) (hd : 2 ≤ d) (w₀ : ℕ → Fin 2) (n : ℕ) :
    prefixThenShiftWord d hd w₀ n =
      if h : n < d - 2 then ⟨n, by omega⟩
      else ⟨(d - 2) + (w₀ (n - (d - 2))).1, by have := (w₀ (n - (d - 2))).2; omega⟩ := by rfl

private def shiftEmbed (d : ℕ) (hd : 2 ≤ d) (a : Fin 2) : Fin d :=
  ⟨(d - 2) + a.1, by have := a.2; omega⟩

private lemma shiftEmbed_injective (d : ℕ) (hd : 2 ≤ d) : Function.Injective (shiftEmbed d hd) :=
  fun _ _ hab ↦ Fin.ext (by simp only [shiftEmbed, Fin.mk.injEq] at hab; omega)

private lemma shiftWord_prefixThenShiftWord (d : ℕ) (hd : 2 ≤ d) (w₀ : ℕ → Fin 2) :
    shiftWord (d - 2) (prefixThenShiftWord d hd w₀) = shiftEmbed d hd ∘ w₀ := funext fun n ↦ by
  simp only [shiftWord_apply, prefixThenShiftWord_apply, Function.comp_apply, shiftEmbed]
  rw [dite_eq_right (show ¬ n + (d - 2) < d - 2 by omega)]
  exact Fin.ext (by dsimp only; rw [Nat.add_sub_cancel])

/-- `prefixThenShiftWord d hd w₀` is not eventually periodic whenever `w₀` is not eventually
periodic. -/
theorem prefixThenShiftWord_not_eventuallyPeriodic {d : ℕ} (hd : 2 ≤ d) {w₀ : ℕ → Fin 2}
    (hw₀ : ¬ InfiniteWord.IsEventuallyPeriodicOneSided w₀) :
    ¬ InfiniteWord.IsEventuallyPeriodicOneSided (prefixThenShiftWord d hd w₀) := by
  rw [← isEventuallyPeriodic_shiftWord_iff (d - 2) _, shiftWord_prefixThenShiftWord]
  rintro ⟨p, hp, N, hN⟩
  exact hw₀ ⟨p, hp, N, fun i hi ↦ shiftEmbed_injective d hd (hN i hi)⟩

private lemma infSlice_prefixThenShiftWord_ge (d : ℕ) (hd : 2 ≤ d) (w₀ : ℕ → Fin 2)
    {i n : ℕ} (hi : d - 2 ≤ i) :
    infSlice (prefixThenShiftWord d hd w₀) i n =
      (infSlice w₀ (i - (d - 2)) n).map (shiftEmbed d hd) := by
  refine List.ext_getElem (by simp) fun t ht _ ↦ ?_
  rw [length_infSlice] at ht
  simp only [getElem_infSlice, List.getElem_map, prefixThenShiftWord_apply, shiftEmbed]
  rw [dite_eq_right (show ¬ i + t < d - 2 by omega)]
  exact Fin.ext (by dsimp only; rw [show i + t - (d - 2) = i - (d - 2) + t by omega])

/-- For any Sturmian `w₀ : ℕ → Fin 2` and `d ≥ 2`, `prefixThenShiftWord d hd w₀` has exact
complexity `n + d - 1` for all `n ≥ 1`. -/
theorem oneSidedComplexity_prefixThenShiftWord {d : ℕ} (hd : 2 ≤ d) {w₀ : ℕ → Fin 2}
    (hw₀ : IsSturmian w₀) {n : ℕ} (hn : 1 ≤ n) :
    InfiniteWord.oneSidedComplexity (prefixThenShiftWord d hd w₀) n = n + d - 1 := by
  let w := prefixThenShiftWord d hd w₀
  let S₁ : Set (List (Fin d)) := (Finset.range (d - 2)).image (fun i ↦ infSlice w i n)
  let S₂ : Set (List (Fin d)) := List.map (shiftEmbed d hd) '' oneSidedLanguageOfLength w₀ n
  have hlang : oneSidedLanguageOfLength w n = S₁ ∪ S₂ := by
    ext u
    simp only [mem_oneSidedLanguageOfLength_iff, Set.mem_union, Finset.mem_coe, Finset.mem_image,
      Finset.mem_range, Set.mem_image, S₁, S₂]
    constructor
    · rintro ⟨i, rfl⟩
      by_cases hi : i < d - 2
      · exact Or.inl ⟨i, hi, rfl⟩
      · exact Or.inr ⟨infSlice w₀ (i - (d - 2)) n, ⟨i - (d - 2), rfl⟩,
          (infSlice_prefixThenShiftWord_ge d hd w₀ (Nat.le_of_not_lt hi)).symm⟩
    · rintro (⟨i, _, rfl⟩ | ⟨v, ⟨j, rfl⟩, rfl⟩)
      · exact ⟨i, rfl⟩
      · exact ⟨j + (d - 2), by
          rw [infSlice_prefixThenShiftWord_ge d hd w₀ (Nat.le_add_left _ _), Nat.add_sub_cancel]⟩
  have hdisj : Disjoint S₁ S₂ := by
    rw [Set.disjoint_left]; rintro u hu₁ hu₂
    simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_range, S₁] at hu₁
    simp only [Set.mem_image, S₂] at hu₂
    obtain ⟨i, hi, rfl⟩ := hu₁; obtain ⟨v, hv, heq⟩ := hu₂
    have h0 := congrArg (·[0]?) heq
    have hvlen := length_eq_of_mem_oneSidedLanguageOfLength hv
    rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem (by simp; omega)] at h0
    simp only [List.getElem_map, getElem_infSlice, Nat.add_zero, w, prefixThenShiftWord_apply,
      shiftEmbed, Option.some.injEq] at h0
    rw [dite_eq_left hi, Fin.mk.injEq] at h0; omega
  have hinj₁ : ∀ i₁ ∈ Finset.range (d - 2), ∀ i₂ ∈ Finset.range (d - 2),
      infSlice w i₁ n = infSlice w i₂ n → i₁ = i₂ := fun i₁ hi₁ i₂ hi₂ heq ↦ by
    rw [Finset.mem_range] at hi₁ hi₂
    have h0 := congrArg (·[0]?) heq
    rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem (by simp; omega)] at h0
    simp only [getElem_infSlice, Nat.add_zero, w, prefixThenShiftWord_apply,
      Option.some.injEq] at h0
    rw [dite_eq_left hi₁, dite_eq_left hi₂, Fin.mk.injEq] at h0; exact h0
  have hcard₁ : S₁.ncard = d - 2 := by
    rw [Set.ncard_coe_finset, Finset.card_image_of_injOn (fun i₁ hi₁ i₂ hi₂ h ↦
      hinj₁ i₁ (by simpa using hi₁) i₂ (by simpa using hi₂) h), Finset.card_range]
  have hcard₂ : S₂.ncard = n + 1 := by
    rw [Set.ncard_image_of_injective _ (List.map_injective_iff.mpr (shiftEmbed_injective d hd)),
      ← oneSidedComplexity_def, isSturmian_iff.mp hw₀ n]
  rw [oneSidedComplexity_def, hlang, Set.ncard_union_eq hdisj (Finset.finite_toSet _)
    ((oneSidedLanguageOfLength_finite w₀ n).image _), hcard₁, hcard₂]
  omega

/-- `prefixThenShiftWord d hd w₀` is `d`-ary for any Sturmian word `w₀` and `d ≥ 2`. -/
theorem prefixThenShiftWord_isDAry {d : ℕ} (hd : 2 ≤ d) {w₀ : ℕ → Fin 2} (hw₀ : IsSturmian w₀) :
    IsDAry d (prefixThenShiftWord d hd w₀) :=
  isDAry_iff.mpr (by simpa using oneSidedComplexity_prefixThenShiftWord hd hw₀ le_rfl)

/-- Theorem L1195–1202 (existence, repaired `n + d - 1`): for every `d ≥ 2`, there exists a
non-eventually-periodic `d`-ary word with exact complexity `p_w(n) = n + d - 1` for all `n ≥ 1`.
-/
theorem exists_non_eventuallyPeriodic_dAry_complexity {d : ℕ} (hd : 2 ≤ d) :
    ∃ w : ℕ → Fin d, IsDAry d w ∧ ¬ InfiniteWord.IsEventuallyPeriodicOneSided w ∧
      ∀ n ≥ 1, InfiniteWord.oneSidedComplexity w n = n + d - 1 :=
  ⟨prefixThenShiftWord d hd fiboWord, prefixThenShiftWord_isDAry hd fiboWord_isSturmian,
    prefixThenShiftWord_not_eventuallyPeriodic hd fiboWord_isSturmian.not_eventuallyPeriodic,
    fun _ hn ↦ oneSidedComplexity_prefixThenShiftWord hd fiboWord_isSturmian hn⟩

end MinimalNonEventuallyPeriodic

/-! ### 3. Disguised Sturmian Words (`exo:disguised_sturmian_word`, L1215–1220) -/

section DisguisedSturmian

/-- Filler block `[2, 3, ..., d - 1]` of length `d - 2` in `Fin d` (`3 ≤ d`). -/
def disguisedFiller (d : ℕ) (hd : 3 ≤ d) : List (Fin d) :=
  List.ofFn fun k : Fin (d - 2) ↦ ⟨k.1 + 2, by omega⟩

/-- Definitional expansion of `disguisedFiller`. -/
theorem disguisedFiller_def (d : ℕ) (hd : 3 ≤ d) :
    disguisedFiller d hd = List.ofFn fun k : Fin (d - 2) ↦ ⟨k.1 + 2, by omega⟩ := by rfl

@[simp]
theorem length_disguisedFiller (d : ℕ) (hd : 3 ≤ d) :
    (disguisedFiller d hd).length = d - 2 := by
  rw [disguisedFiller_def, List.length_ofFn]

/-- General disguised Sturmian substitution (`3 ≤ d`): `0 ↦ [2, ..., d - 1, 0]` and
`1 ↦ [2, ..., d - 1, 1]`. -/
def disguisedSubst (d : ℕ) (hd : 3 ≤ d) (a : Fin 2) : List (Fin d) :=
  disguisedFiller d hd ++ [⟨a.1, by omega⟩]

/-- Definitional expansion of `disguisedSubst`. -/
theorem disguisedSubst_def (d : ℕ) (hd : 3 ≤ d) (a : Fin 2) :
    disguisedSubst d hd a = disguisedFiller d hd ++ [⟨a.1, by omega⟩] := by rfl

/-- The ternary disguised Sturmian substitution `0 ↦ [2, 0]`, `1 ↦ [2, 1]`. -/
def disguisedSubst3 : Fin 2 → List (Fin 3)
  | 0 => [2, 0]
  | 1 => [2, 1]

@[simp] theorem disguisedSubst3_zero : disguisedSubst3 0 = [2, 0] := by rfl
@[simp] theorem disguisedSubst3_one : disguisedSubst3 1 = [2, 1] := by rfl

/-- `disguisedSubst 3` coincides with `disguisedSubst3`. -/
theorem disguisedSubst_three (hd : 3 ≤ 3 := le_rfl) :
    disguisedSubst 3 hd = disguisedSubst3 := by
  funext a
  fin_cases a <;> simp [disguisedSubst_def, disguisedFiller_def]

/-- Every block of `disguisedSubst d hd` has uniform length `d - 1`. -/
@[simp]
theorem length_disguisedSubst (d : ℕ) (hd : 3 ≤ d) (a : Fin 2) :
    (disguisedSubst d hd a).length = d - 1 := by
  rw [disguisedSubst_def, List.length_append, length_disguisedFiller, List.length_singleton]
  omega

/-- Every block of `disguisedSubst d hd` is nonempty. -/
theorem disguisedSubst_ne_nil (d : ℕ) (hd : 3 ≤ d) (a : Fin 2) :
    disguisedSubst d hd a ≠ [] := by
  rw [← List.length_pos_iff, length_disguisedSubst]
  omega

/-- Every block of `disguisedSubst3` is nonempty. -/
theorem disguisedSubst3_ne_nil (a : Fin 2) : disguisedSubst3 a ≠ [] := by
  fin_cases a <;> simp

private lemma substPrefixLen_disguisedSubst (d : ℕ) (hd : 3 ≤ d) (w₀ : ℕ → Fin 2) (m : ℕ) :
    substPrefixLen (disguisedSubst d hd) w₀ m = m * (d - 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [substPrefixLen_succ, ih, length_disguisedSubst, Nat.succ_mul]

private lemma mod_block_add (d m t : ℕ) : (m * (d - 1) + t) % (d - 1) = t % (d - 1) := by
  rw [Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod]

private lemma div_block_add (d : ℕ) (hd : 3 ≤ d) (m t : ℕ) :
    (m * (d - 1) + t) / (d - 1) = m + t / (d - 1) := by
  rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by omega), Nat.add_comm]

private lemma mod_block_last (d : ℕ) (hd : 3 ≤ d) (m : ℕ) :
    (m * (d - 1) + (d - 2)) % (d - 1) = d - 2 := by
  rw [mod_block_add, Nat.mod_eq_of_lt (by omega)]

private lemma div_block_last (d : ℕ) (hd : 3 ≤ d) (m : ℕ) :
    (m * (d - 1) + (d - 2)) / (d - 1) = m := by
  rw [div_block_add d hd, Nat.div_eq_of_lt (by omega), Nat.add_zero]

private lemma getElem_disguisedSubst (d : ℕ) (hd : 3 ≤ d) (a : Fin 2) {r : ℕ}
    (hr : r < (disguisedSubst d hd a).length) :
    (disguisedSubst d hd a)[r] =
      if h : r < d - 2 then ⟨r + 2, by omega⟩ else ⟨a.1, by omega⟩ := by
  rw [length_disguisedSubst] at hr
  simp only [disguisedSubst_def]
  by_cases hlt : r < d - 2
  · rw [dite_eq_left hlt, List.getElem_append_left (by rw [length_disguisedFiller]; exact hlt)]
    simp only [disguisedFiller_def, List.getElem_ofFn]
  · have hreq : r = d - 2 := by omega
    subst hreq
    rw [dite_eq_right (show ¬ d - 2 < d - 2 by omega),
      List.getElem_append_right (by rw [length_disguisedFiller])]
    simp [length_disguisedFiller]

private lemma substInf_disguisedSubst_apply (d : ℕ) (hd : 3 ≤ d) (w₀ : ℕ → Fin 2) (i : ℕ) :
    substInf (disguisedSubst d hd) (disguisedSubst_ne_nil d hd) w₀ i =
      if h : i % (d - 1) < d - 2 then ⟨i % (d - 1) + 2, by omega⟩
      else ⟨(w₀ (i / (d - 1))).1, by have := (w₀ (i / (d - 1))).2; omega⟩ := by
  have hL : 0 < d - 1 := by omega
  have hi_eq : (i / (d - 1)) * (d - 1) + i % (d - 1) = i := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod i (d - 1)
  have hr : i % (d - 1) < d - 1 := Nat.mod_lt i hL
  have hlen : i < (substList (disguisedSubst d hd) (prefixWord w₀ (i / (d - 1) + 1))).length := by
    rw [← substPrefixLen_def, substPrefixLen_disguisedSubst, Nat.succ_mul]; omega
  rw [substInf_eq_getElem _ _ hlen]
  simp only [prefixWord_succ, substList_append, substList_singleton]
  have hpref : (substList (disguisedSubst d hd) (prefixWord w₀ (i / (d - 1)))).length =
      (i / (d - 1)) * (d - 1) := by rw [← substPrefixLen_def, substPrefixLen_disguisedSubst]
  rw [List.getElem_append_right (by rw [hpref]; omega)]
  simp_rw [hpref, show i - (i / (d - 1)) * (d - 1) = i % (d - 1) by omega]
  exact getElem_disguisedSubst d hd (w₀ (i / (d - 1))) (by rw [length_disguisedSubst]; exact hr)

private lemma substInf_disguisedSubst_block (d : ℕ) (hd : 3 ≤ d) (w₀ : ℕ → Fin 2) (q : ℕ) :
    infSlice (substInf (disguisedSubst d hd) (disguisedSubst_ne_nil d hd) w₀) (q * (d - 1))
      (d - 1) = disguisedSubst d hd (w₀ q) := by
  refine List.ext_getElem (by simp) fun r hr _ ↦ ?_
  rw [length_infSlice] at hr
  rw [getElem_infSlice, substInf_disguisedSubst_apply,
    getElem_disguisedSubst d hd (w₀ q) (by simp [hr])]
  have hmod : (q * (d - 1) + r) % (d - 1) = r := by rw [mod_block_add, Nat.mod_eq_of_lt hr]
  have hdiv : (q * (d - 1) + r) / (d - 1) = q := by
    rw [div_block_add d hd, Nat.div_eq_of_lt hr, Nat.add_zero]
  by_cases hlt : r < d - 2
  · rw [dite_eq_left (by rw [hmod]; exact hlt), dite_eq_left hlt]; exact Fin.ext (by simp [hmod])
  · rw [dite_eq_right (by rw [hmod]; exact hlt), dite_eq_right hlt]; exact Fin.ext (by simp [hdiv])

/-- For any Sturmian word `w₀ : ℕ → Fin 2` and `d ≥ 3`, `substInf (disguisedSubst d hd) _ w₀`
is `d`-ary (`p_w(1) = d`). -/
theorem substInf_disguisedSubst_isDAry {d : ℕ} (hd : 3 ≤ d) {w₀ : ℕ → Fin 2}
    (hw₀ : IsSturmian w₀) :
    IsDAry d (substInf (disguisedSubst d hd) (disguisedSubst_ne_nil d hd) w₀) := by
  let w := substInf (disguisedSubst d hd) (disguisedSubst_ne_nil d hd) w₀
  rw [isDAry_iff, ← ncard_usedLetters_eq_complexity_one]
  have huniv : usedLetters w = Set.univ := by
    refine Set.eq_univ_of_forall fun x ↦ ?_
    rw [mem_usedLetters_iff]
    by_cases hx : x.1 < 2
    · have hx_mem : (⟨x.1, hx⟩ : Fin 2) ∈ usedLetters w₀ := by
        by_contra ha
        have hsub : usedLetters w₀ ⊆ ({(⟨x.1, hx⟩ : Fin 2)} : Set (Fin 2))ᶜ :=
          fun y hy hyx ↦ ha (hyx ▸ hy)
        have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
        have hcomp := Set.ncard_add_ncard_compl ({(⟨x.1, hx⟩ : Fin 2)} : Set (Fin 2))
        simp only [Set.ncard_singleton, Nat.card_eq_fintype_card, Fintype.card_fin] at hcomp
        rw [ncard_usedLetters_eq_complexity_one, isDAry_iff.mp hw₀.isDAry_two] at hle; omega
      obtain ⟨q, hq⟩ := mem_usedLetters_iff.mp hx_mem
      refine ⟨q * (d - 1) + (d - 2), Fin.ext ?_⟩
      dsimp only [w]
      rw [substInf_disguisedSubst_apply, dite_eq_right (by rw [mod_block_last d hd]; omega)]
      dsimp only; rw [div_block_last d hd, hq]
    · refine ⟨x.1 - 2, Fin.ext ?_⟩
      have hmod : (x.1 - 2) % (d - 1) = x.1 - 2 := Nat.mod_eq_of_lt (by omega)
      dsimp only [w]
      rw [substInf_disguisedSubst_apply, dite_eq_left (by rw [hmod]; omega)]
      dsimp only; rw [hmod]; omega
  rw [huniv, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma eventuallyPeriodic_add_mul_left {α : Type*} {w : ℕ → α} {N p : ℕ}
    (hper : ∀ i ≥ N, w (i + p) = w i) : ∀ k i : ℕ, N ≤ i → w (i + k * p) = w i
  | 0, _, _ => by simp
  | k + 1, i, hi => by
    rw [Nat.add_mul, one_mul, ← Nat.add_assoc, hper (i + k * p) (by omega),
      eventuallyPeriodic_add_mul_left hper k i hi]

/-- For any Sturmian word `w₀ : ℕ → Fin 2` and `d ≥ 3`, `substInf (disguisedSubst d hd) _ w₀`
is not eventually periodic. -/
theorem substInf_disguisedSubst_not_eventuallyPeriodic {d : ℕ} (hd : 3 ≤ d) {w₀ : ℕ → Fin 2}
    (hw₀ : IsSturmian w₀) :
    ¬ InfiniteWord.IsEventuallyPeriodicOneSided
      (substInf (disguisedSubst d hd) (disguisedSubst_ne_nil d hd) w₀) := by
  rintro ⟨p, hp, N, hN⟩
  refine hw₀.not_eventuallyPeriodic ⟨p, hp, N, fun q hq ↦ ?_⟩
  have hi : N ≤ q * (d - 1) + (d - 2) := by
    have : q ≤ q * (d - 1) := Nat.le_mul_of_pos_right q (by omega); omega
  have heq := eventuallyPeriodic_add_mul_left hN (d - 1) (q * (d - 1) + (d - 2)) hi
  have hlhs : q * (d - 1) + (d - 2) + (d - 1) * p = (q + p) * (d - 1) + (d - 2) := by
    rw [Nat.add_mul, Nat.mul_comm (d - 1) p]; omega
  rw [hlhs, substInf_disguisedSubst_apply, substInf_disguisedSubst_apply,
    dite_eq_right (by rw [mod_block_last d hd]; omega),
    dite_eq_right (by rw [mod_block_last d hd]; omega), Fin.mk.injEq,
    div_block_last d hd, div_block_last d hd] at heq
  exact Fin.ext heq

/-- For any Sturmian word `w₀ : ℕ → Fin 2` and `d ≥ 3`, `substInf (disguisedSubst d hd) _ w₀`
is uniformly recurrent. -/
theorem substInf_disguisedSubst_isUniformlyRecurrent {d : ℕ} (hd : 3 ≤ d) {w₀ : ℕ → Fin 2}
    (hw₀ : IsSturmian w₀) :
    InfiniteWord.IsUniformlyRecurrentOneSided
      (substInf (disguisedSubst d hd) (disguisedSubst_ne_nil d hd) w₀) := by
  let σ := disguisedSubst d hd
  let w := substInf σ (disguisedSubst_ne_nil d hd) w₀
  let L := d - 1
  have hL : 0 < L := by omega
  have hmul : ∀ m K, infSlice w (m * L) (K * L) = substList σ (infSlice w₀ m K) := fun m K ↦ by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Nat.succ_mul, infSlice_add, ih, show m * L + K * L = (m + K) * L by rw [Nat.add_mul],
        substInf_disguisedSubst_block d hd w₀ (m + K), infSlice_add, infSlice_one,
        substList_append, substList_singleton]
  intro u ⟨pos, hpos⟩
  let m₀ := pos / L
  let off := pos % L
  have hoff_lt : off < L := Nat.mod_lt pos hL
  have hpos_eq : pos = m₀ * L + off := by
    have := Nat.div_add_mod pos L; dsimp only [m₀, off]; rw [Nat.mul_comm] at this; exact this.symm
  let K := u.length + 1
  have hbound : off + u.length ≤ K * L := by
    have : u.length ≤ u.length * L := Nat.le_mul_of_pos_right u.length hL
    rw [Nat.succ_mul]; omega
  have hu_block : ((substList σ (infSlice w₀ m₀ K)).drop off).take u.length = u := by
    rw [← hmul m₀ K, infSlice_drop, infSlice_take, Nat.min_eq_left (by omega), ← hpos_eq, hpos]
  obtain ⟨R₀, hR₀⟩ := hw₀.isUniformlyRecurrent (infSlice w₀ m₀ K) ⟨m₀, by rw [length_infSlice]⟩
  rw [length_infSlice] at hR₀
  refine ⟨(R₀ + 1) * L, fun j ↦ ?_⟩
  let j₀ := (j + L - 1) / L
  have hj0 : j₀ * L + (j + L - 1) % L = j + L - 1 := by
    dsimp only [j₀]; rw [Nat.mul_comm]; exact Nat.div_add_mod (j + L - 1) L
  have hj0_mod := Nat.mod_lt (j + L - 1) hL
  obtain ⟨i₀, hi₀1, hi₀2, hi₀3⟩ := hR₀ j₀
  refine ⟨i₀ * L + off, by
    have : j ≤ j₀ * L := by omega
    have := Nat.mul_le_mul_right L hi₀1; omega, ?_, ?_⟩
  · have hle1 : i₀ * L + off + u.length ≤ (i₀ + K) * L := by rw [Nat.add_mul]; omega
    have hle2 : (i₀ + K) * L ≤ (j₀ + R₀) * L := Nat.mul_le_mul_right L hi₀2
    simp only [Nat.add_mul, one_mul] at hle1 hle2 ⊢; omega
  · have hblk := hmul i₀ K
    rw [hi₀3] at hblk
    have hdrop := congrArg (fun l ↦ (l.drop off).take u.length) hblk
    rw [infSlice_drop, infSlice_take, Nat.min_eq_left (by omega)] at hdrop
    exact hdrop.trans hu_block

private lemma disguisedWord_mod_of_eq {d : ℕ} (hd : 3 ≤ d) {w₀ : ℕ → Fin 2} {n : ℕ} (hn : 1 ≤ n)
    {i₁ i₂ : ℕ} (heq : infSlice (substInf (disguisedSubst d hd) (disguisedSubst_ne_nil d hd) w₀)
      i₁ n = infSlice (substInf (disguisedSubst d hd) (disguisedSubst_ne_nil d hd) w₀) i₂ n) :
    i₁ % (d - 1) = i₂ % (d - 1) := by
  have h0 := congrArg (·[0]?) heq
  rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem (by simp; omega)] at h0
  simp only [getElem_infSlice, Nat.add_zero, Option.some.injEq] at h0
  rw [substInf_disguisedSubst_apply, substInf_disguisedSubst_apply] at h0
  have hm₁ := Nat.mod_lt i₁ (show 0 < d - 1 by omega)
  have hm₂ := Nat.mod_lt i₂ (show 0 < d - 1 by omega)
  split_ifs at h0 with h₁ h₂
  · rw [Fin.mk.injEq] at h0; omega
  · rw [Fin.mk.injEq] at h0; have := (w₀ (i₂ / (d - 1))).2; omega
  · rw [Fin.mk.injEq] at h0; have := (w₀ (i₁ / (d - 1))).2; omega
  · omega

private lemma disguisedWord_slice_eq_iff {d : ℕ} (hd : 3 ≤ d) {w₀ : ℕ → Fin 2}
    {r n k q₁ q₂ : ℕ} (hr : r < d - 1) (hsum : r + n = k * (d - 1) + (d - 2)) :
    infSlice (substInf (disguisedSubst d hd) (disguisedSubst_ne_nil d hd) w₀)
        (q₁ * (d - 1) + r) n =
      infSlice (substInf (disguisedSubst d hd) (disguisedSubst_ne_nil d hd) w₀)
        (q₂ * (d - 1) + r) n ↔
      infSlice w₀ q₁ k = infSlice w₀ q₂ k := by
  have hL : 0 < d - 1 := by omega
  constructor
  · intro heq
    refine List.ext_getElem (by simp) fun s hs _ ↦ ?_
    rw [length_infSlice] at hs; rw [getElem_infSlice, getElem_infSlice]
    let t := s * (d - 1) + (d - 2) - r
    have ht_lt : t < n := by
      have hmul : (s + 1) * (d - 1) ≤ k * (d - 1) := Nat.mul_le_mul_right (d - 1) hs
      rw [Nat.succ_mul] at hmul; dsimp only [t]; omega
    have hgt := congrArg (·[t]?) heq
    rw [List.getElem?_eq_getElem (by simp; omega),
      List.getElem?_eq_getElem (by simp; omega)] at hgt
    simp only [getElem_infSlice, Option.some.injEq] at hgt
    have ht_eq : ∀ q, q * (d - 1) + r + t = (q + s) * (d - 1) + (d - 2) := fun q ↦ by
      dsimp only [t]; rw [Nat.add_mul]; omega
    have hn₁ : ¬ ((q₁ + s) * (d - 1) + (d - 2)) % (d - 1) < d - 2 := by
      rw [mod_block_last d hd]; omega
    have hn₂ : ¬ ((q₂ + s) * (d - 1) + (d - 2)) % (d - 1) < d - 2 := by
      rw [mod_block_last d hd]; omega
    rw [ht_eq q₁, ht_eq q₂, substInf_disguisedSubst_apply, substInf_disguisedSubst_apply,
      dite_eq_right hn₁, dite_eq_right hn₂] at hgt
    have hval := congrArg Fin.val hgt; dsimp only at hval
    rw [div_block_last d hd (q₁ + s), div_block_last d hd (q₂ + s)] at hval
    exact Fin.ext hval
  · intro heq
    refine List.ext_getElem (by simp) fun t ht _ ↦ ?_
    rw [length_infSlice] at ht
    rw [getElem_infSlice, getElem_infSlice, substInf_disguisedSubst_apply,
      substInf_disguisedSubst_apply]
    have hmod : ∀ q, (q * (d - 1) + r + t) % (d - 1) = (r + t) % (d - 1) := fun q ↦ by
      rw [Nat.add_assoc, mod_block_add]
    have hdiv : ∀ q, (q * (d - 1) + r + t) / (d - 1) = q + (r + t) / (d - 1) := fun q ↦ by
      rw [Nat.add_assoc, div_block_add d hd]
    by_cases hlt : (r + t) % (d - 1) < d - 2
    · have hlt₁ : (q₁ * (d - 1) + r + t) % (d - 1) < d - 2 := by rw [hmod]; exact hlt
      have hlt₂ : (q₂ * (d - 1) + r + t) % (d - 1) < d - 2 := by rw [hmod]; exact hlt
      rw [dite_eq_left hlt₁, dite_eq_left hlt₂]
      exact Fin.ext (by dsimp only; rw [hmod q₁, hmod q₂])
    · have hn₁ : ¬ (q₁ * (d - 1) + r + t) % (d - 1) < d - 2 := by rw [hmod]; exact hlt
      have hn₂ : ¬ (q₂ * (d - 1) + r + t) % (d - 1) < d - 2 := by rw [hmod]; exact hlt
      rw [dite_eq_right hn₁, dite_eq_right hn₂]
      have hrem : (r + t) % (d - 1) = d - 2 := by have := Nat.mod_lt (r + t) hL; omega
      have hs : (r + t) / (d - 1) < k := by
        have hdm := Nat.div_add_mod (r + t) (d - 1); rw [Nat.mul_comm, hrem] at hdm
        by_contra hge
        have hle := Nat.mul_le_mul_right (d - 1) (Nat.not_lt.mp hge); omega
      have hgt := congrArg (·[(r + t) / (d - 1)]?) heq
      rw [List.getElem?_eq_getElem (by simp [hs]),
        List.getElem?_eq_getElem (by simp [hs])] at hgt
      simp only [getElem_infSlice, Option.some.injEq] at hgt
      exact Fin.ext (by dsimp only; rw [hdiv q₁, hdiv q₂, hgt])

private lemma infSlice_append_singleton_elim {α : Type*} {w : ℕ → α} {j : ℕ} {u : List α}
    {b : α} (h : infSlice w j (u ++ [b]).length = u ++ [b]) :
    infSlice w j u.length = u ∧ w (j + u.length) = b := by
  have htake := congrArg (List.take u.length) h
  rw [List.length_append, List.length_singleton, infSlice_take,
    Nat.min_eq_left (Nat.le_succ u.length), List.take_left] at htake
  have hlast := congrArg (·[u.length]?) h
  rw [List.getElem?_eq_getElem (by simp), List.getElem?_eq_getElem (by simp)] at hlast
  simp only [getElem_infSlice, List.getElem_append_right le_rfl, Nat.sub_self,
    List.getElem_cons_zero, Option.some.injEq] at hlast
  exact ⟨htake, hlast⟩

private lemma mod_eq_of_add_mod_eq {a b c L : ℕ} (ha : a < L) (hb : b < L) (hc : c < L)
    (h : (a + c) % L = (b + c) % L) : a = b := by
  by_cases hac : a + c < L <;> by_cases hbc : b + c < L
  · rw [Nat.mod_eq_of_lt hac, Nat.mod_eq_of_lt hbc] at h; omega
  · rw [Nat.mod_eq_of_lt hac, Nat.mod_eq_sub_mod (Nat.not_lt.mp hbc),
      Nat.mod_eq_of_lt (by omega)] at h; omega
  · rw [Nat.mod_eq_sub_mod (Nat.not_lt.mp hac), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt hbc] at h; omega
  · rw [Nat.mod_eq_sub_mod (Nat.not_lt.mp hac), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_sub_mod (Nat.not_lt.mp hbc), Nat.mod_eq_of_lt (by omega)] at h; omega

private lemma rightExtensions_disguisedWord_eq_image {d : ℕ} (hd : 3 ≤ d) {w₀ : ℕ → Fin 2}
    {r n k q : ℕ} (hr : r < d - 1) (hn : 1 ≤ n) (hsum : r + n = k * (d - 1) + (d - 2)) :
    rightExtensions (substInf (disguisedSubst d hd) (disguisedSubst_ne_nil d hd) w₀)
        (infSlice (substInf (disguisedSubst d hd) (disguisedSubst_ne_nil d hd) w₀)
          (q * (d - 1) + r) n) =
      (fun a : Fin 2 ↦ (⟨a.1, Nat.lt_of_lt_of_le a.2 (by omega)⟩ : Fin d)) ''
        rightExtensions w₀ (infSlice w₀ q k) := by
  let w := substInf (disguisedSubst d hd) (disguisedSubst_ne_nil d hd) w₀
  ext b
  simp only [mem_rightExtensions_iff, mem_oneSidedWordFactors_iff, Set.mem_image]
  constructor
  · rintro ⟨j, hj⟩
    obtain ⟨hju, hlast⟩ := infSlice_append_singleton_elim hj
    rw [length_infSlice] at hju hlast
    have hjmod : j % (d - 1) = r := by
      have := disguisedWord_mod_of_eq hd hn hju; rwa [mod_block_add, Nat.mod_eq_of_lt hr] at this
    have hj_eq : j = (j / (d - 1)) * (d - 1) + r := by
      have := Nat.div_add_mod j (d - 1); rw [Nat.mul_comm] at this; omega
    rw [hj_eq] at hju hlast
    have hv := (disguisedWord_slice_eq_iff hd hr hsum).mp hju
    have hadd : (j / (d - 1)) * (d - 1) + r + n = (j / (d - 1) + k) * (d - 1) + (d - 2) := by
      rw [Nat.add_mul]; omega
    have hn' : ¬ ((j / (d - 1) + k) * (d - 1) + (d - 2)) % (d - 1) < d - 2 := by
      rw [mod_block_last d hd]; omega
    rw [hadd, substInf_disguisedSubst_apply, dite_eq_right hn'] at hlast
    have hval := congrArg Fin.val hlast; dsimp only at hval; rw [div_block_last d hd] at hval
    have hb_lt : b.1 < 2 := by rw [← hval]; exact (w₀ (j / (d - 1) + k)).2
    have hw0 : w₀ (j / (d - 1) + k) = ⟨b.1, hb_lt⟩ := Fin.ext hval
    refine ⟨⟨b.1, hb_lt⟩, ⟨j / (d - 1), ?_⟩, Fin.ext rfl⟩
    rw [List.length_append, List.length_singleton, length_infSlice, infSlice_add, infSlice_one,
      hv, hw0]
  · rintro ⟨a, ⟨q', hq'⟩, rfl⟩
    obtain ⟨hq'v, hq'a⟩ := infSlice_append_singleton_elim hq'
    rw [length_infSlice] at hq'v hq'a
    refine ⟨q' * (d - 1) + r, ?_⟩
    have hadd : q' * (d - 1) + r + n = (q' + k) * (d - 1) + (d - 2) := by rw [Nat.add_mul]; omega
    have hn' : ¬ ((q' + k) * (d - 1) + (d - 2)) % (d - 1) < d - 2 := by
      rw [mod_block_last d hd]; omega
    have hlast : w (q' * (d - 1) + r + n) = ⟨a.1, Nat.lt_of_lt_of_le a.2 (by omega)⟩ :=
      Fin.ext (by
        dsimp only [w]; rw [hadd, substInf_disguisedSubst_apply, dite_eq_right hn']
        dsimp only; rw [div_block_last d hd, hq'a])
    rw [List.length_append, List.length_singleton, length_infSlice, infSlice_add, infSlice_one]
    exact congrArg₂ (· ++ [·]) ((disguisedWord_slice_eq_iff hd hr hsum).mpr hq'v) hlast

private lemma rightExtensions_disguisedWord_singleton {d : ℕ} (hd : 3 ≤ d) {w₀ : ℕ → Fin 2}
    {r n q : ℕ} (hn : 1 ≤ n) (hneq : (r + n) % (d - 1) ≠ d - 2) :
    (rightExtensions (substInf (disguisedSubst d hd) (disguisedSubst_ne_nil d hd) w₀)
      (infSlice (substInf (disguisedSubst d hd) (disguisedSubst_ne_nil d hd) w₀)
        (q * (d - 1) + r) n)).ncard = 1 := by
  let w := substInf (disguisedSubst d hd) (disguisedSubst_ne_nil d hd) w₀
  let u := infSlice w (q * (d - 1) + r) n
  have hmod_lt : (r + n) % (d - 1) < d - 1 := Nat.mod_lt (r + n) (show 0 < d - 1 by omega)
  let c : Fin d := ⟨(r + n) % (d - 1) + 2, by omega⟩
  have hsub : rightExtensions w u ⊆ {c} := by
    intro b hb
    rw [mem_rightExtensions_iff, mem_oneSidedWordFactors_iff] at hb
    obtain ⟨j, hj⟩ := hb
    obtain ⟨hju, hlast⟩ := infSlice_append_singleton_elim hj
    rw [length_infSlice] at hju hlast
    have hjmod : j % (d - 1) = (q * (d - 1) + r) % (d - 1) := disguisedWord_mod_of_eq hd hn hju
    have hjn : (j + n) % (d - 1) = (r + n) % (d - 1) := by
      rw [Nat.add_mod, hjmod, mod_block_add, ← Nat.add_mod]
    have hlt : (j + n) % (d - 1) < d - 2 := by omega
    dsimp only [w] at hlast
    rw [substInf_disguisedSubst_apply, dite_eq_left hlt] at hlast
    have hval := congrArg Fin.val hlast; dsimp only at hval
    exact Set.mem_singleton_iff.mpr (Fin.ext (by dsimp only [c]; omega))
  have hpos : 1 ≤ (rightExtensions w u).ncard :=
    Nat.succ_le_of_lt ((Set.ncard_pos (Set.toFinite _)).mpr
      (rightExtensions_nonempty w ⟨q * (d - 1) + r, by rw [length_infSlice]⟩))
  have hle : (rightExtensions w u).ncard ≤ 1 :=
    (Set.ncard_le_ncard hsub (Set.finite_singleton c)).trans (by rw [Set.ncard_singleton])
  exact Nat.le_antisymm hle hpos

/-- Exercise `exo:disguised_sturmian_word` (L1215–1219): for any Sturmian word
`w₀ : ℕ → Fin 2` and `d ≥ 3`, `substInf (disguisedSubst d hd) _ w₀` has factor complexity
`p_w(n) = n + d - 1` for all `n ≥ 1`. -/
theorem oneSidedComplexity_substInf_disguisedSubst {d : ℕ} (hd : 3 ≤ d) {w₀ : ℕ → Fin 2}
    (hw₀ : IsSturmian w₀) {n : ℕ} (hn : 1 ≤ n) :
    InfiniteWord.oneSidedComplexity
        (substInf (disguisedSubst d hd) (disguisedSubst_ne_nil d hd) w₀) n =
      n + d - 1 := by
  let w := substInf (disguisedSubst d hd) (disguisedSubst_ne_nil d hd) w₀
  have hL : 0 < d - 1 := by omega
  have h1 : oneSidedComplexity w 1 = d := isDAry_iff.mp (substInf_disguisedSubst_isDAry hd hw₀)
  have hstep : ∀ m ≥ 1, oneSidedComplexity w (m + 1) - oneSidedComplexity w m = 1 := by
    intro m hm
    let r₀ := (d - 2 + ((d - 1) - m % (d - 1))) % (d - 1)
    have hr₀ : r₀ < d - 1 := Nat.mod_lt _ hL
    have hr₀_add : (r₀ + m) % (d - 1) = d - 2 := by
      have hm_lt := Nat.mod_lt m hL
      have hdm : m = (m / (d - 1)) * (d - 1) + m % (d - 1) := by
        have := Nat.div_add_mod m (d - 1); rw [Nat.mul_comm] at this; exact this.symm
      rw [Nat.add_mod, show r₀ % (d - 1) = (d - 2 + ((d - 1) - m % (d - 1))) % (d - 1) by
        exact Nat.mod_mod _ _, ← Nat.add_mod]
      have hrew : d - 2 + ((d - 1) - m % (d - 1)) + m = (m / (d - 1) + 1) * (d - 1) + (d - 2) := by
        rw [Nat.add_mul, one_mul]; omega
      rw [hrew, mod_block_last d hd]
    let k₀ := (r₀ + m) / (d - 1)
    have hsum : r₀ + m = k₀ * (d - 1) + (d - 2) := by
      have := Nat.div_add_mod (r₀ + m) (d - 1); rw [hr₀_add, Nat.mul_comm] at this; exact this.symm
    obtain ⟨v₀, ⟨⟨q₀, hq₀⟩, hv₀_rs⟩, hv₀_uniq⟩ := hw₀.existsUnique_rightSpecial k₀
    let u₀ := infSlice w (q₀ * (d - 1) + r₀) m
    have hinj : Function.Injective (fun a : Fin 2 ↦
        (⟨a.1, Nat.lt_of_lt_of_le a.2 (by omega)⟩ : Fin d)) :=
      fun _ _ h ↦ Fin.ext (congrArg (Fin.val (n := d)) h)
    rw [oneSidedComplexity_sub_eq_sum_rightExtensions_sub_one w m]
    refine (Finset.sum_eq_single u₀ (fun u hu hne ↦ ?_) (fun hnmem ↦ ?_)).trans ?_
    · rw [Set.Finite.mem_toFinset, mem_oneSidedLanguageOfLength_iff] at hu
      obtain ⟨i, rfl⟩ := hu
      have hi_eq : i = (i / (d - 1)) * (d - 1) + i % (d - 1) := by
        have := Nat.div_add_mod i (d - 1); rw [Nat.mul_comm] at this; exact this.symm
      rw [hi_eq] at hne ⊢
      have hr := Nat.mod_lt i hL
      by_cases heqm : (i % (d - 1) + m) % (d - 1) = d - 2
      · have hr_eq : i % (d - 1) = r₀ := by
          have hm_mod : ∀ x, (x + m % (d - 1)) % (d - 1) = (x + m) % (d - 1) := fun x ↦ by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          exact mod_eq_of_add_mod_eq hr hr₀ (Nat.mod_lt m hL)
            (by rw [hm_mod, hm_mod, heqm, hr₀_add])
        have hv_ne : infSlice w₀ (i / (d - 1)) k₀ ≠ v₀ := fun hveq ↦ hne (by
          rw [hr_eq]; exact (disguisedWord_slice_eq_iff hd hr₀ hsum).mpr (hveq.trans hq₀.symm))
        have hnrs : ¬ IsRightSpecial w₀ (infSlice w₀ (i / (d - 1)) k₀) :=
          fun hrs ↦ hv_ne (hv₀_uniq _ ⟨⟨i / (d - 1), rfl⟩, hrs⟩)
        have hlo : 1 ≤ (rightExtensions w₀ (infSlice w₀ (i / (d - 1)) k₀)).ncard :=
          Nat.succ_le_of_lt ((Set.ncard_pos (Set.toFinite _)).mpr
            (rightExtensions_nonempty w₀ ⟨i / (d - 1), by rw [length_infSlice]⟩))
        have hhi : ¬ 2 ≤ (rightExtensions w₀ (infSlice w₀ (i / (d - 1)) k₀)).ncard := fun h2 ↦
          hnrs (isRightSpecial_iff_two_le_ncard.mpr ⟨⟨i / (d - 1), by rw [length_infSlice]⟩, h2⟩)
        rw [hr_eq, rightExtensions_disguisedWord_eq_image hd hr₀ hm hsum,
          Set.ncard_image_of_injective _ hinj]
        omega
      · rw [rightExtensions_disguisedWord_singleton hd hm heqm]; rfl
    · exact absurd (by
        rw [Set.Finite.mem_toFinset, mem_oneSidedLanguageOfLength_iff]; exact ⟨_, rfl⟩) hnmem
    · have h2lo : 2 ≤ (rightExtensions w₀ v₀).ncard := (isRightSpecial_iff_two_le_ncard.mp hv₀_rs).2
      have h2hi : (rightExtensions w₀ v₀).ncard ≤ 2 :=
        (Set.ncard_le_ncard (Set.subset_univ _)).trans (by simp)
      dsimp only [u₀]
      rw [rightExtensions_disguisedWord_eq_image hd hr₀ hm hsum,
        Set.ncard_image_of_injective _ hinj, hq₀]
      omega
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction t with
  | zero => simpa using h1
  | succ t ih =>
    have hle := oneSidedComplexity_mono w (show t + 1 ≤ t + 1 + 1 by omega)
    have hs := hstep (t + 1) (by omega)
    dsimp only [w] at hle hs; omega

/-- Explicit `d = 3` corollary of `exo:disguised_sturmian_word` (L1215–1219): for any Sturmian
word `w₀ : ℕ → Fin 2`, `substInf disguisedSubst3 _ w₀` is `3`-ary, non-eventually-periodic,
uniformly recurrent, and satisfies `p_w(n) = n + 2` for all `n ≥ 1`. -/
theorem oneSidedComplexity_substInf_disguisedSubst3 {w₀ : ℕ → Fin 2} (hw₀ : IsSturmian w₀) :
    let w := substInf disguisedSubst3 disguisedSubst3_ne_nil w₀
    IsDAry 3 w ∧ ¬ InfiniteWord.IsEventuallyPeriodicOneSided w ∧
      InfiniteWord.IsUniformlyRecurrentOneSided w ∧
      ∀ n ≥ 1, InfiniteWord.oneSidedComplexity w n = n + 2 := by
  have hcongr : substInf disguisedSubst3 disguisedSubst3_ne_nil w₀ =
      substInf (disguisedSubst 3 le_rfl) (disguisedSubst_ne_nil 3 le_rfl) w₀ :=
    substInf_congr disguisedSubst3_ne_nil (disguisedSubst_ne_nil 3 le_rfl)
      (disguisedSubst_three le_rfl).symm w₀
  dsimp only; rw [hcongr]
  refine ⟨substInf_disguisedSubst_isDAry le_rfl hw₀,
    substInf_disguisedSubst_not_eventuallyPeriodic le_rfl hw₀,
    substInf_disguisedSubst_isUniformlyRecurrent le_rfl hw₀, fun n hn ↦ ?_⟩
  simpa using oneSidedComplexity_substInf_disguisedSubst le_rfl hw₀ hn

end DisguisedSturmian

/-! ### 4. Low Complexity Implies Rational Dependence (`prop:MH_equiv_RI`, L1270–1274) -/

section MorseHedlundRationalDependence

private lemma periodic_add_mul {α : Type*} {v : ℕ → α} {p : ℕ}
    (hv : ∀ i, v (i + p) = v i) : ∀ q j : ℕ, v (q * p + j) = v j
  | 0, j => by simp
  | q + 1, j => by
    rw [Nat.succ_mul, Nat.add_assoc, Nat.add_comm p j, ← Nat.add_assoc, hv, periodic_add_mul hv q j]

private lemma letterCountInPrefix_periodic_add {α : Type*} (v : ℕ → α) {p : ℕ}
    (hv : ∀ i, v (i + p) = v i) (a : α) (q r : ℕ) :
    letterCountInPrefix v a (q * p + r) =
      q * letterCountInPrefix v a p + letterCountInPrefix v a r := by
  classical
  have hblk : ∀ m : ℕ, letterCountInPrefix v a ((m + 1) * p) =
      letterCountInPrefix v a (m * p) + letterCountInPrefix v a p := fun m ↦ by
    rw [Nat.succ_mul, letterCountInPrefix_def, letterCountInPrefix_def, letterCountInPrefix_def,
      prefixWord_def, prefixWord_def, prefixWord_def, infSlice_add, Nat.zero_add, List.count_append]
    congr 2
    refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
    rw [length_infSlice] at hj; simp only [getElem_infSlice, Nat.zero_add]
    exact periodic_add_mul hv m j
  have hmul : ∀ m : ℕ, letterCountInPrefix v a (m * p) = m * letterCountInPrefix v a p := fun m ↦ by
    induction m with | zero => simp | succ m ih => rw [hblk, ih, Nat.succ_mul]
  rw [letterCountInPrefix_add_eq_add_shiftWord (q * p) v a r, hmul]
  congr 1
  rw [show shiftWord (q * p) v = v from funext fun j ↦ by
    rw [shiftWord_apply, Nat.add_comm]; exact periodic_add_mul hv q j]

private lemma hasLetterFreq_of_periodic {α : Type*} {v : ℕ → α} {p : ℕ} (hp : 0 < p)
    (hv : ∀ i, v (i + p) = v i) (a : α) :
    HasLetterFreq v a ((letterCountInPrefix v a p : ℝ) / (p : ℝ)) := by
  rw [hasLetterFreq_iff]
  set c : ℕ := letterCountInPrefix v a p
  have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hdiv_lim : Tendsto (fun n : ℕ ↦ ((n % p : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) (Eventually.of_forall fun n ↦
      div_le_div_of_nonneg_right (by exact_mod_cast (Nat.mod_lt n hp).le) (Nat.cast_nonneg n))
      (tendsto_const_div_atTop_nhds_zero_nat (p : ℝ))
  have hrem_lim : Tendsto (fun n : ℕ ↦ (letterCountInPrefix v a (n % p) : ℝ) / (n : ℝ))
      atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) (Eventually.of_forall fun n ↦
      div_le_div_of_nonneg_right (by
        exact_mod_cast (letterCountInPrefix_le v a (n % p)).trans (Nat.mod_lt n hp).le)
        (Nat.cast_nonneg n))
      (tendsto_const_div_atTop_nhds_zero_nat (p : ℝ))
  have hlim : Tendsto (fun n : ℕ ↦ (1 - ((n % p : ℕ) : ℝ) / (n : ℝ)) * ((c : ℝ) / (p : ℝ)) +
      (letterCountInPrefix v a (n % p) : ℝ) / (n : ℝ)) atTop (𝓝 ((c : ℝ) / (p : ℝ))) := by
    simpa only [sub_zero, one_mul, add_zero] using
      (((tendsto_const_nhds (x := (1 : ℝ))).sub hdiv_lim).mul_const ((c : ℝ) / (p : ℝ))).add
        hrem_lim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdm : (n / p) * p + n % p = n := by rw [Nat.mul_comm]; exact Nat.div_add_mod n p
  have hcnt : letterCountInPrefix v a n = (n / p) * c + letterCountInPrefix v a (n % p) := by
    conv_lhs => rw [← hdm]
    exact letterCountInPrefix_periodic_add v hv a (n / p) (n % p)
  have hdmR : ((n / p : ℕ) : ℝ) * (p : ℝ) = (n : ℝ) - ((n % p : ℕ) : ℝ) := by
    have h : ((n / p : ℕ) : ℝ) * (p : ℝ) + ((n % p : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hdm
    linarith
  rw [hcnt, Nat.cast_add, Nat.cast_mul, add_div]
  congr 1
  calc (1 - ((n % p : ℕ) : ℝ) / (n : ℝ)) * ((c : ℝ) / (p : ℝ))
      = (((n : ℝ) - ((n % p : ℕ) : ℝ)) * (c : ℝ)) / ((n : ℝ) * (p : ℝ)) := by
          field_simp [hn0, hpR.ne']
    _ = (((n / p : ℕ) : ℝ) * (p : ℝ) * (c : ℝ)) / ((n : ℝ) * (p : ℝ)) := by rw [← hdmR]
    _ = (((n / p : ℕ) : ℝ) * (c : ℝ)) / (n : ℝ) := by field_simp [hn0, hpR.ne']

/-- Any eventually periodic binary word admits rational letter frequencies, which are therefore
not rationally independent. -/
theorem hasLetterFreqs_and_not_rationallyIndependent_of_eventuallyPeriodic {w : ℕ → Fin 2}
    (hev : InfiniteWord.IsEventuallyPeriodicOneSided w) :
    HasLetterFreqs w ∧ ¬ AreRationallyIndependent (letterFreq w) := by
  obtain ⟨p, hp, N, hN⟩ := hev
  let v := shiftWord N w
  have hv : ∀ i, v (i + p) = v i := fun i ↦ by
    simp only [v, shiftWord_apply, show i + p + N = (i + N) + p by omega]
    exact hN (i + N) (by omega)
  have hfreq_v : ∀ a : Fin 2, HasLetterFreq v a ((letterCountInPrefix v a p : ℝ) / (p : ℝ)) :=
    fun a ↦ hasLetterFreq_of_periodic hp hv a
  have hfreq_w : HasLetterFreqs w := by
    rw [hasLetterFreqs_iff]; exact fun a ↦ ⟨_, (hasLetterFreq_shiftWord_iff N w a _).mp (hfreq_v a)⟩
  have hval : ∀ a : Fin 2, letterFreq w a = ((letterCountInPrefix v a p : ℝ) / (p : ℝ)) :=
    fun a ↦ ((hasLetterFreq_shiftWord_iff N w a _).mp (hfreq_v a)).letterFreq_eq
  refine ⟨hfreq_w, fun hind ↦ ?_⟩
  rw [areRationallyIndependent_iff, Fintype.linearIndependent_iff] at hind
  let c₀ : ℕ := letterCountInPrefix v 0 p
  let c₁ : ℕ := letterCountInPrefix v 1 p
  let coeff : Fin 2 → ℚ := fun a ↦ if a = 0 then (c₁ : ℚ) else -(c₀ : ℚ)
  have hsum_rat : ∑ a : Fin 2, coeff a • letterFreq w a = 0 := by
    rw [Fin.sum_univ_two]
    simp only [coeff, ↓reduceIte, one_ne_zero, Rat.smul_def, Rat.cast_natCast, Rat.cast_neg,
      hval 0, hval 1]
    ring
  have hzero := hind coeff hsum_rat
  have hc0 : c₀ = 0 := by simpa [coeff] using hzero 1
  have hc1 : c₁ = 0 := by simpa [coeff] using hzero 0
  have htot := sum_letterCountInPrefix v p
  rw [Fin.sum_univ_two] at htot
  change c₀ + c₁ = p at htot
  omega

/-- Proposition `prop:MH_equiv_RI` (L1270–1274): if `w : ℕ → Fin 2` satisfies `p_w(n) ≤ n` for
some `n ≥ 1`, then `w` admits asymptotic letter frequencies and they are not rationally
independent. -/
theorem hasLetterFreqs_and_not_rationallyIndependent_of_complexity_le {w : ℕ → Fin 2}
    (h : ∃ n ≥ 1, InfiniteWord.oneSidedComplexity w n ≤ n) :
    HasLetterFreqs w ∧ ¬ AreRationallyIndependent (letterFreq w) := by
  obtain ⟨n, -, hn⟩ := h
  have hev : IsEventuallyPeriodicOneSided w := (InfiniteWord.morse_hedlund_oneSided w ⟨n, hn⟩).1
  exact hasLetterFreqs_and_not_rationallyIndependent_of_eventuallyPeriodic hev

end MorseHedlundRationalDependence

end Papers.arxiv_2603_07816
