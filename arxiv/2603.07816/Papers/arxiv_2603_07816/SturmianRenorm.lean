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

import Mathlib.Tactic.FinCases
import Papers.arxiv_2603_07816.MorseHedlund

/-!
# Sturmian Renormalization, Stability, and Uniform Recurrence

Formalizes the first half of Chapter 1, Section 3.3 of Mélodie Andrieu's lecture notes *Infinite
Words with very Low Factor Complexity: an introduction to Combinatorics on Words*
(`arXiv:2603.07816`, lines 405–505 of `Valpo_Lecture.tex`) under standard Lean axioms.

## Main declarations

* Type dichotomy: `sturmianTypeBit`, `IsSturmian.mem_factors_zero_one`,
  `IsSturmian.mem_factors_one_zero`, `IsSturmian.sturmianTypeOne_iff_not_one_one`,
  `IsSturmian.existsUnique_double_mem_factors`, `IsSturmian.double_typeBit_mem_factors`,
  `IsSturmian.double_one_sub_typeBit_not_mem_factors`.
* Reconstruction & `exo:resubstitute`: `substInf_renormLetter_of_zero_eq`,
  `shiftWord_substInf_renormLetter_of_zero_eq`, `renormLetter_substInf`,
  `exists_shiftWord_ne_substInf_renormLetter`, `exo_resubstitute_part2`.
* Stability (`th:stability_sturmian`): `IsSturmian.renormLetter`, `IsSturmian.sturmianRenorm`,
  `IsSturmian.sturmianRenorm_iterate`.
* Run-lengths & uniform recurrence (`exo_UR`): `IsSturmian.renormType_frequently`,
  `IsSturmian.runBoundary_strictMono_of_pos`, `IsSturmian.one_le_runLengthSeq`,
  `IsSturmian.runLengthSeq_zero_eq_zero_iff`, `IsSturmian.isUniformlyRecurrent`.

## Source correspondence

Lines 405–505 of `Valpo_Lecture.tex`: Sturmian type 1/2 dichotomy (L410), `th:stability_sturmian`
(L426–435, L473–483), `exo:resubstitute` (L454–468), and `exo_UR` (L488–491).

## Formalization Notes

None.
-/

public section

open InfiniteWord Set

namespace Papers.arxiv_2603_07816

/-! ### 1. Binary Helpers and Sturmian Type 1 / Type 2 Dichotomy -/

section TypeDichotomy

/-- In `Fin 2`, `1 - i ≠ i`. -/
theorem fin2_ne_one_sub (i : Fin 2) : (1 : Fin 2) - i ≠ i := by fin_cases i <;> decide

/-- Involution law in `Fin 2`: `1 - (1 - i) = i`. -/
theorem fin2_one_sub_one_sub (i : Fin 2) : (1 : Fin 2) - (1 - i) = i := by
  fin_cases i <;> decide

/-- Binary dichotomy in `Fin 2`: every element equals `i` or `1 - i`. -/
theorem fin2_eq_or_eq_one_sub (i x : Fin 2) : x = i ∨ x = 1 - i := by
  fin_cases i <;> fin_cases x <;> decide

/-- Image of `i` under `sigmaBit i` is `[i]`. -/
theorem sigmaBit_self (i : Fin 2) : sigmaBit i i = [i] := by fin_cases i <;> simp

/-- Image of `1 - i` under `sigmaBit i` is `[i, 1 - i]`. -/
theorem sigmaBit_one_sub (i : Fin 2) : sigmaBit i (1 - i) = [i, 1 - i] := by
  fin_cases i <;> simp

private lemma infSlice_mem_factors {α : Type*} (w : ℕ → α) (pos len : ℕ) :
    infSlice w pos len ∈ oneSidedWordFactors w := ⟨pos, by rw [length_infSlice]⟩

private lemma getElem_of_infSlice_eq {α : Type*} {w : ℕ → α} {pos : ℕ} {u : List α}
    (h : infSlice w pos u.length = u) {t : ℕ} (ht : t < u.length) : w (pos + t) = u[t] := by
  have hg := congrArg (·[t]?) h
  rwa [List.getElem?_eq_getElem (by simp [ht]), List.getElem?_eq_getElem ht, getElem_infSlice,
    Option.some.injEq] at hg

/-- Absence of `[j, j]` from `oneSidedWordFactors w` forbids consecutive `j` occurrences. -/
theorem no_adj_of_not_mem_factors {w : ℕ → Fin 2} {j : Fin 2}
    (hno : [j, j] ∉ oneSidedWordFactors w) (k : ℕ) : ¬ (w k = j ∧ w (k + 1) = j) :=
  fun ⟨h1, h2⟩ ↦ hno ⟨k, by rw [List.length_cons, List.length_singleton, infSlice_two, h1, h2]⟩

private lemma pair_sub_mem_factors_of_not_eventuallyPeriodic {w : ℕ → Fin 2}
    (hnep : ¬ IsEventuallyPeriodicOneSided w) (a : Fin 2) :
    [a, 1 - a] ∈ oneSidedWordFactors w := by
  by_contra hno
  have hstep : ∀ k, w k = a → w (k + 1) = a := fun k hk ↦ (fin2_eq_or_eq_one_sub a _).resolve_right
    fun h ↦ hno ⟨k, by rw [List.length_cons, List.length_singleton, infSlice_two, hk, h]⟩
  by_cases hex : ∃ N, w N = a
  · obtain ⟨N, hN⟩ := hex
    have hc : ∀ d, w (N + d) = a := fun d ↦ by
      induction d with
      | zero => simpa using hN
      | succ d ih => exact hstep (N + d) ih
    exact hnep ⟨1, Nat.zero_lt_one, N, fun i hi ↦ by
      rw [show i + 1 = N + (i - N + 1) by omega, hc, show i = N + (i - N) by omega, hc]⟩
  · push Not at hex
    have hc : ∀ k, w k = 1 - a := fun k ↦ (fin2_eq_or_eq_one_sub a _).resolve_left (hex k)
    exact hnep ⟨1, Nat.zero_lt_one, 0, fun i _ ↦ by rw [hc, hc]⟩

/-- Every Sturmian word on `Fin 2` contains the factor `[0, 1]`. -/
theorem IsSturmian.mem_factors_zero_one {w : ℕ → Fin 2} (hw : IsSturmian w) :
    [(0 : Fin 2), 1] ∈ oneSidedWordFactors w :=
  pair_sub_mem_factors_of_not_eventuallyPeriodic hw.not_eventuallyPeriodic 0

/-- Every Sturmian word on `Fin 2` contains the factor `[1, 0]`. -/
theorem IsSturmian.mem_factors_one_zero {w : ℕ → Fin 2} (hw : IsSturmian w) :
    [(1 : Fin 2), 0] ∈ oneSidedWordFactors w :=
  pair_sub_mem_factors_of_not_eventuallyPeriodic hw.not_eventuallyPeriodic 1

/-- Sturmian type dichotomy (L410): a Sturmian word on `Fin 2` has type `1` (`[0, 0] ∈ L(w)`)
if and only if `[1, 1] ∉ L(w)`. -/
theorem IsSturmian.sturmianTypeOne_iff_not_one_one {w : ℕ → Fin 2} (hw : IsSturmian w) :
    sturmianTypeOne w ↔ [(1 : Fin 2), 1] ∉ oneSidedWordFactors w := by
  have hp2 : (oneSidedLanguageOfLength w 2).ncard = 3 := by
    rw [← oneSidedComplexity_def, isSturmian_iff.mp hw 2]
  have hsub4 : oneSidedLanguageOfLength w 2 ⊆
      ({[(0 : Fin 2), 0], [0, 1], [1, 0], [1, 1]} : Set (List (Fin 2))) := by
    rintro u ⟨i, rfl⟩; rw [infSlice_two]
    rcases fin2_eq_or_eq_one_sub 0 (w i) with h0 | h0 <;>
      rcases fin2_eq_or_eq_one_sub 0 (w (i + 1)) with h1 | h1 <;> simp [h0, h1]
  have h01 := mem_oneSidedLanguageOfLength_iff_factors.mpr ⟨hw.mem_factors_zero_one, rfl⟩
  have h10 := mem_oneSidedLanguageOfLength_iff_factors.mpr ⟨hw.mem_factors_one_zero, rfl⟩
  rw [sturmianTypeOne_iff]
  refine ⟨fun h00 h11 ↦ ?_, fun hnot11 ↦ by_contra fun hnot00 ↦ ?_⟩
  · have heq : oneSidedLanguageOfLength w 2 =
        ({[(0 : Fin 2), 0], [0, 1], [1, 0], [1, 1]} : Set (List (Fin 2))) :=
      Set.Subset.antisymm hsub4 fun u hu ↦ by
        rcases hu with rfl | rfl | rfl | rfl
        · exact mem_oneSidedLanguageOfLength_iff_factors.mpr ⟨h00, rfl⟩
        · exact h01
        · exact h10
        · exact mem_oneSidedLanguageOfLength_iff_factors.mpr ⟨h11, rfl⟩
    rw [heq, Set.ncard_insert_of_notMem (by decide), Set.ncard_insert_of_notMem (by decide),
      Set.ncard_pair (by decide)] at hp2
    omega
  · have hsub : oneSidedLanguageOfLength w 2 ⊆
        ({[(0 : Fin 2), 1], [1, 0]} : Set (List (Fin 2))) := fun u hu ↦ by
      rcases hsub4 hu with rfl | rfl | rfl | rfl
      · exact absurd (mem_oneSidedLanguageOfLength_iff_factors.mp hu).1 hnot00
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
      · exact absurd (mem_oneSidedLanguageOfLength_iff_factors.mp hu).1 hnot11
    have := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans_eq (Set.ncard_pair (by decide))
    omega

/-- A Sturmian word on `Fin 2` contains `[i, i]` for a unique letter `i : Fin 2`. -/
theorem IsSturmian.existsUnique_double_mem_factors {w : ℕ → Fin 2} (hw : IsSturmian w) :
    ∃! i : Fin 2, [i, i] ∈ oneSidedWordFactors w := by
  by_cases h : sturmianTypeOne w
  · exact ⟨0, sturmianTypeOne_iff.mp h, fun j hj ↦ by
      fin_cases j <;> [rfl; exact absurd hj (hw.sturmianTypeOne_iff_not_one_one.mp h)]⟩
  · exact ⟨1, by_contra fun h11 ↦ h (hw.sturmianTypeOne_iff_not_one_one.mpr h11), fun j hj ↦ by
      fin_cases j <;> [exact absurd (sturmianTypeOne_iff.mpr hj) h; rfl]⟩

/-- The Sturmian type bit of `w : ℕ → Fin 2`: `0` for type `1`, `1` for type `2`. -/
noncomputable def sturmianTypeBit (w : ℕ → Fin 2) : Fin 2 := sturmianRenormType w 0

/-- Definitional expansion of `sturmianTypeBit`. -/
theorem sturmianTypeBit_def (w : ℕ → Fin 2) :
    sturmianTypeBit w = sturmianRenormType w 0 := by rfl

theorem sturmianTypeBit_eq_zero_iff {w : ℕ → Fin 2} :
    sturmianTypeBit w = 0 ↔ sturmianTypeOne w := by
  classical rw [sturmianTypeBit_def, sturmianRenormType_def, Function.iterate_zero_apply]
  split_ifs with h <;> [exact iff_of_true rfl h; exact iff_of_false (by decide) h]

theorem sturmianTypeBit_eq_one_iff {w : ℕ → Fin 2} :
    sturmianTypeBit w = 1 ↔ ¬ sturmianTypeOne w := by
  classical rw [sturmianTypeBit_def, sturmianRenormType_def, Function.iterate_zero_apply]
  split_ifs with h <;> [exact iff_of_false (by decide) (not_not.mpr h); exact iff_of_true rfl h]

theorem sturmianRenorm_eq_renormLetter (w : ℕ → Fin 2) :
    sturmianRenorm w = renormLetter (sturmianTypeBit w) w := by
  by_cases h : sturmianTypeOne w
  · rw [sturmianRenorm_of_typeOne h, sturmianTypeBit_eq_zero_iff.mpr h]
  · rw [sturmianRenorm_of_not_typeOne h, sturmianTypeBit_eq_one_iff.mpr h]

theorem sturmianRenormType_iterate (w : ℕ → Fin 2) (k n : ℕ) :
    sturmianRenormType (sturmianRenorm^[k] w) n = sturmianRenormType w (n + k) := by
  classical rw [sturmianRenormType_def, sturmianRenormType_def, Function.iterate_add_apply]

/-- For a Sturmian word `w`, `[i, i] ∈ L(w)` where `i = sturmianTypeBit w`. -/
theorem IsSturmian.double_typeBit_mem_factors {w : ℕ → Fin 2} (hw : IsSturmian w) :
    [sturmianTypeBit w, sturmianTypeBit w] ∈ oneSidedWordFactors w := by
  by_cases h : sturmianTypeOne w
  · rw [sturmianTypeBit_eq_zero_iff.mpr h]; exact sturmianTypeOne_iff.mp h
  · rw [sturmianTypeBit_eq_one_iff.mpr h]
    exact by_contra fun h11 ↦ h (hw.sturmianTypeOne_iff_not_one_one.mpr h11)

/-- For a Sturmian word `w`, `[1 - i, 1 - i] ∉ L(w)` where `i = sturmianTypeBit w`. -/
theorem IsSturmian.double_one_sub_typeBit_not_mem_factors {w : ℕ → Fin 2} (hw : IsSturmian w) :
    [1 - sturmianTypeBit w, 1 - sturmianTypeBit w] ∉ oneSidedWordFactors w := by
  by_cases h : sturmianTypeOne w
  · rw [sturmianTypeBit_eq_zero_iff.mpr h]; exact hw.sturmianTypeOne_iff_not_one_one.mp h
  · rw [sturmianTypeBit_eq_one_iff.mpr h]; exact fun h00 ↦ h (sturmianTypeOne_iff.mpr h00)

end TypeDichotomy

/-! ### 2. Exact Reconstruction and Exercise `exo:resubstitute` -/

section Reconstruction

/-- Congruence for `substInf` under equal substitutions. -/
theorem substInf_congr {α β : Type*} {σ τ : α → List β} (hσ : ∀ a, σ a ≠ [])
    (hτ : ∀ a, τ a ≠ []) (h : σ = τ) (u : ℕ → α) : substInf σ hσ u = substInf τ hτ u := by
  subst h; rfl

private lemma substPrefixLen_mono {α β : Type*} (σ : α → List β) (z : ℕ → α) :
    Monotone (substPrefixLen σ z) :=
  monotone_nat_of_le_succ fun n ↦ by rw [substPrefixLen_succ]; omega

private lemma substInf_shiftWord {α β : Type*} (τ : α → List β) (hτ : ∀ a, τ a ≠ [])
    (d : ℕ) (z : ℕ → α) :
    substInf τ hτ (shiftWord d z) = shiftWord (substPrefixLen τ z d) (substInf τ hτ z) := by
  funext n; rw [shiftWord_apply]
  have hsplit : substList τ (prefixWord z (d + (n + 1))) =
      substList τ (prefixWord z d) ++ substList τ (prefixWord (shiftWord d z) (n + 1)) := by
    rw [prefixWord_def, infSlice_add, Nat.zero_add, ← prefixWord_def, substList_append,
      prefixWord_def (shiftWord d z), infSlice_shiftWord, Nat.zero_add]
  have hlen1 : n < (substList τ (prefixWord (shiftWord d z) (n + 1))).length := by
    have := le_substPrefixLen_of_nonempty hτ (shiftWord d z) (n + 1)
    rw [substPrefixLen_def] at this; omega
  have hlen2 : n + substPrefixLen τ z d < (substList τ (prefixWord z (d + (n + 1)))).length := by
    rw [hsplit, List.length_append, ← substPrefixLen_def]; omega
  rw [substInf_eq_getElem hτ _ hlen1, substInf_eq_getElem hτ _ hlen2]
  simp only [hsplit, List.getElem_append_right (by rw [← substPrefixLen_def]; omega :
    (substList τ (prefixWord z d)).length ≤ n + substPrefixLen τ z d),
    ← substPrefixLen_def, Nat.add_sub_cancel]

/-- Composition law for infinite non-erasing substitutions: `τ(σ(z)) = (τ ∘ σ)(z)`. -/
theorem substInf_substInf {α β γ : Type*} (τ : β → List γ) (hτ : ∀ b, τ b ≠ [])
    (σ : α → List β) (hσ : ∀ a, σ a ≠ []) (z : ℕ → α) :
    substInf τ hτ (substInf σ hσ z) =
      substInf (fun a ↦ substList τ (σ a)) (fun a ↦ by
        cases h : σ a with
        | nil => exact absurd h (hσ a)
        | cons b l => simp [substList_cons, hτ b])
        z := by
  have hne : ∀ a, substList τ (σ a) ≠ [] := fun a ↦ by
    cases h : σ a with
    | nil => exact absurd h (hσ a)
    | cons b l => simp [substList_cons, hτ b]
  funext n
  have hpref : substList τ (prefixWord (substInf σ hσ z) (substPrefixLen σ z (n + 1))) =
      substList (fun a ↦ substList τ (σ a)) (prefixWord z (n + 1)) := by
    rw [prefixWord_substInf, substList_comp]
  have hlen2 : n < (substList (fun a ↦ substList τ (σ a)) (prefixWord z (n + 1))).length := by
    have := le_substPrefixLen_of_nonempty hne z (n + 1); rw [substPrefixLen_def] at this; omega
  rw [substInf_eq_getElem hτ _ (hpref.symm ▸ hlen2), substInf_eq_getElem hne z hlen2]
  simp only [hpref]

private lemma exists_substPrefixLen_bracket {α β : Type*} (σ : α → List β)
    (hσ : ∀ a, σ a ≠ []) (z : ℕ → α) (x : ℕ) :
    ∃ m, substPrefixLen σ z m ≤ x ∧ x < substPrefixLen σ z (m + 1) := by
  classical
  have hex : ∃ m, x < substPrefixLen σ z (m + 1) :=
    ⟨x, by have := le_substPrefixLen_of_nonempty hσ z (x + 1); omega⟩
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  cases h : Nat.find hex with
  | zero => rw [substPrefixLen_zero]; exact Nat.zero_le _
  | succ m' => have := Nat.find_min hex (show m' < Nat.find hex by omega); omega

private lemma renormPos_le_succ_add_two (i : Fin 2) (w : ℕ → Fin 2) (n : ℕ) :
    renormPos i w (n + 1) ≤ renormPos i w n + 2 := by rw [renormPos_succ]; split_ifs <;> omega

/-- Every index `n` is bracketed by `renormPos i w r ∈ [n, n + 1]` for some `r`. -/
theorem exists_renormPos_ge_le_succ (i : Fin 2) (w : ℕ → Fin 2) (n : ℕ) :
    ∃ r, n ≤ renormPos i w r ∧ renormPos i w r ≤ n + 1 := by
  classical
  have hex : ∃ r, n ≤ renormPos i w r := ⟨n, (renormPos_strictMono i w).id_le n⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  cases h : Nat.find hex with
  | zero => rw [renormPos_zero]; split_ifs <;> omega
  | succ s =>
    have := Nat.find_min hex (show s < Nat.find hex by omega)
    have := renormPos_le_succ_add_two i w s; omega

private lemma exists_renormPos_eq_of_kept {i : Fin 2} {w : ℕ → Fin 2} {k : ℕ}
    (hk : keptInRenorm i w k = true) : ∃ r : ℕ, renormPos i w r = k := by
  classical
  have hex : ∃ r, k ≤ renormPos i w r := ⟨k, (renormPos_strictMono i w).id_le k⟩
  obtain ⟨r, hr, hmin⟩ : ∃ r, k ≤ renormPos i w r ∧ ∀ s < r, ¬ k ≤ renormPos i w s :=
    ⟨Nat.find hex, Nat.find_spec hex, fun _ hs ↦ Nat.find_min hex hs⟩
  refine ⟨r, ?_⟩
  cases r with
  | zero =>
    rw [renormPos_zero] at hr ⊢
    cases h0 : keptInRenorm i w 0 <;> simp only [h0, Bool.false_eq_true, ↓reduceIte] at hr ⊢
    · have : k ≠ 0 := fun hkz ↦ by subst hkz; simp [h0] at hk
      omega
    · omega
  | succ s =>
    have := hmin s (Nat.lt_succ_self s)
    rw [renormPos_succ] at hr ⊢
    cases h1 : keptInRenorm i w (renormPos i w s + 1) <;>
      simp only [h1, Bool.false_eq_true, ↓reduceIte] at hr ⊢
    · have : k ≠ renormPos i w s + 1 := fun heq ↦ by subst heq; simp [h1] at hk
      omega
    · omega

private lemma apply_renormPos_add_one {i : Fin 2} {w : ℕ → Fin 2}
    (hno : [1 - i, 1 - i] ∉ oneSidedWordFactors w) (n : ℕ) : w (renormPos i w n + 1) = i := by
  have hk := (keptInRenorm_eq_true_iff i w _).mp (keptInRenorm_renormPos i w n)
  rcases fin2_eq_or_eq_one_sub i (w (renormPos i w n + 1)) with h1 | h1
  · exact h1
  · rcases fin2_eq_or_eq_one_sub i (w (renormPos i w n)) with h0 | h0
    · exact absurd ⟨h0, h1⟩ hk
    · exact absurd ⟨h0, h1⟩ (no_adj_of_not_mem_factors hno _)

private lemma substList_infSlice_renormLetter_succ {i : Fin 2} {w : ℕ → Fin 2}
    (hno : [1 - i, 1 - i] ∉ oneSidedWordFactors w) (n k : ℕ) :
    substList (sigmaBit i) (infSlice (renormLetter i w) (n + 1) k) =
      infSlice w (renormPos i w n + 1) (renormPos i w (n + k) - renormPos i w n) := by
  have hstep : ∀ m, sigmaBit i (renormLetter i w (m + 1)) =
      infSlice w (renormPos i w m + 1) (renormPos i w (m + 1) - renormPos i w m) := fun m ↦ by
    have hp := apply_renormPos_add_one hno m; rw [renormLetter_apply, renormPos_succ]
    cases hk : keptInRenorm i w (renormPos i w m + 1)
    · have hpair : w (renormPos i w m + 1) = i ∧ w (renormPos i w m + 2) = 1 - i := by
        rw [keptInRenorm_def, decide_eq_false_iff_not, not_not] at hk; exact hk
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel_left]
      rw [hpair.2, sigmaBit_one_sub, infSlice_two, hpair.1, hpair.2]
    · simp only [↓reduceIte, Nat.add_sub_cancel_left, hp, sigmaBit_self, infSlice_one]
  induction k with
  | zero => simp
  | succ k ih =>
    have hle := (renormPos_strictMono i w).monotone (Nat.le_add_right n k)
    have hlt : renormPos i w (n + k) < renormPos i w (n + k + 1) :=
      renormPos_strictMono i w (show n + k < n + k + 1 by omega)
    rw [infSlice_add, infSlice_one, substList_append, substList_singleton, ih,
      show n + 1 + k = n + k + 1 by omega, hstep (n + k), show renormPos i w (n + k) + 1 =
        renormPos i w n + 1 + (renormPos i w (n + k) - renormPos i w n) by omega,
      ← infSlice_add, ← Nat.add_assoc]
    congr 1
    omega

/-- Prefix reconstruction formula for `σ_i(R_i(w))` up to a possible leading `i`. -/
theorem substList_prefixWord_renormLetter {i : Fin 2} {w : ℕ → Fin 2}
    (hno : [1 - i, 1 - i] ∉ oneSidedWordFactors w) (k : ℕ) :
    substList (sigmaBit i) (prefixWord (renormLetter i w) (k + 1)) =
      (if w 0 = i then [] else [i]) ++ prefixWord w (renormPos i w k + 1) := by
  have h0_eq : sigmaBit i (renormLetter i w 0) =
      (if w 0 = i then [] else [i]) ++ prefixWord w (renormPos i w 0 + 1) := by
    rcases fin2_eq_or_eq_one_sub i (w 0) with h0 | h0
    · simp only [h0, ↓reduceIte, List.nil_append, renormLetter_apply, renormPos_zero]
      cases hk : keptInRenorm i w 0
      · have hp : w 0 = i ∧ w 1 = 1 - i := by
          rw [keptInRenorm_def, decide_eq_false_iff_not, not_not] at hk; exact hk
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hp.2, sigmaBit_one_sub, prefixWord_def, infSlice_two, hp.1, hp.2]
      · simp only [↓reduceIte, h0, sigmaBit_self, Nat.zero_add, prefixWord_one]
    · have hk : keptInRenorm i w 0 = true :=
        (keptInRenorm_eq_true_iff _ _ _).mpr fun ⟨heq, _⟩ ↦ fin2_ne_one_sub i (h0.symm.trans heq)
      simp only [h0, fin2_ne_one_sub i, ↓reduceIte, renormLetter_apply, renormPos_zero, hk,
        Nat.zero_add, prefixWord_one, sigmaBit_one_sub, List.singleton_append]
  have := (renormPos_strictMono i w).monotone (Nat.zero_le k)
  have hcat : infSlice w 0 (renormPos i w 0 + 1) ++
      infSlice w (renormPos i w 0 + 1) (renormPos i w k - renormPos i w 0) =
      prefixWord w (renormPos i w k + 1) := by
    have hadd := infSlice_add w 0 (renormPos i w 0 + 1) (renormPos i w k - renormPos i w 0)
    rw [Nat.zero_add] at hadd; rw [← hadd, prefixWord_def]; congr 1; omega
  rw [prefixWord_def, show k + 1 = 1 + k by omega, infSlice_add, infSlice_one, Nat.zero_add,
    substList_append, substList_singleton, h0_eq, List.append_assoc,
    substList_infSlice_renormLetter_succ hno 0 k, Nat.zero_add, prefixWord_def, hcat]

/-- Exact reconstruction when `w 0 = i`: `σ_i(R_i(w)) = w`. -/
theorem substInf_renormLetter_of_zero_eq {i : Fin 2} {w : ℕ → Fin 2}
    (hno : [1 - i, 1 - i] ∉ oneSidedWordFactors w) (h0 : w 0 = i) :
    substInf (sigmaBit i) (sigmaBit_ne_nil i) (renormLetter i w) = w := by
  funext n; have hpref := substList_prefixWord_renormLetter hno n
  simp only [h0, ↓reduceIte, List.nil_append] at hpref
  have hle := (renormPos_strictMono i w).id_le n
  dsimp only [id_eq] at hle
  rw [substInf_eq_getElem (sigmaBit_ne_nil i) _ (by rw [hpref, length_prefixWord]; omega)]
  simp only [hpref, getElem_prefixWord]

/-- Exact reconstruction when `w 0 = 1 - i`: `S(σ_i(R_i(w))) = w`. -/
theorem shiftWord_substInf_renormLetter_of_zero_eq {i : Fin 2} {w : ℕ → Fin 2}
    (hno : [1 - i, 1 - i] ∉ oneSidedWordFactors w) (h0 : w 0 = 1 - i) :
    shiftWord 1 (substInf (sigmaBit i) (sigmaBit_ne_nil i) (renormLetter i w)) = w := by
  funext n; rw [shiftWord_apply]; have hpref := substList_prefixWord_renormLetter hno n
  simp only [h0, fin2_ne_one_sub i, ↓reduceIte, List.singleton_append] at hpref
  have hle := (renormPos_strictMono i w).id_le n
  dsimp only [id_eq] at hle
  rw [substInf_eq_getElem (sigmaBit_ne_nil i) _
    (by rw [hpref, List.length_cons, length_prefixWord]; omega)]
  simp only [hpref, List.getElem_cons_succ, getElem_prefixWord]

/-- The initial letter of `σ_i(u)` is always `i`. -/
theorem substInf_sigmaBit_zero (i : Fin 2) (u : ℕ → Fin 2) :
    substInf (sigmaBit i) (sigmaBit_ne_nil i) u 0 = i := by
  have hlen : 0 < (substList (sigmaBit i) (prefixWord u 1)).length := by
    rw [prefixWord_one, substList_singleton]; exact List.length_pos_iff.mpr (sigmaBit_ne_nil i _)
  rw [substInf_eq_getElem (sigmaBit_ne_nil i) u hlen]
  simp only [prefixWord_one, substList_singleton]
  rcases fin2_eq_or_eq_one_sub i (u 0) with h | h <;> simp [h, sigmaBit_self, sigmaBit_one_sub]

private lemma substInf_sigmaBit_at_block (i : Fin 2) (u : ℕ → Fin 2) (n : ℕ) :
    infSlice (substInf (sigmaBit i) (sigmaBit_ne_nil i) u)
      (substPrefixLen (sigmaBit i) u n) (sigmaBit i (u n)).length = sigmaBit i (u n) := by
  have h1 := prefixWord_substInf (sigmaBit i) (sigmaBit_ne_nil i) u (n + 1)
  rw [substPrefixLen_succ, prefixWord_def, infSlice_add, Nat.zero_add, ← prefixWord_def,
    prefixWord_substInf, prefixWord_succ, substList_append, substList_singleton] at h1
  exact List.append_cancel_left h1

/-- Left inverse law: `R_i(σ_i(u)) = u` for every binary infinite word `u`. -/
theorem renormLetter_substInf (i : Fin 2) (u : ℕ → Fin 2) :
    renormLetter i (substInf (sigmaBit i) (sigmaBit_ne_nil i) u) = u := by
  set w := substInf (sigmaBit i) (sigmaBit_ne_nil i) u; set p := substPrefixLen (sigmaBit i) u
  have hpos_eq : ∀ n, renormPos i w n = p (n + 1) - 1 := fun n ↦ by
    have hstart : ∀ m, w (p m) = i := fun m ↦ by
      have hb := substInf_sigmaBit_at_block i u m
      rcases fin2_eq_or_eq_one_sub i (u m) with h | h
      · rw [h, sigmaBit_self] at hb; simpa [infSlice_one, w, p] using hb
      · rw [h, sigmaBit_one_sub] at hb
        exact (by simpa [infSlice_two, w, p] using hb : w (p m) = i ∧ _).1
    have hstep : ∀ m, (if keptInRenorm i w (p m) then p m else p m + 1) = p (m + 1) - 1 :=
      fun m ↦ by
        have hb := substInf_sigmaBit_at_block i u m
        rcases fin2_eq_or_eq_one_sub i (u m) with h | h
        · have hnext : p (m + 1) = p m + 1 := by simp [p, substPrefixLen_succ, h, sigmaBit_self]
          have hk : keptInRenorm i w (p m) = true := (keptInRenorm_eq_true_iff _ _ _).mpr
            fun ⟨_, hc⟩ ↦ fin2_ne_one_sub i (hc.symm.trans (by rw [← hnext]; exact hstart (m + 1)))
          simp only [hk, ↓reduceIte, hnext, Nat.add_sub_cancel]
        · have hnext : p (m + 1) = p m + 2 := by
            simp [p, substPrefixLen_succ, h, sigmaBit_one_sub]
          rw [h, sigmaBit_one_sub] at hb
          have hk : keptInRenorm i w (p m) = false := by
            rw [keptInRenorm_def, decide_eq_false_iff_not, not_not]
            simpa [infSlice_two, w, p] using hb
          simp only [hk, Bool.false_eq_true, ↓reduceIte, hnext]; omega
    induction n with
    | zero => rw [renormPos_zero]; simpa [p, substPrefixLen_zero] using hstep 0
    | succ n ih =>
      have hpos_p : 0 < p (n + 1) := (Nat.succ_pos n).trans_le
        (le_substPrefixLen_of_nonempty (sigmaBit_ne_nil i) u (n + 1))
      rw [renormPos_succ, ih, show p (n + 1) - 1 + 1 = p (n + 1) by omega,
        show p (n + 1) - 1 + 2 = p (n + 1) + 1 by omega]
      exact hstep (n + 1)
  funext n; rw [renormLetter_apply, hpos_eq,
    show p (n + 1) = p n + (sigmaBit i (u n)).length from substPrefixLen_succ _ _ _]
  have hb := substInf_sigmaBit_at_block i u n
  rcases fin2_eq_or_eq_one_sub i (u n) with h | h
  · rw [h, sigmaBit_self, List.length_singleton] at hb ⊢
    rw [Nat.add_sub_cancel]; simpa [infSlice_one, w, p] using hb
  · rw [h, sigmaBit_one_sub, List.length_cons, List.length_singleton] at hb ⊢
    rw [show p n + 2 - 1 = p n + 1 by omega]
    exact (by simpa [infSlice_two, w, p] using hb : _ ∧ w (p n + 1) = 1 - i).2

/-- Exercise `exo:resubstitute` (1) (shift failure for any Sturmian word): every Sturmian word
`w` of type `i` admits a shift `shiftWord k w` (still Sturmian of type `i`) that does not equal
`σ_i(R_i(shiftWord k w))`. -/
theorem exists_shiftWord_ne_substInf_renormLetter (w : ℕ → Fin 2) (hw : IsSturmian w)
    {i : Fin 2} (hno : [1 - i, 1 - i] ∉ oneSidedWordFactors w) :
    ∃ k : ℕ, IsSturmian (shiftWord k w) ∧
      [1 - i, 1 - i] ∉ oneSidedWordFactors (shiftWord k w) ∧
      shiftWord k w ≠
        substInf (sigmaBit i) (sigmaBit_ne_nil i) (renormLetter i (shiftWord k w)) := by
  obtain ⟨k, hk⟩ := pair_sub_mem_factors_of_not_eventuallyPeriodic hw.not_eventuallyPeriodic i
  have hk1 : w (k + 1) = 1 - i := (by simpa [infSlice_two] using hk : _ ∧ w (k + 1) = 1 - i).2
  refine ⟨k + 1, hw.shiftWord (k + 1),
    by rwa [oneSidedWordFactors_shiftWord_eq_of_recurrent hw.isRecurrent (k + 1)], fun heq ↦ ?_⟩
  have h0 := congrFun heq 0; rw [shiftWord_apply, Nat.zero_add, hk1, substInf_sigmaBit_zero] at h0
  exact fin2_ne_one_sub i h0

/-- Exercise `exo:resubstitute` (2): if `w` is Sturmian of type `i` and `u ∈ L(R_i(w))`, then
`σ_i(u) ∈ L(w)`. -/
theorem exo_resubstitute_part2 {w : ℕ → Fin 2} (hw : IsSturmian w) {i : Fin 2}
    (hno : [1 - i, 1 - i] ∉ oneSidedWordFactors w)
    {u : List (Fin 2)} (hu : u ∈ oneSidedWordFactors (renormLetter i w)) :
    substList (sigmaBit i) u ∈ oneSidedWordFactors w := by
  obtain ⟨m, hm⟩ := hu
  cases m with
  | succ n =>
    rw [← hm, substList_infSlice_renormLetter_succ hno n u.length]; exact infSlice_mem_factors w _ _
  | zero =>
    cases hlen : u.length with
    | zero => rw [List.length_eq_zero_iff.mp hlen, substList_nil]; exact ⟨0, rfl⟩
    | succ k =>
      have hu_eq : u = prefixWord (renormLetter i w) (k + 1) := by
        rw [prefixWord_def, ← hlen]; exact hm.symm
      rw [hu_eq, substList_prefixWord_renormLetter hno k]
      rcases fin2_eq_or_eq_one_sub i (w 0) with h0 | h0
      · simp only [h0, ↓reduceIte, List.nil_append, prefixWord_def]
        exact infSlice_mem_factors w 0 _
      · simp only [h0, fin2_ne_one_sub i, ↓reduceIte, List.singleton_append]
        obtain ⟨t, ht1, ht⟩ := hw.isRecurrent (prefixWord w (renormPos i w k + 1))
          (by rw [prefixWord_def]; exact infSlice_mem_factors w 0 _) 1
        have hlen_eq := length_prefixWord w (renormPos i w k + 1)
        have hwt : w t = 1 - i := by
          simpa [getElem_prefixWord, h0] using getElem_of_infSlice_eq ht (t := 0) (by omega)
        have hprev : w (t - 1) = i := (fin2_eq_or_eq_one_sub i _).resolve_right fun h ↦
          no_adj_of_not_mem_factors hno (t - 1) ⟨h, by rwa [Nat.sub_add_cancel ht1]⟩
        refine ⟨t - 1, ?_⟩
        rw [List.length_cons, hlen_eq,
          show renormPos i w k + 1 + 1 = 1 + (renormPos i w k + 1) by omega,
          infSlice_add, infSlice_one, Nat.sub_add_cancel ht1, hprev, List.singleton_append]
        rw [hlen_eq] at ht; exact congrArg (i :: ·) ht

end Reconstruction

/-! ### 3. Stability of Sturmian Words under Renormalization (`th:stability_sturmian`) -/

section Stability

private lemma not_eventuallyPeriodic_renormLetter {w : ℕ → Fin 2}
    (hnep : ¬ IsEventuallyPeriodicOneSided w) {i : Fin 2}
    (hno : [1 - i, 1 - i] ∉ oneSidedWordFactors w) :
    ¬ IsEventuallyPeriodicOneSided (renormLetter i w) := fun ⟨p, hp, N, hper⟩ ↦ by
  set u := renormLetter i w; set σ := sigmaBit i; have hσ := sigmaBit_ne_nil i
  have hsh : shiftWord (N + p) u = shiftWord N u := funext fun j ↦ by
    simp only [shiftWord_apply, show j + (N + p) = (j + N) + p by omega]
    exact hper (j + N) (by omega)
  have hinf := congrArg (substInf σ hσ) hsh; rw [substInf_shiftWord, substInf_shiftWord] at hinf
  have hlt1 : substPrefixLen σ u N < substPrefixLen σ u (N + 1) := by
    rw [substPrefixLen_succ]
    have hlen : 1 ≤ (σ (u N)).length := List.length_pos_iff.mpr (hσ (u N))
    omega
  have hlt2 := hlt1.trans_le (substPrefixLen_mono σ u (by omega : N + 1 ≤ N + p))
  have hev' : IsEventuallyPeriodicOneSided (substInf σ hσ u) :=
    ⟨substPrefixLen σ u (N + p) - substPrefixLen σ u N, by omega, substPrefixLen σ u N,
      fun m hm ↦ by
        have hval := congrFun hinf (m - substPrefixLen σ u N); simp only [shiftWord_apply] at hval
        rwa [show m - substPrefixLen σ u N + substPrefixLen σ u (N + p) =
          m + (substPrefixLen σ u (N + p) - substPrefixLen σ u N) by omega,
          Nat.sub_add_cancel hm] at hval⟩
  rcases fin2_eq_or_eq_one_sub i (w 0) with h0 | h0
  · exact hnep (substInf_renormLetter_of_zero_eq hno h0 ▸ hev')
  · rw [← isEventuallyPeriodic_shiftWord_iff 1,
      shiftWord_substInf_renormLetter_of_zero_eq hno h0] at hev'; exact hnep hev'

private lemma exists_common_suffix_split {α : Type*} :
    ∀ {u v : List α}, u.length = v.length → u ≠ v →
      ∃ (p r s : List α) (a b : α), a ≠ b ∧ u = p ++ [a] ++ s ∧ v = r ++ [b] ++ s := by
  intro u; induction u using List.reverseRecOn with
  | nil => intro v hlen hne; exact absurd (List.length_eq_zero_iff.mp hlen.symm).symm hne
  | append_singleton u' x ih =>
    intro v hlen hne
    cases v using List.reverseRecOn with
    | nil => simp at hlen
    | append_singleton v' y =>
      by_cases hxy : x = y
      · subst hxy; obtain ⟨p, r, s, a, b, hab, hu, hv⟩ :=
          ih (by simp at hlen; omega) fun h ↦ hne (by rw [h])
        exact ⟨p, r, s ++ [x], a, b, hab, by simp [hu, List.append_assoc],
          by simp [hv, List.append_assoc]⟩
      · exact ⟨u', v', [], x, y, hxy, by simp, by simp⟩

private lemma isRightSpecial_substList_append {w : ℕ → Fin 2} (hw : IsSturmian w) {i : Fin 2}
    (hno : [1 - i, 1 - i] ∉ oneSidedWordFactors w) {u : List (Fin 2)}
    (hu : IsRightSpecial (renormLetter i w) u) :
    IsRightSpecial w (substList (sigmaBit i) u ++ [i]) := by
  rw [isRightSpecial_fin2_iff] at hu
  have hui : u ++ [i] ∈ oneSidedWordFactors (renormLetter i w) := by
    fin_cases i <;> [exact hu.1; exact hu.2]
  have huj : u ++ [1 - i] ∈ oneSidedWordFactors (renormLetter i w) := by
    fin_cases i <;> [exact hu.2; exact hu.1]
  obtain ⟨c, hc⟩ := rightExtensions_nonempty (renormLetter i w) hui
  have h1 := exo_resubstitute_part2 hw hno (mem_rightExtensions_iff.mp hc)
  rw [substList_append, substList_append, substList_singleton, substList_singleton,
    sigmaBit_self] at h1
  have hii : substList (sigmaBit i) u ++ [i] ++ [i] ∈ oneSidedWordFactors w := by
    rcases fin2_eq_or_eq_one_sub i c with rfl | rfl
    · simpa [sigmaBit_self, List.append_assoc] using h1
    · rw [sigmaBit_one_sub] at h1
      exact mem_oneSidedWordFactors_of_append_right (v := [1 - i])
        (by simpa [List.append_assoc] using h1)
  have hij : substList (sigmaBit i) u ++ [i] ++ [1 - i] ∈ oneSidedWordFactors w := by
    have h2 := exo_resubstitute_part2 hw hno huj
    rw [substList_append, substList_singleton, sigmaBit_one_sub] at h2
    simpa [List.append_assoc] using h2
  rw [isRightSpecial_fin2_iff]; fin_cases i <;> [exact ⟨hii, hij⟩; exact ⟨hij, hii⟩]

/-- Theorem `th:stability_sturmian` (for a given type bit `i`): if `w` is Sturmian and
`[1 - i, 1 - i] ∉ L(w)`, then `R_i(w)` is Sturmian. -/
theorem IsSturmian.renormLetter {w : ℕ → Fin 2} (hw : IsSturmian w) {i : Fin 2}
    (hno : [1 - i, 1 - i] ∉ oneSidedWordFactors w) :
    IsSturmian (arxiv_2603_07816.renormLetter i w) := by
  set w' := arxiv_2603_07816.renormLetter i w
  have hnep := not_eventuallyPeriodic_renormLetter hw.not_eventuallyPeriodic hno
  have hsub : ∀ n, {u ∈ oneSidedLanguageOfLength w' n | IsRightSpecial w' u}.Subsingleton :=
    fun n u hu v hv ↦ by
      by_contra hne
      have hlen : u.length = v.length := (mem_oneSidedLanguageOfLength_iff_factors.mp hu.1).2.trans
        (mem_oneSidedLanguageOfLength_iff_factors.mp hv.1).2.symm
      obtain ⟨p, r, s, a, b, hab, hu_eq, hv_eq⟩ := exists_common_suffix_split hlen hne
      have hside : ∀ {x p' c}, x = p' ++ [c] ++ s → IsRightSpecial w' x →
          IsRightSpecial w (c :: (substList (sigmaBit i) s ++ [i])) := fun {x p' c} hx hrx ↦ by
        have hr := isRightSpecial_substList_append hw hno hrx
        have hap : ∀ {q z : List (Fin 2)}, IsRightSpecial w (q ++ z) → IsRightSpecial w z := by
          intro q z h; rw [isRightSpecial_fin2_iff] at h ⊢
          exact ⟨mem_oneSidedWordFactors_of_append_left (by simpa [List.append_assoc] using h.1),
            mem_oneSidedWordFactors_of_append_left (by simpa [List.append_assoc] using h.2)⟩
        rcases fin2_eq_or_eq_one_sub i c with hc | hc
        · rw [hx, hc, substList_append, substList_append, substList_singleton, sigmaBit_self] at hr
          rw [hc]
          exact hap (q := substList (sigmaBit i) p') (by simpa [List.append_assoc] using hr)
        · rw [hx, hc, substList_append, substList_append, substList_singleton,
            sigmaBit_one_sub] at hr
          rw [hc]
          exact hap (q := substList (sigmaBit i) p' ++ [i]) (by simpa [List.append_assoc] using hr)
      have hru' := hside hu_eq hu.2; have hrv' := hside hv_eq hv.2
      obtain ⟨z, -, huniq⟩ := hw.existsUnique_rightSpecial ((substList (sigmaBit i) s).length + 2)
      have hz1 := huniq _ ⟨mem_oneSidedLanguageOfLength_iff_factors.mpr
        ⟨(isRightSpecial_iff.mp hru').1, by simp⟩, hru'⟩
      have hz2 := huniq _ ⟨mem_oneSidedLanguageOfLength_iff_factors.mpr
        ⟨(isRightSpecial_iff.mp hrv').1, by simp⟩, hrv'⟩
      exact hab (List.cons.inj (hz1.trans hz2.symm)).1
  have hle : ∀ n, oneSidedComplexity w' n ≤ n + 1 := fun n ↦ by
    induction n with
    | zero => rw [oneSidedComplexity_zero]
    | succ n ih =>
      have := oneSidedComplexity_sub_eq_ncard_rightSpecial_fin2 w' n
      have : {u ∈ oneSidedLanguageOfLength w' n | IsRightSpecial w' u}.ncard ≤ 1 := by
        rcases (hsub n).eq_empty_or_singleton with h | ⟨u, h⟩ <;> rw [h] <;> simp
      omega
  rw [isSturmian_iff]
  exact fun n ↦ le_antisymm (hle n) (complexity_ge_succ_of_not_eventuallyPeriodic hnep n)

/-- Theorem `th:stability_sturmian`: if `w` is Sturmian, then `R(w)` is Sturmian. -/
theorem IsSturmian.sturmianRenorm {w : ℕ → Fin 2} (hw : IsSturmian w) :
    IsSturmian (arxiv_2603_07816.sturmianRenorm w) := by
  rw [sturmianRenorm_eq_renormLetter]
  exact hw.renormLetter hw.double_one_sub_typeBit_not_mem_factors

/-- Every iterate `R^[k](w)` of a Sturmian word is Sturmian. -/
theorem IsSturmian.sturmianRenorm_iterate {w : ℕ → Fin 2} (hw : IsSturmian w) (k : ℕ) :
    IsSturmian (arxiv_2603_07816.sturmianRenorm^[k] w) := by
  induction k with
  | zero => exact hw
  | succ k ih =>
    rw [Function.iterate_succ_apply']; exact ih.sturmianRenorm

end Stability

/-! ### 4. Exercise `exo_UR`: Frequent Switching, Run-Lengths, and Uniform Recurrence -/

section UniformRecurrence

private lemma renormPos_add_of_kept {i : Fin 2} {z : ℕ → Fin 2} {r pos : ℕ}
    (hr : renormPos i z r = pos) :
    ∀ t, (∀ s < t, keptInRenorm i z (pos + s + 1) = true) → renormPos i z (r + t) = pos + t
  | 0, _ => by simpa using hr
  | t + 1, hk => by
    rw [← Nat.add_assoc, renormPos_succ, renormPos_add_of_kept hr t fun s hs ↦ hk s (by omega),
      hk t (Nat.lt_succ_self t)]; simp only [↓reduceIte, Nat.add_assoc]

private lemma renormLetter_block_shrink {i : Fin 2} {z : ℕ → Fin 2} {m : ℕ} (hm : 1 ≤ m)
    (hmem : (1 - i) :: List.replicate m i ++ [1 - i] ∈ oneSidedWordFactors z) :
    (1 - i) :: List.replicate (m - 1) i ++ [1 - i] ∈ oneSidedWordFactors (renormLetter i z) := by
  obtain ⟨pos, hpos⟩ := hmem
  have hat : ∀ t < m + 2, z (pos + t) = if t = 0 ∨ t = m + 1 then 1 - i else i := fun t ht ↦ by
    rw [getElem_of_infSlice_eq hpos (by simp; omega)]
    cases t with
    | zero => simp
    | succ s =>
      simp only [List.cons_append, List.getElem_cons_succ]
      by_cases hs : s < m
      · rw [List.getElem_append_left (by simp [hs]), List.getElem_replicate]
        simp [show s ≠ m by omega]
      · obtain rfl : s = m := by omega
        rw [List.getElem_append_right (by simp)]
        simp
  have hk0 : keptInRenorm i z pos = true := (keptInRenorm_eq_true_iff _ _ _).mpr fun ⟨h, _⟩ ↦
    fin2_ne_one_sub i ((show z pos = 1 - i by simpa using hat 0 (by omega)).symm.trans h)
  obtain ⟨r, hr⟩ := exists_renormPos_eq_of_kept hk0
  have hkept : ∀ s < m - 1, keptInRenorm i z (pos + s + 1) = true := fun s hs ↦
    (keptInRenorm_eq_true_iff _ _ _).mpr fun ⟨_, h2⟩ ↦ by
      have h := hat (s + 2) (by omega)
      simp only [show s + 2 ≠ 0 by omega, show s + 2 ≠ m + 1 by omega, or_self, ↓reduceIte] at h
      exact fin2_ne_one_sub i ((show z (pos + (s + 2)) = 1 - i by
        rwa [show pos + (s + 2) = pos + s + 1 + 1 by omega]).symm.trans h)
  have hkm : keptInRenorm i z (pos + m) = false := by
    rw [keptInRenorm_def, decide_eq_false_iff_not, not_not]
    have h1 := hat m (by omega); have h2 := hat (m + 1) (by omega)
    simp only [show m ≠ 0 by omega, show m ≠ m + 1 by omega, or_self, ↓reduceIte] at h1
    simp only [or_true, ↓reduceIte] at h2; exact ⟨h1, by rwa [Nat.add_assoc]⟩
  have hlast : renormPos i z (r + m) = pos + m + 1 := by
    rw [show r + m = (r + (m - 1)) + 1 by omega, renormPos_succ,
      renormPos_add_of_kept hr (m - 1) hkept, show pos + (m - 1) + 1 = pos + m by omega, hkm]
    simp only [Bool.false_eq_true, ↓reduceIte]; omega
  refine ⟨r, List.ext_getElem (by simp) fun t ht _ ↦ ?_⟩
  have : t < m + 1 := by simp at ht; omega
  rw [getElem_infSlice, renormLetter_apply]
  rcases Nat.lt_trichotomy t m with htm | rfl | hgt
  · rw [renormPos_add_of_kept hr t fun s hs ↦ hkept s (by omega), hat t (by omega)]
    cases t with
    | zero => simp
    | succ s =>
      have hne : ¬ (s + 1 = 0 ∨ s + 1 = m + 1) := by omega
      simp only [hne, ↓reduceIte, List.cons_append, List.getElem_cons_succ,
        List.getElem_append_left (show s < (List.replicate (m - 1) i).length by simp; omega),
        List.getElem_replicate]
  · rw [hlast, Nat.add_assoc, hat (t + 1) (by omega)]; simp only [or_true, ↓reduceIte]
    cases t with
    | zero => omega
    | succ _ => simp [List.getElem_append_right]
  · omega

/-- Exercise `exo_UR` (1): both operators `R_1` (`0`) and `R_2` (`1`) occur infinitely often
along the renormalization orbit of any Sturmian word. -/
theorem IsSturmian.renormType_frequently {w : ℕ → Fin 2} (hw : IsSturmian w) (a : Fin 2) :
    ∀ N : ℕ, ∃ k ≥ N, sturmianRenormType w k = a := by
  intro N; by_contra! hne
  let i : Fin 2 := 1 - a; set w₀ := arxiv_2603_07816.sturmianRenorm^[N] w
  have hw₀ : IsSturmian w₀ := hw.sturmianRenorm_iterate N
  have htype₀ : ∀ k, sturmianRenormType w₀ k = i := fun k ↦ by
    rw [sturmianRenormType_iterate]
    exact (fin2_eq_or_eq_one_sub a _).resolve_left (hne (k + N) (by omega))
  have hno_a : ∀ k, [a, a] ∉
      oneSidedWordFactors (arxiv_2603_07816.sturmianRenorm^[k] w₀) := fun k ↦ by
    have hnot := (hw₀.sturmianRenorm_iterate k).double_one_sub_typeBit_not_mem_factors
    rwa [sturmianTypeBit_def, sturmianRenormType_iterate, Nat.zero_add, htype₀ k,
      fin2_one_sub_one_sub] at hnot
  obtain ⟨p, hp⟩ := pair_sub_mem_factors_of_not_eventuallyPeriodic hw₀.not_eventuallyPeriodic a
  have hwp : w₀ p = a := (by simpa [infSlice_two] using hp : w₀ p = a ∧ _).1
  obtain ⟨q, _, hq⟩ := hw₀.isRecurrent [a] ⟨p, by simp [hwp]⟩ (p + 1)
  have hex : ∃ d, w₀ (p + 1 + d) = a := ⟨q - (p + 1), by
    rw [show p + 1 + (q - (p + 1)) = q by omega]; simpa [infSlice_one] using hq⟩
  classical let m := Nat.find hex
  have hwm : w₀ (p + 1 + m) = a := Nat.find_spec hex
  have hmid : ∀ t < m, w₀ (p + 1 + t) = i := fun t ht ↦
    (fin2_eq_or_eq_one_sub a _).resolve_left (Nat.find_min hex ht)
  have hm_pos : 1 ≤ m := by
    by_contra hm0; have hm_eq : m = 0 := by omega
    rw [hm_eq, Nat.add_zero] at hwm; exact no_adj_of_not_mem_factors (hno_a 0) p ⟨hwp, hwm⟩
  have hblock0 : (1 - i) :: List.replicate m i ++ [1 - i] ∈ oneSidedWordFactors w₀ := by
    rw [fin2_one_sub_one_sub]
    have hrep : infSlice w₀ (p + 1) m = List.replicate m i :=
      List.ext_getElem (by simp) fun t ht _ ↦ by
        rw [length_infSlice] at ht; simp [getElem_infSlice, hmid t ht]
    refine ⟨p, ?_⟩
    rw [show (a :: List.replicate m i ++ [a]).length = 1 + m + 1 by simp; omega, infSlice_add,
      infSlice_add, infSlice_one, infSlice_one, hwp, hrep, ← Nat.add_assoc, hwm,
      List.singleton_append, List.cons_append]
  have hshrink : ∀ d ≤ m, (1 - i) :: List.replicate (m - d) i ++ [1 - i] ∈
      oneSidedWordFactors (arxiv_2603_07816.sturmianRenorm^[d] w₀) := fun d ↦ by
    induction d with
    | zero => intro _; simpa using hblock0
    | succ d ih =>
      intro hd; rw [Function.iterate_succ_apply', sturmianRenorm_eq_renormLetter,
        sturmianTypeBit_def, sturmianRenormType_iterate, Nat.zero_add, htype₀ d,
        show m - (d + 1) = (m - d) - 1 by omega]
      exact renormLetter_block_shrink (by omega) (ih (by omega))
  have hfinal := hshrink m le_rfl
  rw [Nat.sub_self, List.replicate_zero, fin2_one_sub_one_sub] at hfinal; exact hno_a m hfinal

/-- At each run boundary `runBoundary t (k + 1)`, the value differs from `runBlockLetter k`
whenever `t` takes both values infinitely often. -/
theorem runBoundary_mem_of_frequently {t : ℕ → Fin 2}
    (ht : ∀ a : Fin 2, ∀ N : ℕ, ∃ k ≥ N, t k = a) (k : ℕ) :
    runBoundary t k ≤ runBoundary t (k + 1) ∧ t (runBoundary t (k + 1)) ≠ runBlockLetter k := by
  obtain ⟨m, hm, htm⟩ := ht (1 - runBlockLetter k) (runBoundary t k)
  rw [runBoundary_succ]
  have hne : ({m : ℕ | runBoundary t k ≤ m ∧ t m ≠ runBlockLetter k}).Nonempty :=
    ⟨m, hm, by rw [htm]; exact fin2_ne_one_sub _⟩
  exact Nat.sInf_mem hne

/-- At each run boundary `runBoundary t (k + 1)`, `t` takes the value `runBlockLetter (k + 1)`. -/
theorem runBoundary_apply_succ_of_frequently {t : ℕ → Fin 2}
    (ht : ∀ a : Fin 2, ∀ N : ℕ, ∃ k ≥ N, t k = a) (k : ℕ) :
    t (runBoundary t (k + 1)) = runBlockLetter (k + 1) := by
  rw [runBlockLetter_succ]
  exact (fin2_eq_or_eq_one_sub (runBlockLetter k) _).resolve_left
    (runBoundary_mem_of_frequently ht k).2

/-- For any Sturmian word `w`, `runBoundary (sturmianRenormType w)` is strictly increasing on
indices `≥ 1`. -/
theorem IsSturmian.runBoundary_strictMono_of_pos {w : ℕ → Fin 2} (hw : IsSturmian w) :
    ∀ j k : ℕ, 1 ≤ j → j < k →
      runBoundary (sturmianRenormType w) j < runBoundary (sturmianRenormType w) k := by
  have hstep : ∀ k ≥ 1,
      runBoundary (sturmianRenormType w) k < runBoundary (sturmianRenormType w) (k + 1) := by
    intro k hk; obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
    have hmem := runBoundary_mem_of_frequently hw.renormType_frequently (k' + 1)
    have heq := runBoundary_apply_succ_of_frequently hw.renormType_frequently k'
    have : runBoundary (sturmianRenormType w) (k' + 1) ≠
        runBoundary (sturmianRenormType w) (k' + 1 + 1) := fun h ↦ hmem.2 (h ▸ heq)
    omega
  intro j k hj hjk
  induction hjk with
  | refl => exact hstep j hj
  | @step m hm ih =>
    exact ih.trans (hstep m (Nat.le_of_lt (Nat.lt_of_le_of_lt hj hm)))

/-- For any Sturmian word `w`, every run-length `b_k` with `k ≥ 1` is positive (`1 ≤ b_k`). -/
theorem IsSturmian.one_le_runLengthSeq {w : ℕ → Fin 2} (hw : IsSturmian w) {k : ℕ} (hk : 1 ≤ k) :
    1 ≤ runLengthSeq (sturmianRenormType w) k := by
  rw [runLengthSeq_def]
  have := hw.runBoundary_strictMono_of_pos k (k + 1) hk (Nat.lt_succ_self k); omega

/-- For any Sturmian word `w`, `b_0 = 0` if and only if `w` is not of type `1` (i.e., type `2`). -/
theorem IsSturmian.runLengthSeq_zero_eq_zero_iff {w : ℕ → Fin 2} (hw : IsSturmian w) :
    runLengthSeq (sturmianRenormType w) 0 = 0 ↔ ¬ sturmianTypeOne w := by
  rw [runLengthSeq_def, runBoundary_zero, Nat.sub_zero, ← sturmianTypeBit_eq_one_iff,
    sturmianTypeBit_def]
  constructor
  · intro h0; have hne := (runBoundary_mem_of_frequently hw.renormType_frequently 0).2
    rw [h0, runBlockLetter_zero] at hne; exact (fin2_eq_or_eq_one_sub 0 _).resolve_left hne
  · intro h1; apply Nat.le_zero.mp; rw [runBoundary_succ, runBoundary_zero]
    exact Nat.sInf_le ⟨le_rfl, by rw [h1, runBlockLetter_zero]; decide⟩

/-- Every letter occurs with bounded gaps in a Sturmian word on `Fin 2`. -/
theorem letter_bounded_gaps {z : ℕ → Fin 2} (hz : IsSturmian z) (a : Fin 2) :
    ∃ G : ℕ, 0 < G ∧ ∀ j : ℕ, ∃ k : ℕ, j ≤ k ∧ k < j + G ∧ z k = a := by
  set i := sturmianTypeBit z; have hno := hz.double_one_sub_typeBit_not_mem_factors
  rcases fin2_eq_or_eq_one_sub i a with rfl | rfl
  · refine ⟨2, by omega, fun j ↦ ?_⟩
    rcases fin2_eq_or_eq_one_sub i (z j) with hj | hj
    · exact ⟨j, le_rfl, by omega, hj⟩
    · exact ⟨j + 1, by omega, by omega, (fin2_eq_or_eq_one_sub i _).resolve_right
        fun h1 ↦ no_adj_of_not_mem_factors hno j ⟨hj, h1⟩⟩
  · classical
    have hex : ∃ b, sturmianRenormType z b = 1 - i := by
      obtain ⟨b, -, hb⟩ := hz.renormType_frequently (1 - i) 0; exact ⟨b, hb⟩
    let b := Nat.find hex; have hb_eq : sturmianRenormType z b = 1 - i := Nat.find_spec hex
    have hlt_eq : ∀ t < b, sturmianRenormType z t = i := fun t ht ↦
      (fin2_eq_or_eq_one_sub i _).resolve_right (Nat.find_min hex ht)
    have hrep_shrink : ∀ {y : ℕ → Fin 2} {m : ℕ}, 1 ≤ m →
        List.replicate (m + 1) i ∈ oneSidedWordFactors y →
        List.replicate m i ∈ oneSidedWordFactors (renormLetter i y) := fun {y m} hm ⟨pos, hpos⟩ ↦ by
      have hat : ∀ t < m + 1, y (pos + t) = i := fun t ht ↦ by
        rw [getElem_of_infSlice_eq hpos (by simp [ht]), List.getElem_replicate]
      have hkept : ∀ t < m, keptInRenorm i y (pos + t) = true := fun t ht ↦
        (keptInRenorm_eq_true_iff _ _ _).mpr fun ⟨_, h2⟩ ↦
          fin2_ne_one_sub i (h2.symm.trans (show y (pos + (t + 1)) = i by
            simpa [Nat.add_assoc] using hat (t + 1) (by omega)))
      obtain ⟨r, hr⟩ := exists_renormPos_eq_of_kept (by simpa using hkept 0 (by omega))
      refine ⟨r, List.ext_getElem (by simp) fun t ht _ ↦ ?_⟩
      rw [length_infSlice, List.length_replicate] at ht
      rw [getElem_infSlice, renormLetter_apply, List.getElem_replicate,
        renormPos_add_of_kept hr t fun s hs ↦ by
          rw [show pos + s + 1 = pos + (s + 1) by omega]; exact hkept (s + 1) (by omega)]
      exact hat t (by omega)
    have hno_rep : List.replicate (b + 2) i ∉ oneSidedWordFactors z := fun hmem ↦ by
      have hshrink : ∀ d ≤ b, List.replicate (b + 2 - d) i ∈
          oneSidedWordFactors (sturmianRenorm^[d] z) := fun d ↦ by
        induction d with
        | zero => intro _; simpa using hmem
        | succ d ih =>
          intro hd; rw [Function.iterate_succ_apply', sturmianRenorm_eq_renormLetter,
            sturmianTypeBit_def, sturmianRenormType_iterate, Nat.zero_add, hlt_eq d (by omega)]
          have hprev := ih (by omega); rw [show b + 2 - d = (b + 2 - (d + 1)) + 1 by omega] at hprev
          exact hrep_shrink (by omega) hprev
      have h2 := hshrink b le_rfl; rw [show b + 2 - b = 2 by omega] at h2
      have hnot := (hz.sturmianRenorm_iterate b).double_one_sub_typeBit_not_mem_factors
      rw [sturmianTypeBit_def, sturmianRenormType_iterate, Nat.zero_add, hb_eq,
        fin2_one_sub_one_sub] at hnot; exact hnot h2
    refine ⟨b + 2, by omega, fun j ↦ ?_⟩; by_contra! hall
    refine hno_rep ⟨j, List.ext_getElem (by simp) fun t ht _ ↦ ?_⟩
    rw [length_infSlice, List.length_replicate] at ht; rw [getElem_infSlice, List.getElem_replicate]
    exact (fin2_eq_or_eq_one_sub i _).resolve_right (hall (j + t) (by omega) (by omega))

private lemma factor_len_two_bounded_gaps {z : ℕ → Fin 2} (hz : IsSturmian z)
    {u : List (Fin 2)} (hu : u ∈ oneSidedLanguageOfLength z 2) :
    ∃ R : ℕ, ∀ j : ℕ, ∃ k : ℕ, j ≤ k ∧ k + 2 ≤ j + R ∧ infSlice z k 2 = u := by
  set i := sturmianTypeBit z; have hno := hz.double_one_sub_typeBit_not_mem_factors
  obtain ⟨pos, rfl⟩ := hu; rw [infSlice_two]
  rcases fin2_eq_or_eq_one_sub i (z pos) with h0 | h0 <;>
    rcases fin2_eq_or_eq_one_sub i (z (pos + 1)) with h1 | h1
  · rw [h0, h1]; obtain ⟨G', -, hG'⟩ := letter_bounded_gaps (hz.renormLetter hno) i
    have hadd : ∀ n d, renormPos i z (n + d) ≤ renormPos i z n + 2 * d := fun n d ↦ by
      induction d with
      | zero => simp
      | succ d ih =>
        rw [← Nat.add_assoc]; have := renormPos_le_succ_add_two i z (n + d); omega
    refine ⟨2 * G' + 3, fun j ↦ ?_⟩; obtain ⟨r₀, hr₀_ge, _⟩ := exists_renormPos_ge_le_succ i z j
    obtain ⟨r, hr1, _, hr3⟩ := hG' r₀
    have := hadd r₀ (r - r₀)
    rw [Nat.add_sub_cancel' hr1] at this
    exact ⟨renormPos i z r, hr₀_ge.trans ((renormPos_strictMono i z).monotone hr1), by omega,
      by rw [infSlice_two, show z (renormPos i z r) = i by rwa [renormLetter_apply] at hr3,
        apply_renormPos_add_one hno r]⟩
  · rw [h0, h1]; obtain ⟨G, -, hG⟩ := letter_bounded_gaps hz (1 - i)
    refine ⟨G + 2, fun j ↦ ?_⟩; obtain ⟨k, hk1, hk2, hk3⟩ := hG (j + 1)
    have hprev : z (k - 1) = i := (fin2_eq_or_eq_one_sub i _).resolve_right fun hbad ↦
      no_adj_of_not_mem_factors hno (k - 1) ⟨hbad, by rwa [Nat.sub_add_cancel (by omega)]⟩
    exact ⟨k - 1, by omega, by omega,
      by rw [infSlice_two, hprev, Nat.sub_add_cancel (by omega), hk3]⟩
  · rw [h0, h1]; obtain ⟨G, -, hG⟩ := letter_bounded_gaps hz (1 - i)
    refine ⟨G + 1, fun j ↦ ?_⟩; obtain ⟨k, hk1, hk2, hk3⟩ := hG j
    have hnext : z (k + 1) = i := (fin2_eq_or_eq_one_sub i _).resolve_right fun hbad ↦
      no_adj_of_not_mem_factors hno k ⟨hk3, hbad⟩
    exact ⟨k, hk1, by omega, by rw [infSlice_two, hk3, hnext]⟩
  · exact absurd ⟨h0, h1⟩ (no_adj_of_not_mem_factors hno pos)

private noncomputable def renormSubst (w : ℕ → Fin 2) : ℕ → Fin 2 → List (Fin 2)
  | 0 => fun a ↦ [a]
  | k + 1 => fun a ↦ substList (renormSubst w k) (sigmaBit (sturmianRenormType w k) a)

private lemma renormSubst_ne_nil (w : ℕ → Fin 2) : ∀ k a, renormSubst w k a ≠ []
  | 0, _ => by simp [renormSubst]
  | k + 1, a => by
    simp only [renormSubst]; cases h : sigmaBit (sturmianRenormType w k) a with
    | nil => exact absurd h (sigmaBit_ne_nil _ _)
    | cons b l => simp [substList_cons, renormSubst_ne_nil w k b]

private lemma infSlice_substInf_eq {α β : Type*} (σ : α → List β) (hσ : ∀ a, σ a ≠ [])
    (z : ℕ → α) (r len : ℕ) :
    infSlice (substInf σ hσ z) (substPrefixLen σ z r)
      (substList σ (infSlice z r len)).length = substList σ (infSlice z r len) := by
  have h1 := prefixWord_substInf σ hσ z (r + len)
  have hlen : substPrefixLen σ z (r + len) =
      substPrefixLen σ z r + (substList σ (infSlice z r len)).length := by
    rw [substPrefixLen_def, prefixWord_def, infSlice_add, Nat.zero_add, substList_append,
      List.length_append, ← prefixWord_def, ← substPrefixLen_def]
  rw [hlen, prefixWord_def, infSlice_add, Nat.zero_add, ← prefixWord_def, prefixWord_substInf] at h1
  conv_rhs at h1 => rw [prefixWord_def, infSlice_add, Nat.zero_add, ← prefixWord_def,
    substList_append]
  exact List.append_cancel_left h1

/-- Exercise `exo_UR` (2): every Sturmian word on `Fin 2` is uniformly recurrent. -/
theorem IsSturmian.isUniformlyRecurrent {w : ℕ → Fin 2} (hw : IsSturmian w) :
    IsUniformlyRecurrentOneSided w := by
  intro u hu; by_cases hu_nil : u = []
  · subst hu_nil; exact ⟨0, fun j ↦ ⟨j, le_rfl, le_rfl, rfl⟩⟩
  have hmono : ∀ a, Monotone (fun k ↦ (renormSubst w k a).length) := fun a ↦
    monotone_nat_of_le_succ fun k ↦ by
      simp only [renormSubst]; rcases fin2_eq_or_eq_one_sub (sturmianRenormType w k) a with h | h
      · rw [h, sigmaBit_self, substList_singleton]
      · rw [h, sigmaBit_one_sub, substList_cons, substList_singleton, List.length_append]; omega
  have hsingle : ∀ (a : Fin 2) (M : ℕ), ∃ k, M ≤ (renormSubst w k a).length := fun a M ↦ by
    induction M with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ M ih =>
      obtain ⟨k, hk⟩ := ih; obtain ⟨k', hk', htk'⟩ := hw.renormType_frequently (1 - a) k
      refine ⟨k' + 1, ?_⟩
      have hk'_ge : M ≤ (renormSubst w k' a).length := hk.trans (hmono a hk')
      have ha : a = 1 - sturmianRenormType w k' := by rw [htk', fin2_one_sub_one_sub]
      have hpos_len := List.length_pos_iff.mpr (renormSubst_ne_nil w k' (sturmianRenormType w k'))
      simp only [renormSubst]
      rw [ha, sigmaBit_one_sub, substList_cons, substList_singleton, List.length_append, ← ha]
      omega
  obtain ⟨k₀, hk₀⟩ := hsingle 0 u.length; obtain ⟨k₁, hk₁⟩ := hsingle 1 u.length
  let k := max k₀ k₁
  have hk : ∀ a : Fin 2, u.length ≤ (renormSubst w k a).length := fun a ↦ by
    fin_cases a <;> [exact hk₀.trans (hmono 0 (le_max_left _ _));
      exact hk₁.trans (hmono 1 (le_max_right _ _))]
  have hshift : ∀ n, ∃ D : ℕ, w = arxiv_2603_07816.shiftWord D (substInf (renormSubst w n)
      (renormSubst_ne_nil w n) (arxiv_2603_07816.sturmianRenorm^[n] w)) := fun n ↦ by
    induction n with
    | zero =>
      refine ⟨0, funext fun j ↦ ?_⟩; simp only [shiftWord_zero, Function.iterate_zero_apply]
      have hid : ∀ l : List (Fin 2), substList (renormSubst w 0) l = l := fun l ↦ by
        induction l with
        | nil => exact substList_nil _
        | cons a l ih => rw [substList_cons, ih]; rfl
      have hlen : j < (substList (renormSubst w 0) (prefixWord w (j + 1))).length := by
        rw [hid, length_prefixWord]; omega
      rw [substInf_eq_getElem (renormSubst_ne_nil w 0) w hlen]; simp only [hid, getElem_prefixWord]
    | succ n ih =>
      obtain ⟨D, hD⟩ := ih
      set wn := arxiv_2603_07816.sturmianRenorm^[n] w; set in' := sturmianRenormType w n
      have hno : [1 - in', 1 - in'] ∉ oneSidedWordFactors wn := by
        have hnot := (hw.sturmianRenorm_iterate n).double_one_sub_typeBit_not_mem_factors
        rwa [sturmianTypeBit_def, sturmianRenormType_iterate, Nat.zero_add] at hnot
      have hwn1 : arxiv_2603_07816.sturmianRenorm^[n + 1] w =
          arxiv_2603_07816.renormLetter in' wn := by
        rw [Function.iterate_succ_apply', sturmianRenorm_eq_renormLetter, sturmianTypeBit_def,
          sturmianRenormType_iterate, Nat.zero_add]
      have hstep : ∃ d, wn = arxiv_2603_07816.shiftWord d (substInf (sigmaBit in')
          (sigmaBit_ne_nil in') (arxiv_2603_07816.sturmianRenorm^[n + 1] w)) := by
        rw [hwn1]; rcases fin2_eq_or_eq_one_sub in' (wn 0) with h0 | h0
        · exact ⟨0, by rw [shiftWord_zero, substInf_renormLetter_of_zero_eq hno h0]⟩
        · exact ⟨1, (shiftWord_substInf_renormLetter_of_zero_eq hno h0).symm⟩
      obtain ⟨d, hd⟩ := hstep
      refine ⟨D + substPrefixLen (renormSubst w n) (substInf (sigmaBit in') (sigmaBit_ne_nil in')
        (arxiv_2603_07816.sturmianRenorm^[n + 1] w)) d, ?_⟩
      conv_lhs => rw [hD, hd, substInf_shiftWord, shiftWord_add, substInf_substInf]
      rfl
  obtain ⟨D, hD⟩ := hshift k; set σ := renormSubst w k
  have hσ : ∀ a, σ a ≠ [] := renormSubst_ne_nil w k
  set z := arxiv_2603_07816.sturmianRenorm^[k] w; set Z := substInf σ hσ z
  obtain ⟨pos, hpos⟩ := hu
  have hposZ : infSlice Z (pos + D) u.length = u := by rwa [hD, infSlice_shiftWord] at hpos
  obtain ⟨m, hm_ge, hm_lt⟩ := exists_substPrefixLen_bracket σ hσ z (pos + D)
  let off : ℕ := pos + D - substPrefixLen σ z m
  have hlen2_eq : ∀ s, (substList σ (infSlice z s 2)).length =
      (σ (z s)).length + (σ (z (s + 1))).length := fun s ↦ by
    rw [infSlice_two, substList_cons, substList_singleton, List.length_append]
  have hoff_end : off + u.length ≤ (substList σ (infSlice z m 2)).length := by
    have := hlen2_eq m; have := substPrefixLen_succ σ z m; have := hk (z (m + 1)); omega
  have hu_in_block : ((substList σ (infSlice z m 2)).drop off).take u.length = u := by
    rw [← infSlice_substInf_eq σ hσ z m 2, infSlice_drop, infSlice_take,
      Nat.min_eq_left (by omega), show substPrefixLen σ z m + off = pos + D by omega, hposZ]
  obtain ⟨R₀, hR₀⟩ := factor_len_two_bounded_gaps (hw.sturmianRenorm_iterate k) ⟨m, rfl⟩
  let M : ℕ := max (σ 0).length (σ 1).length
  have hM : ∀ a : Fin 2, (σ a).length ≤ M := fun a ↦ by
    fin_cases a <;> [exact le_max_left _ _; exact le_max_right _ _]
  have hadd_le : ∀ r d, substPrefixLen σ z (r + d) ≤ substPrefixLen σ z r + d * M := fun r d ↦ by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← Nat.add_assoc, substPrefixLen_succ, Nat.succ_mul]; have := hM (z (r + d)); omega
  refine ⟨(R₀ + 1) * M, fun j ↦ ?_⟩
  obtain ⟨r₀', hr₀'_le, hr₀'_lt⟩ := exists_substPrefixLen_bracket σ hσ z (j + D)
  have hr₀_le : substPrefixLen σ z (r₀' + 1) ≤ j + D + M := by
    rw [substPrefixLen_succ]; have := hM (z r₀'); omega
  obtain ⟨r, hr1, hr2, hr3⟩ := hR₀ (r₀' + 1); have hmono := substPrefixLen_mono σ z hr1
  let q : ℕ := substPrefixLen σ z r + off
  have hq_end : q + u.length ≤ substPrefixLen σ z (r + 2) := by
    have := hlen2_eq r; rw [substPrefixLen_succ, substPrefixLen_succ, hr3] at *; omega
  have hr2_le : substPrefixLen σ z (r + 2) ≤ substPrefixLen σ z (r₀' + 1) + R₀ * M :=
    (substPrefixLen_mono σ z hr2).trans (hadd_le (r₀' + 1) R₀)
  refine ⟨q - D, by omega, by rw [Nat.add_mul, one_mul]; omega, ?_⟩
  rw [hD, infSlice_shiftWord, Nat.sub_add_cancel (by omega)]
  have hblk := infSlice_substInf_eq σ hσ z r 2; rw [hr3] at hblk
  have hdrop := congrArg (fun l ↦ (l.drop off).take u.length) hblk
  have hoff_le : u.length ≤ (substList σ (infSlice z m 2)).length - off := by omega
  rw [infSlice_drop, infSlice_take, Nat.min_eq_left hoff_le] at hdrop; exact hdrop.trans hu_in_block

end UniformRecurrence

end Papers.arxiv_2603_07816
