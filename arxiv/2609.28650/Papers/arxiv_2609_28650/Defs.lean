module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucy Martinez, Doron Zeilberger, "A parking
   function analog of the Schröder numbers", arXiv:2609.28650 (2026-09-23),
   https://arxiv.org/abs/2609.28650. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ParkingFunction.Outcome
public import PaperLib.Combinatorics.PermutationPattern.SchroderOrbit

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Perm

/-!
# Word Reduction, Pattern-Avoiding Parking Functions, and Bi-Suffixes (`arXiv:2609.28650`)

Foundational definitions and structural lemmas from Sections 1–2 of Lucy Martinez and Doron
Zeilberger, *A parking function analog of the Schröder numbers* (`arXiv:2609.28650`), built on
`PaperLib.Combinatorics.ParkingFunction.Outcome` and
`PaperLib.Combinatorics.PermutationPattern.SchroderOrbit`:

1. **Word reduction / standardization**: `wordRed` (1-indexed reduction of general sequences
   `Fin n → α`) and `redPerm` (computable reduced permutation on `Equiv.Perm (Fin n)` for
   injective words), with order-isomorphism, uniqueness, and self-reduction properties.
2. **Subwords, position deletion, and invariance**: `subword`, `deletePos`, `deleteLast`, the
   reduction characterization of `Equiv.Perm.ContainsPattern`, avoidance preservation under
   subword reduction, equality of parking tables under reduction, and prefix-preserving deletion
   and final-entry product factorization of parking tables.
3. **Pattern-avoiding parking counts and bi-suffixes**: `avPerm`, `pkFunctions`, `pkCount`
   (with its outcome-fiber product sum formula `pkCount_eq_sum_prod_parkingTable`), `biSuffix`,
   `biSuffix1`, `biSuffix2`, `biSuffixSet`, `biSuffixNext`, `biSuffixSet1`, and `biSuffixNext2`.
4. **Definition 2.4 erratum witness and Section 2 worked examples**: `biFactor` witnessing the
   literal `1 ≤ k ≤ j ≤ n` discrepancy against suffix-only bi-suffixes, alongside all Section 2
   worked examples (`23154`, `2354`/`1243`, `2471635`, and `2413`).

## Main declarations

* `Papers.arxiv_2609_28650.wordRed`, `one_le_wordRed`, `wordRed_le`, `wordRed_lt_iff`,
  `isOrderIsomorphic_wordRed`, `redPerm`, `isOrderIsomorphic_redPerm`, `redPerm_apply_add_one`,
  `eq_redPerm_of_isOrderIsomorphic`, `redPerm_self`.
* `Papers.arxiv_2609_28650.subword`, `deletePos`, `deleteLast`, `subword_injective`,
  `deletePos_injective`, `deleteLast_injective`, `containsPattern_iff_exists_redPerm_eq`,
  `avoidsPattern_redPerm_subword`, `parkingTable_redPerm_eq`, `parkingRunLength_wordRed_eq`,
  `parkingTable_redPerm_subword_of_prefix`, `parkingTable_redPerm_deleteLast`,
  `prod_parkingTable_eq_mul_redPerm_deleteLast`.
* `Papers.arxiv_2609_28650.avPerm`, `pkFunctions`, `pkCount`,
  `pkCount_eq_sum_prod_parkingTable`, `biSuffix`, `biSuffix1`, `biSuffix2`, `biSuffixSet`,
  `biSuffixNext`, `biSuffixSet1`, `biSuffixNext2`.
* `Papers.arxiv_2609_28650.biFactor`, `biFactor_perm132_erratum_witness`,
  `biFactor_perm3421_erratum_witness`, `example_23154`, `example_reduction_2354`, `perm2471635`,
  `example_suffix_2471635`, `perm2413`, `example_2413_avoids_123`.

## Source correspondence

Corresponds to Sections 1–2 of
`main.tex`:
* `\label{lem:numberofprefsforeachcar}`, `\label{ex: count from 23154}`:
  reuses `Combinatorics.parkingRunLength`, `Combinatorics.parkingTable`,
  `Combinatorics.card_filter_parkPerm?_eq_some`, `Combinatorics.perm23154`,
  `Combinatorics.parkingTable_perm23154`, `Combinatorics.prod_parkingTable_perm23154`,
  `Combinatorics.card_filter_parkPerm?_perm23154`, supplemented by `example_23154`.
* `\label{def:reduction of perm}`: `wordRed`, `redPerm`, and characterization lemmas.
* `\label{ex:reductionex1}` and continuing example on `2354`: `example_reduction_2354`.
* Pattern containment via reduction (lines 135–137): `containsPattern_iff_exists_redPerm_eq`.
* `\label{claim:reduavoid}`: `avoidsPattern_redPerm_subword`.
* `\label{lem:parkingtables}`: `parkingTable_redPerm_eq`, `parkingRunLength_wordRed_eq`.
* `\label{def:suffix}`, `\label{ex:suffix1}`: `biSuffix`, `biFactor`, `perm2471635`,
  `example_suffix_2471635`.
* Deletion-multiplication lemma (lines 163–168): `parkingTable_redPerm_subword_of_prefix`,
  `parkingTable_redPerm_deleteLast`, `prod_parkingTable_eq_mul_redPerm_deleteLast`.
* Bi-suffix sets $B_n^{(m)}(\Pi)$, $B_n^{(m+1)}(\Pi; (\tau, p'))$, and `2413` example
  (lines 175–204): `biSuffix1`, `biSuffix2`, `biSuffixSet`, `biSuffixNext`, `biSuffixSet1`,
  `biSuffixNext2`, `perm2413`, `example_2413_avoids_123`.
* $\Pk_n(\Pi)$ and $\pk_n(\Pi)$ (Section 4, lines 464–466): `avPerm`, `pkFunctions`, `pkCount`,
  `pkCount_eq_sum_prod_parkingTable`.

## Formalization Notes

Definition 2.4 writes $1 \le k \le j \le n$ with
$\tau = \pi_k \pi_{k+1} \cdots \pi_j$ and $p' = p_k p_{k+1} \cdots p_j$, which literally describes
all contiguous bi-factors rather than suffixes. Every subsequent definition ($B_n^{(m)}(\Pi)$,
$B_n^{(m+1)}(\Pi; (\tau, p'))$), example (`\label{ex:bisuffixlength1}`, `2413`, Table 1), and
lemma in the paper requires $j = n$ (true suffixes). Witnessed by `biFactor_perm132_erratum_witness`
and `biFactor_perm3421_erratum_witness`.
-/

@[expose] public section

namespace Papers.arxiv_2609_28650

open Combinatorics

/-! ### 1. Word reduction and standardization -/

section Reduction

/-- The 1-indexed reduction (standardization) `wordRed w : Fin n → ℕ` of a word `w : Fin n → α`,
replacing the `k`-th smallest distinct letter of `w` by `k` (1-indexed). -/
def wordRed {n : ℕ} {α : Type*} [LinearOrder α] (w : Fin n → α) (i : Fin n) : ℕ :=
  1 + ((Finset.univ.filter fun j : Fin n ↦ w j < w i).image w).card

/-- Definitional unfolding of `Papers.arxiv_2609_28650.wordRed`. -/
theorem wordRed_def {n : ℕ} {α : Type*} [LinearOrder α] (w : Fin n → α) (i : Fin n) :
    wordRed w i = 1 + ((Finset.univ.filter fun j : Fin n ↦ w j < w i).image w).card := rfl

/-- Every entry of `wordRed w` is at least `1`. -/
theorem one_le_wordRed {n : ℕ} {α : Type*} [LinearOrder α] (w : Fin n → α) (i : Fin n) :
    1 ≤ wordRed w i := by rw [wordRed_def]; exact Nat.le_add_right 1 _

/-- Every entry of `wordRed w` on length `n` is at most `n`. -/
theorem wordRed_le {n : ℕ} {α : Type*} [LinearOrder α] (w : Fin n → α) (i : Fin n) :
    wordRed w i ≤ n := by
  rw [wordRed_def]
  have hsub : (Finset.univ.filter fun j : Fin n ↦ w j < w i) ⊆ Finset.univ.erase i := fun j hj ↦
    Finset.mem_erase.mpr ⟨fun heq ↦ lt_irrefl (w i) (heq ▸ (Finset.mem_filter.mp hj).2),
      Finset.mem_univ j⟩
  have hcard : ((Finset.univ.filter fun j : Fin n ↦ w j < w i).image w).card ≤ n - 1 := by
    calc ((Finset.univ.filter fun j : Fin n ↦ w j < w i).image w).card
        ≤ (Finset.univ.filter fun j : Fin n ↦ w j < w i).card := Finset.card_image_le
      _ ≤ (Finset.univ.erase i).card := Finset.card_le_card hsub
      _ = n - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
  have hi : 0 < n := Nat.zero_lt_of_lt i.isLt
  omega

/-- Strict order on `wordRed w` coincides with strict order on `w`. -/
@[simp, grind =]
theorem wordRed_lt_iff {n : ℕ} {α : Type*} [LinearOrder α] (w : Fin n → α) (i j : Fin n) :
    wordRed w i < wordRed w j ↔ w i < w j := by
  have himp : ∀ a b : Fin n, w a < w b → wordRed w a < wordRed w b := fun a b hab ↦ by
    rw [wordRed_def, wordRed_def]
    refine Nat.add_lt_add_left (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)) 1
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨k, hk, rfl⟩
      exact Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr
        ⟨Finset.mem_univ k, (Finset.mem_filter.mp hk).2.trans hab⟩, rfl⟩
    · intro heq
      have hmem : w a ∈ (Finset.univ.filter fun k : Fin n ↦ w k < w b).image w :=
        Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, hab⟩, rfl⟩
      rw [← heq] at hmem
      rcases Finset.mem_image.mp hmem with ⟨k, hk, hka⟩
      exact lt_irrefl (w a) (hka ▸ (Finset.mem_filter.mp hk).2)
  refine ⟨fun hlt ↦ ?_, himp i j⟩
  rcases lt_trichotomy (w i) (w j) with h | heq | h
  · exact h
  · have hcong : wordRed w i = wordRed w j := by
      simp only [wordRed_def]; congr 2; ext y
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, heq]
    exact absurd hcong (ne_of_lt hlt)
  · exact absurd (himp j i h) (not_lt_of_gt hlt)

/-- `wordRed w` is order-isomorphic to `w`. -/
theorem isOrderIsomorphic_wordRed {n : ℕ} {α : Type*} [LinearOrder α] (w : Fin n → α) :
    IsOrderIsomorphic (wordRed w) w :=
  (isOrderIsomorphic_def (wordRed w) w).mpr (wordRed_lt_iff w)

/-- The computable reduced permutation `redPerm w hw : Equiv.Perm (Fin n)` of an injective word
`w : Fin n → α`. -/
def redPerm {n : ℕ} {α : Type*} [LinearOrder α] (w : Fin n → α) (hw : Function.Injective w) :
    Equiv.Perm (Fin n) :=
  if hn : 0 < n then (PatternPerm.ofTuple hn w hw).perm else 1

/-- Definitional unfolding of `Papers.arxiv_2609_28650.redPerm`. -/
theorem redPerm_def {n : ℕ} {α : Type*} [LinearOrder α] (w : Fin n → α)
    (hw : Function.Injective w) :
    redPerm w hw = if hn : 0 < n then (PatternPerm.ofTuple hn w hw).perm else 1 := rfl

/-- `redPerm w hw` is order-isomorphic to `w`. -/
theorem isOrderIsomorphic_redPerm {n : ℕ} {α : Type*} [LinearOrder α]
    (w : Fin n → α) (hw : Function.Injective w) : IsOrderIsomorphic (redPerm w hw) w := by
  by_cases hn : 0 < n
  · have hred : redPerm w hw = (PatternPerm.ofTuple hn w hw).perm :=
      (redPerm_def w hw).trans (dite_eq_left hn)
    rw [hred]
    exact PatternPerm.isOrderIsomorphic_ofTuple hn w hw
  · exact (isOrderIsomorphic_def _ _).mpr fun i ↦ absurd ((Nat.zero_le _).trans_lt i.isLt) hn

/-- The 1-indexed value `(redPerm w hw i).val + 1` equals `wordRed w i`. -/
theorem redPerm_apply_add_one {n : ℕ} {α : Type*} [LinearOrder α]
    (w : Fin n → α) (hw : Function.Injective w) (i : Fin n) :
    (redPerm w hw i).val + 1 = wordRed w i := by
  have hiso := isOrderIsomorphic_redPerm w hw
  have hIio : (Finset.Iio (redPerm w hw i)).card =
      (Finset.univ.filter fun j : Fin n ↦ redPerm w hw j < redPerm w hw i).card := by
    refine Finset.card_bij (fun v _ ↦ (redPerm w hw).symm v)
      (fun v hv ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by simpa using Finset.mem_Iio.mp hv⟩)
      (fun _ _ _ _ h ↦ (redPerm w hw).symm.injective h)
      (fun j hj ↦ ⟨redPerm w hw j, Finset.mem_Iio.mpr (Finset.mem_filter.mp hj).2,
        (redPerm w hw).symm_apply_apply j⟩)
  have hfilt : (Finset.univ.filter fun j : Fin n ↦ redPerm w hw j < redPerm w hw i) =
      Finset.univ.filter fun j : Fin n ↦ w j < w i := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (isOrderIsomorphic_def (redPerm w hw) w).mp hiso j i
  have hcard : (redPerm w hw i).val =
      ((Finset.univ.filter fun j : Fin n ↦ w j < w i).image w).card := by
    rw [← Fin.card_Iio (redPerm w hw i), hIio, hfilt, Finset.card_image_of_injective _ hw]
  rw [wordRed_def, ← hcard, add_comm]

/-- Any permutation on `Fin n` order-isomorphic to an injective word `w` equals `redPerm w hw`. -/
theorem eq_redPerm_of_isOrderIsomorphic {n : ℕ} {α : Type*} [LinearOrder α]
    {p : Equiv.Perm (Fin n)} {w : Fin n → α} (hw : Function.Injective w)
    (h : IsOrderIsomorphic p w) : p = redPerm w hw :=
  IsOrderIsomorphic.eq_of_isOrderIsomorphic_perm (h.trans (isOrderIsomorphic_redPerm w hw).symm)

/-- Standardizing an existing permutation `π : Equiv.Perm (Fin n)` returns `π`. -/
@[simp, grind =]
theorem redPerm_self {n : ℕ} (π : Equiv.Perm (Fin n)) : redPerm π π.injective = π :=
  (eq_redPerm_of_isOrderIsomorphic π.injective (IsOrderIsomorphic.refl π)).symm

end Reduction

/-! ### 2. Subwords, position deletion, pattern avoidance, and parking tables -/

section SubwordsAndDeletion

/-- The subword of `w : Fin n → α` selected by a strictly increasing embedding
`e : Fin k ↪o Fin n`. -/
def subword {k n : ℕ} {α : Type*} (w : Fin n → α) (e : Fin k ↪o Fin n) : Fin k → α := w ∘ e

/-- Definitional unfolding of `Papers.arxiv_2609_28650.subword`. -/
theorem subword_def {k n : ℕ} {α : Type*} (w : Fin n → α) (e : Fin k ↪o Fin n) :
    subword w e = w ∘ e := rfl

/-- Pointwise evaluation of `Papers.arxiv_2609_28650.subword`. -/
@[simp, grind =]
theorem subword_apply {k n : ℕ} {α : Type*} (w : Fin n → α) (e : Fin k ↪o Fin n) (i : Fin k) :
    subword w e i = w (e i) := rfl

/-- Delete the entry at position `idx : Fin (n + 1)` from `w : Fin (n + 1) → α`. -/
def deletePos {n : ℕ} {α : Type*} (w : Fin (n + 1) → α) (idx : Fin (n + 1)) : Fin n → α :=
  w ∘ idx.succAbove

/-- Definitional unfolding of `Papers.arxiv_2609_28650.deletePos`. -/
theorem deletePos_def {n : ℕ} {α : Type*} (w : Fin (n + 1) → α) (idx : Fin (n + 1)) :
    deletePos w idx = w ∘ idx.succAbove := rfl

/-- Pointwise evaluation of `Papers.arxiv_2609_28650.deletePos`. -/
@[simp, grind =]
theorem deletePos_apply {n : ℕ} {α : Type*} (w : Fin (n + 1) → α) (idx : Fin (n + 1))
    (i : Fin n) : deletePos w idx i = w (idx.succAbove i) := rfl

/-- Delete the final entry `Fin.last n` from `w : Fin (n + 1) → α`. -/
def deleteLast {n : ℕ} {α : Type*} (w : Fin (n + 1) → α) : Fin n → α := w ∘ Fin.castSucc

/-- Definitional unfolding of `Papers.arxiv_2609_28650.deleteLast`. -/
theorem deleteLast_def {n : ℕ} {α : Type*} (w : Fin (n + 1) → α) :
    deleteLast w = w ∘ Fin.castSucc := rfl

/-- Pointwise evaluation of `Papers.arxiv_2609_28650.deleteLast`. -/
@[simp, grind =]
theorem deleteLast_apply {n : ℕ} {α : Type*} (w : Fin (n + 1) → α) (i : Fin n) :
    deleteLast w i = w i.castSucc := rfl

/-- Deleting the final position `Fin.last n` coincides with `deleteLast`. -/
theorem deletePos_last {n : ℕ} {α : Type*} (w : Fin (n + 1) → α) :
    deletePos w (Fin.last n) = deleteLast w := by ext i; simp [Fin.succAbove_last]

/-- Every subword of an injective word is injective. -/
theorem subword_injective {k n : ℕ} {α : Type*} {w : Fin n → α} (hw : Function.Injective w)
    (e : Fin k ↪o Fin n) : Function.Injective (subword w e) := hw.comp e.injective

/-- Deleting any position from an injective word yields an injective word. -/
theorem deletePos_injective {n : ℕ} {α : Type*} {w : Fin (n + 1) → α}
    (hw : Function.Injective w) (idx : Fin (n + 1)) :
    Function.Injective (deletePos w idx) := hw.comp Fin.succAbove_right_injective

/-- Deleting the last position from an injective word yields an injective word. -/
theorem deleteLast_injective {n : ℕ} {α : Type*} {w : Fin (n + 1) → α}
    (hw : Function.Injective w) : Function.Injective (deleteLast w) :=
  hw.comp (Fin.castSucc_injective n)

/-- Equivalent definition of pattern containment in terms of subword reduction (`redPerm`). -/
theorem containsPattern_iff_exists_redPerm_eq {n : ℕ} (ω : Equiv.Perm (Fin n)) (σ : PatternPerm) :
    ω.ContainsPattern σ ↔
      ∃ e : Fin σ.size ↪o Fin n,
        redPerm (subword ω e) (ω.injective.comp e.injective) = σ.perm := by
  rw [Equiv.Perm.containsPattern_iff_exists_orderEmbedding]
  refine exists_congr fun e ↦ ⟨fun hiso ↦ ?_, fun heq ↦ ?_⟩
  · exact (eq_redPerm_of_isOrderIsomorphic (ω.injective.comp e.injective) hiso.symm).symm
  · exact heq ▸ (isOrderIsomorphic_redPerm (subword ω e) (ω.injective.comp e.injective)).symm

/-- Subword standardization preserves pattern avoidance: if `ω` avoids `σ`, then
`redPerm (subword ω e) _` also avoids `σ`. -/
theorem avoidsPattern_redPerm_subword {k n : ℕ} {ω : Equiv.Perm (Fin n)} {σ : PatternPerm}
    (hω : ω.AvoidsPattern σ) (e : Fin k ↪o Fin n) :
    (redPerm (subword ω e) (subword_injective ω.injective e)).AvoidsPattern σ := by
  rw [Equiv.Perm.avoidsPattern_iff] at hω ⊢
  intro hcont
  obtain ⟨f, hf⟩ := (Equiv.Perm.containsPattern_iff_exists_orderEmbedding _ _).mp hcont
  have hiso : IsOrderIsomorphic (fun i ↦ ω ((f.trans e) i)) σ.perm :=
    ((isOrderIsomorphic_redPerm (subword ω e) (subword_injective ω.injective e)).comp f).symm.trans
      hf
  exact hω ((Equiv.Perm.containsPattern_iff_exists_orderEmbedding ω σ).mpr ⟨f.trans e, hiso⟩)

/-- Deleting a position and reducing preserves pattern avoidance. -/
theorem avoidsPattern_redPerm_deletePos {n : ℕ} {ω : Equiv.Perm (Fin (n + 1))} {σ : PatternPerm}
    (hω : ω.AvoidsPattern σ) (idx : Fin (n + 1)) :
    (redPerm (deletePos ω idx) (deletePos_injective ω.injective idx)).AvoidsPattern σ :=
  avoidsPattern_redPerm_subword hω (Fin.succAboveOrderEmb idx)

/-- Deleting the final position and reducing preserves pattern avoidance. -/
theorem avoidsPattern_redPerm_deleteLast {n : ℕ} {ω : Equiv.Perm (Fin (n + 1))} {σ : PatternPerm}
    (hω : ω.AvoidsPattern σ) :
    (redPerm (deleteLast ω) (deleteLast_injective ω.injective)).AvoidsPattern σ :=
  avoidsPattern_redPerm_subword hω Fin.castSuccOrderEmb

/-- The parking table of `redPerm w hw` coincides with `parkingRunLength w` at every index. -/
theorem parkingTable_redPerm_eq {n : ℕ} {α : Type*} [LinearOrder α]
    (w : Fin n → α) (hw : Function.Injective w) (i : Fin n) :
    parkingTable (redPerm w hw) i = parkingRunLength w i :=
  parkingTable_eq_of_isOrderIsomorphic (redPerm w hw) w (isOrderIsomorphic_redPerm w hw) i

/-- The parking run-length of `wordRed w` coincides with `parkingRunLength w` at every index. -/
theorem parkingRunLength_wordRed_eq {n : ℕ} {α : Type*} [LinearOrder α]
    (w : Fin n → α) (i : Fin n) :
    parkingRunLength (wordRed w) i = parkingRunLength w i :=
  parkingRunLength_of_isOrderIsomorphic (isOrderIsomorphic_wordRed w) i

private theorem parkingRunLength_subword_of_prefix {m k n : ℕ} (hmk : m ≤ k) (hmn : m ≤ n)
    {α : Type*} [LinearOrder α] (w : Fin n → α) (e : Fin k ↪o Fin n)
    (he : ∀ t : Fin m, (e (t.castLE hmk)).val = t.val) (t : Fin m) :
    parkingRunLength (subword w e) (t.castLE hmk) = parkingRunLength w (t.castLE hmn) := by
  let i₁ : Fin k := t.castLE hmk
  let i₂ : Fin n := t.castLE hmn
  have he_eq : ∀ u : Fin m, e (u.castLE hmk) = u.castLE hmn := fun u ↦ Fin.ext (he u)
  have hval_pt : subword w e i₁ = w i₂ := by simp [i₁, i₂, he_eq t]
  have hchar := (parkingRunLength_eq_iff w i₂ (parkingRunLength w i₂)).mp rfl
  refine (parkingRunLength_eq_iff (subword w e) i₁ (parkingRunLength w i₂)).mpr
    ⟨hchar.1, hchar.2.1, fun j₁ hlo hhi ↦ ?_, fun hlt ↦ ?_⟩
  · have hj₁m : j₁.val < m := lt_of_le_of_lt hhi t.isLt
    let u : Fin m := ⟨j₁.val, hj₁m⟩
    have hj₁_eq : j₁ = u.castLE hmk := Fin.ext rfl
    rw [hj₁_eq, subword_apply, he_eq u, hval_pt]
    exact hchar.2.2.1 (u.castLE hmn) hlo hhi
  · have hj₁m : t.val - parkingRunLength w i₂ < m := lt_of_le_of_lt (Nat.sub_le _ _) t.isLt
    let u : Fin m := ⟨t.val - parkingRunLength w i₂, hj₁m⟩
    have hidx₁ : (⟨i₁.val - parkingRunLength w i₂, by omega⟩ : Fin k) = u.castLE hmk :=
      Fin.ext rfl
    have hidx₂ : (⟨i₂.val - parkingRunLength w i₂, by omega⟩ : Fin n) = u.castLE hmn :=
      Fin.ext rfl
    rw [hval_pt, hidx₁, subword_apply, he_eq u, ← hidx₂]
    exact hchar.2.2.2 hlt

/-- Prefix-preserving subword reduction preserves the parking table on the fixed prefix. -/
theorem parkingTable_redPerm_subword_of_prefix {m k n : ℕ} (hmk : m ≤ k) (hmn : m ≤ n)
    (π : Equiv.Perm (Fin n)) (e : Fin k ↪o Fin n)
    (he : ∀ t : Fin m, (e (t.castLE hmk)).val = t.val) (t : Fin m) :
    parkingTable (redPerm (subword π e) (subword_injective π.injective e)) (t.castLE hmk) =
      parkingTable π (t.castLE hmn) := by
  rw [parkingTable_redPerm_eq, parkingTable_def]
  exact parkingRunLength_subword_of_prefix hmk hmn π e he t

/-- Deleting the final entry preserves the parking table at all remaining indices. -/
theorem parkingTable_redPerm_deleteLast {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) (i : Fin n) :
    parkingTable (redPerm (deleteLast π) (deleteLast_injective π.injective)) i =
      parkingTable π i.castSucc :=
  parkingTable_redPerm_subword_of_prefix le_rfl (Nat.le_succ n) π Fin.castSuccOrderEmb
    (fun _ ↦ rfl) i

/-- Factoring the parking-table product by removing the last entry. -/
theorem prod_parkingTable_eq_mul_redPerm_deleteLast {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) :
    ∏ i : Fin (n + 1), parkingTable π i =
      parkingTable π (Fin.last n) *
        ∏ i : Fin n,
          parkingTable (redPerm (deleteLast π) (deleteLast_injective π.injective)) i := by
  rw [Fin.prod_univ_castSucc, mul_comm]
  congr 1; exact Finset.prod_congr rfl fun i _ ↦ (parkingTable_redPerm_deleteLast π i).symm

/-- Outcome-fiber count version of `prod_parkingTable_eq_mul_redPerm_deleteLast`. -/
theorem card_filter_parkPerm?_eq_mul_redPerm_deleteLast {n : ℕ}
    (π : Equiv.Perm (Fin (n + 1))) :
    (Finset.univ.filter fun x : Fin (n + 1) → Fin (n + 1) ↦ parkPerm? x = some π).card =
      parkingTable π (Fin.last n) *
        (Finset.univ.filter fun y : Fin n → Fin n ↦
          parkPerm? y =
            some (redPerm (deleteLast π) (deleteLast_injective π.injective))).card := by
  rw [card_filter_parkPerm?_eq_some, card_filter_parkPerm?_eq_some]
  exact prod_parkingTable_eq_mul_redPerm_deleteLast π

end SubwordsAndDeletion

/-! ### 3. Avoiding permutation sets, parking counts, and bi-suffixes -/

section AvoidingAndBiSuffix

/-- The finset `Av_n(P)` of permutations in `Equiv.Perm (Fin n)` avoiding every pattern in `P`. -/
def avPerm (n : ℕ) (P : Finset PatternPerm) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ ∀ σ ∈ P, π.AvoidsPattern σ

/-- Definitional unfolding of `Papers.arxiv_2609_28650.avPerm`. -/
theorem avPerm_def (n : ℕ) (P : Finset PatternPerm) :
    avPerm n P = Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ ∀ σ ∈ P, π.AvoidsPattern σ := rfl

/-- Membership characterization for `Papers.arxiv_2609_28650.avPerm`. -/
theorem mem_avPerm {n : ℕ} {P : Finset PatternPerm} {π : Equiv.Perm (Fin n)} :
    π ∈ avPerm n P ↔ ∀ σ ∈ P, π.AvoidsPattern σ := by simp [avPerm_def]

/-- With an empty pattern set, every permutation of `Fin n` is avoiding. -/
@[simp, grind =]
theorem avPerm_empty (n : ℕ) : avPerm n ∅ = Finset.univ := by ext π; simp [mem_avPerm]

/-- Membership in `avPerm n {σ}` coincides with `Equiv.Perm.AvoidsPattern σ`. -/
theorem mem_avPerm_singleton {n : ℕ} {σ : PatternPerm} {π : Equiv.Perm (Fin n)} :
    π ∈ avPerm n {σ} ↔ π.AvoidsPattern σ := by simp [mem_avPerm]

/-- Membership in `avPerm n {σ, τ}` coincides with avoiding both `σ` and `τ`. -/
theorem mem_avPerm_pair {n : ℕ} {σ τ : PatternPerm} {π : Equiv.Perm (Fin n)} :
    π ∈ avPerm n {σ, τ} ↔ π.AvoidsPattern σ ∧ π.AvoidsPattern τ := by simp [mem_avPerm]

/-- Subword reduction preserves membership in `avPerm`. -/
theorem redPerm_subword_mem_avPerm {k n : ℕ} {P : Finset PatternPerm} {π : Equiv.Perm (Fin n)}
    (hπ : π ∈ avPerm n P) (e : Fin k ↪o Fin n) :
    redPerm (subword π e) (subword_injective π.injective e) ∈ avPerm k P :=
  mem_avPerm.mpr fun σ hσ ↦ avoidsPattern_redPerm_subword (mem_avPerm.mp hπ σ hσ) e

/-- Position deletion followed by reduction preserves membership in `avPerm`. -/
theorem redPerm_deletePos_mem_avPerm {n : ℕ} {P : Finset PatternPerm}
    {π : Equiv.Perm (Fin (n + 1))} (hπ : π ∈ avPerm (n + 1) P) (idx : Fin (n + 1)) :
    redPerm (deletePos π idx) (deletePos_injective π.injective idx) ∈ avPerm n P :=
  redPerm_subword_mem_avPerm hπ (Fin.succAboveOrderEmb idx)

/-- Deleting the final entry and reducing preserves membership in `avPerm`. -/
theorem redPerm_deleteLast_mem_avPerm {n : ℕ} {P : Finset PatternPerm}
    {π : Equiv.Perm (Fin (n + 1))} (hπ : π ∈ avPerm (n + 1) P) :
    redPerm (deleteLast π) (deleteLast_injective π.injective) ∈ avPerm n P :=
  redPerm_subword_mem_avPerm hπ Fin.castSuccOrderEmb

/-- The finset `Pk_n(P)` of parking functions of length `n` whose parking permutation avoids
every pattern in `P`. -/
def pkFunctions (n : ℕ) (P : Finset PatternPerm) : Finset (Fin n → Fin n) :=
  Finset.univ.filter fun x ↦
    if h : IsParkingFunction x then parkingPerm x h ∈ avPerm n P else False

/-- Definitional unfolding of `Papers.arxiv_2609_28650.pkFunctions`. -/
theorem pkFunctions_def (n : ℕ) (P : Finset PatternPerm) :
    pkFunctions n P =
      Finset.univ.filter fun x ↦
        if h : IsParkingFunction x then parkingPerm x h ∈ avPerm n P else False := rfl

/-- Membership characterization of `pkFunctions n P` via `IsParkingFunction` and `parkingPerm`. -/
theorem mem_pkFunctions {n : ℕ} {P : Finset PatternPerm} {x : Fin n → Fin n} :
    x ∈ pkFunctions n P ↔ ∃ hx : IsParkingFunction x, parkingPerm x hx ∈ avPerm n P := by
  rw [pkFunctions_def, Finset.mem_filter]
  refine ⟨fun ⟨_, hx⟩ ↦ ?_, fun ⟨hx, hmem⟩ ↦ ⟨Finset.mem_univ x, by simpa [hx] using hmem⟩⟩
  by_cases h : IsParkingFunction x
  · exact ⟨h, by simpa [h] using hx⟩
  · simp [h] at hx

/-- Membership characterization of `pkFunctions n P` via `parkPerm?`. -/
theorem mem_pkFunctions_iff_parkPerm? {n : ℕ} {P : Finset PatternPerm}
    {x : Fin n → Fin n} :
    x ∈ pkFunctions n P ↔ ∃ π ∈ avPerm n P, parkPerm? x = some π := by
  rw [mem_pkFunctions]
  refine ⟨fun ⟨hx, hmem⟩ ↦ ⟨parkingPerm x hx, hmem, parkPerm?_eq_some_parkingPerm hx⟩, ?_⟩
  rintro ⟨π, hmem, hout⟩
  obtain ⟨hx, rfl⟩ := parkPerm?_eq_some_iff_parkingPerm.mp hout
  exact ⟨hx, hmem⟩

/-- The number `pk_n(P) = |Pk_n(P)|` of parking functions of length `n` whose parking permutation
avoids every pattern in `P`. -/
def pkCount (n : ℕ) (P : Finset PatternPerm) : ℕ := (pkFunctions n P).card

/-- Definitional unfolding of `Papers.arxiv_2609_28650.pkCount`. -/
theorem pkCount_def (n : ℕ) (P : Finset PatternPerm) : pkCount n P = (pkFunctions n P).card := rfl

/-- Outcome-fiber sum formula for `pkCount`: `pk_n(P) = ∑ π ∈ Av_n(P), ∏ i, p_i(π)`. -/
theorem pkCount_eq_sum_prod_parkingTable (n : ℕ) (P : Finset PatternPerm) :
    pkCount n P = ∑ π ∈ avPerm n P, ∏ i : Fin n, parkingTable π i := by
  classical
  rw [pkCount_def]
  have hbi : pkFunctions n P =
      (avPerm n P).biUnion fun π ↦
        Finset.univ.filter fun x : Fin n → Fin n ↦ parkPerm? x = some π := by
    ext x
    simp only [mem_pkFunctions_iff_parkPerm?, Finset.mem_biUnion, Finset.mem_filter,
      Finset.mem_univ, true_and]
  rw [hbi, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun π _ ↦ card_filter_parkPerm?_eq_some π
  · intro π₁ _ π₂ _ hne
    exact Finset.disjoint_left.mpr fun x h₁ h₂ ↦
      hne (Option.some.inj ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2))

/-- For `n = 0`, `pkCount 0 P = 1` for every pattern collection `P`. -/
@[simp, grind =]
theorem pkCount_zero (P : Finset PatternPerm) : pkCount 0 P = 1 := by
  rw [pkCount_eq_sum_prod_parkingTable]
  have hav : avPerm 0 P = {1} := by
    ext π
    simp only [mem_avPerm, Finset.mem_singleton, Subsingleton.elim π 1, iff_true]
    intro σ _; exact Equiv.Perm.avoidsPattern_zero 1 σ
  rw [hav, Finset.sum_singleton, Fin.prod_univ_zero]

/-- Every parking table entry `parkingTable π idx` is bounded above by `(π idx).val + 1`. -/
theorem parkingTable_le_val_add_one {n : ℕ} (π : Equiv.Perm (Fin n)) (idx : Fin n) :
    parkingTable π idx ≤ (π idx).val + 1 := by
  let r := parkingTable π idx
  have hr_le : r ≤ idx.val + 1 := parkingTable_le π idx
  let S : Finset ℕ := Finset.Icc (idx.val + 1 - r) idx.val
  have hS_card : S.card = r := by simp only [S, Nat.card_Icc]; omega
  have himg_sub : (S.attach.image fun j ↦ π ⟨j.1, by
      have hj := Finset.mem_Icc.mp j.2; omega⟩) ⊆ Finset.Iic (π idx) := by
    intro v hv; rcases Finset.mem_image.mp hv with ⟨⟨j, hj⟩, _, rfl⟩
    have hj_icc := Finset.mem_Icc.mp hj
    exact Finset.mem_Iic.mpr (le_of_le_parkingRunLength (w := π) le_rfl hj_icc.1 hj_icc.2)
  have himg_card : (S.attach.image fun j ↦ π ⟨j.1, by
      have hj := Finset.mem_Icc.mp j.2; omega⟩).card = S.card := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_attach
    · intro ⟨a, _⟩ ⟨b, _⟩ hab; exact Subtype.ext (congrArg Fin.val (π.injective hab))
  calc r = S.card := hS_card.symm
    _ = _ := himg_card.symm
    _ ≤ (Finset.Iic (π idx)).card := Finset.card_le_card himg_sub
    _ = (π idx).val + 1 := by rw [Fin.card_Iic]

/-- The length-`m` bi-suffix of `π : Equiv.Perm (Fin n)` (for `m ≤ n`), returning the 1-indexed
last `m` entries of `π` paired with the last `m` entries of `parkingTable π`. -/
def biSuffix {n : ℕ} (π : Equiv.Perm (Fin n)) (m : ℕ) (hm : m ≤ n) :
    (Fin m → ℕ) × (Fin m → ℕ) :=
  (fun k : Fin m ↦ (π ⟨n - m + k.val, by omega⟩).val + 1,
   fun k : Fin m ↦ parkingTable π ⟨n - m + k.val, by omega⟩)

/-- Definitional unfolding of `Papers.arxiv_2609_28650.biSuffix`. -/
theorem biSuffix_def {n : ℕ} (π : Equiv.Perm (Fin n)) (m : ℕ) (hm : m ≤ n) :
    biSuffix π m hm =
      (fun k : Fin m ↦ (π ⟨n - m + k.val, by omega⟩).val + 1,
       fun k : Fin m ↦ parkingTable π ⟨n - m + k.val, by omega⟩) := rfl

/-- First (permutation) component of `biSuffix`. -/
@[simp, grind =]
theorem biSuffix_fst {n : ℕ} (π : Equiv.Perm (Fin n)) (m : ℕ) (hm : m ≤ n) (k : Fin m) :
    (biSuffix π m hm).1 k = (π ⟨n - m + k.val, by omega⟩).val + 1 := rfl

/-- Second (parking table) component of `biSuffix`. -/
@[simp, grind =]
theorem biSuffix_snd {n : ℕ} (π : Equiv.Perm (Fin n)) (m : ℕ) (hm : m ≤ n) (k : Fin m) :
    (biSuffix π m hm).2 k = parkingTable π ⟨n - m + k.val, by omega⟩ := rfl

/-- The length-1 bi-suffix `(π_n, p_n)` as a pair `(i, r) : ℕ × ℕ` when `0 < n`. -/
def biSuffix1 {n : ℕ} (hn : 0 < n) (π : Equiv.Perm (Fin n)) : ℕ × ℕ :=
  ((π ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩).val + 1,
   parkingTable π ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)

/-- Definitional unfolding of `Papers.arxiv_2609_28650.biSuffix1`. -/
theorem biSuffix1_def {n : ℕ} (hn : 0 < n) (π : Equiv.Perm (Fin n)) :
    biSuffix1 hn π =
      ((π ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩).val + 1,
       parkingTable π ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) := rfl

/-- Connection between `biSuffix1` and `biSuffix` of length `1`. -/
theorem biSuffix1_eq_biSuffix {n : ℕ} (hn : 0 < n) (π : Equiv.Perm (Fin n)) :
    biSuffix1 hn π = ((biSuffix π 1 hn).1 0, (biSuffix π 1 hn).2 0) := by simp [biSuffix1_def]

/-- Evaluation of `biSuffix1` on `Fin (m + 1)` at `Fin.last m`. -/
theorem biSuffix1_succ {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) :
    biSuffix1 (Nat.succ_pos m) π = ((π (Fin.last m)).val + 1, parkingTable π (Fin.last m)) := rfl

/-- Bounds on the entries of `biSuffix1`: `1 ≤ r ≤ i ≤ n`. -/
theorem biSuffix1_bounds {n : ℕ} (hn : 0 < n) (π : Equiv.Perm (Fin n)) :
    1 ≤ (biSuffix1 hn π).2 ∧ (biSuffix1 hn π).2 ≤ (biSuffix1 hn π).1 ∧
      (biSuffix1 hn π).1 ≤ n := by
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  refine ⟨one_le_parkingTable π last, parkingTable_le_val_add_one π last, ?_⟩
  have hlt := (π last).isLt; change (π last).val + 1 ≤ n; omega

/-- The length-2 bi-suffix `((π_{n-1}, π_n), (p_{n-1}, p_n))` as a nested pair
`((j, i), (s, r)) : (ℕ × ℕ) × (ℕ × ℕ)` when `1 < n`. -/
def biSuffix2 {n : ℕ} (hn : 1 < n) (π : Equiv.Perm (Fin n)) : (ℕ × ℕ) × (ℕ × ℕ) :=
  (((π ⟨n - 2, by omega⟩).val + 1, (π ⟨n - 1, by omega⟩).val + 1),
   (parkingTable π ⟨n - 2, by omega⟩, parkingTable π ⟨n - 1, by omega⟩))

/-- Definitional unfolding of `Papers.arxiv_2609_28650.biSuffix2`. -/
theorem biSuffix2_def {n : ℕ} (hn : 1 < n) (π : Equiv.Perm (Fin n)) :
    biSuffix2 hn π =
      (((π ⟨n - 2, by omega⟩).val + 1, (π ⟨n - 1, by omega⟩).val + 1),
       (parkingTable π ⟨n - 2, by omega⟩, parkingTable π ⟨n - 1, by omega⟩)) := rfl

/-- Connection between `biSuffix2` and `biSuffix` of length `2`. -/
theorem biSuffix2_eq_biSuffix {n : ℕ} (hn : 1 < n) (π : Equiv.Perm (Fin n)) :
    biSuffix2 hn π =
      (((biSuffix π 2 hn).1 0, (biSuffix π 2 hn).1 1),
       ((biSuffix π 2 hn).2 0, (biSuffix π 2 hn).2 1)) := by
  have hidx1 : (⟨n - 1, by omega⟩ : Fin n) = ⟨n - 2 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
  simp only [biSuffix2_def, biSuffix_fst, biSuffix_snd, Fin.val_zero, add_zero, Fin.val_one, hidx1]

/-- The last entries `(i, r)` of `biSuffix2` agree with `biSuffix1`. -/
theorem biSuffix2_right_eq_biSuffix1 {n : ℕ} (hn : 1 < n) (π : Equiv.Perm (Fin n)) :
    ((biSuffix2 hn π).1.2, (biSuffix2 hn π).2.2) = biSuffix1 (Nat.zero_lt_of_lt hn) π := rfl

/-- The finset `B_n^{(m)}(P)` of all length-`m` bi-suffixes arising from `Av_n(P)`. -/
def biSuffixSet (n m : ℕ) (P : Finset PatternPerm) : Finset ((Fin m → ℕ) × (Fin m → ℕ)) :=
  if hm : m ≤ n then (avPerm n P).image (fun π ↦ biSuffix π m hm) else ∅

/-- Definitional unfolding of `Papers.arxiv_2609_28650.biSuffixSet`. -/
theorem biSuffixSet_def (n m : ℕ) (P : Finset PatternPerm) :
    biSuffixSet n m P =
      if hm : m ≤ n then (avPerm n P).image (fun π ↦ biSuffix π m hm) else ∅ := rfl

/-- Membership characterization for `biSuffixSet n m P`. -/
theorem mem_biSuffixSet {n m : ℕ} {P : Finset PatternPerm}
    {tp : (Fin m → ℕ) × (Fin m → ℕ)} :
    tp ∈ biSuffixSet n m P ↔ ∃ hm : m ≤ n, ∃ π ∈ avPerm n P, biSuffix π m hm = tp := by
  rw [biSuffixSet_def]; split_ifs with hm
  · simp only [Finset.mem_image]
    exact ⟨fun ⟨π, hπ, h⟩ ↦ ⟨hm, π, hπ, h⟩, fun ⟨_, π, hπ, h⟩ ↦ ⟨π, hπ, h⟩⟩
  · simp only [Finset.notMem_empty, false_iff, not_exists]; exact fun h ↦ absurd h hm

/-- Membership characterization for `biSuffixSet n m P` when `m ≤ n`. -/
theorem mem_biSuffixSet_of_le {n m : ℕ} (hm : m ≤ n) {P : Finset PatternPerm}
    {tp : (Fin m → ℕ) × (Fin m → ℕ)} :
    tp ∈ biSuffixSet n m P ↔ ∃ π ∈ avPerm n P, biSuffix π m hm = tp := by
  rw [mem_biSuffixSet]
  exact ⟨fun ⟨_, π, hπ, h⟩ ↦ ⟨π, hπ, h⟩, fun ⟨π, hπ, h⟩ ↦ ⟨hm, π, hπ, h⟩⟩

/-- The extension finset `B_n^{(m+1)}(P; (τ, p'))` of length-`(m + 1)` bi-suffixes in
`B_n^{(m+1)}(P)` whose trailing `m` entries agree with `tp = (τ, p')`. -/
def biSuffixNext (n m : ℕ) (P : Finset PatternPerm) (tp : (Fin m → ℕ) × (Fin m → ℕ)) :
    Finset ((Fin (m + 1) → ℕ) × (Fin (m + 1) → ℕ)) :=
  (biSuffixSet n (m + 1) P).filter fun mq ↦
    (fun k : Fin m ↦ mq.1 k.succ) = tp.1 ∧ (fun k : Fin m ↦ mq.2 k.succ) = tp.2

/-- Definitional unfolding of `Papers.arxiv_2609_28650.biSuffixNext`. -/
theorem biSuffixNext_def (n m : ℕ) (P : Finset PatternPerm) (tp : (Fin m → ℕ) × (Fin m → ℕ)) :
    biSuffixNext n m P tp =
      (biSuffixSet n (m + 1) P).filter fun mq ↦
        (fun k : Fin m ↦ mq.1 k.succ) = tp.1 ∧ (fun k : Fin m ↦ mq.2 k.succ) = tp.2 := rfl

/-- Membership characterization for `biSuffixNext n m P tp`. -/
theorem mem_biSuffixNext {n m : ℕ} {P : Finset PatternPerm}
    {tp : (Fin m → ℕ) × (Fin m → ℕ)} {mq : (Fin (m + 1) → ℕ) × (Fin (m + 1) → ℕ)} :
    mq ∈ biSuffixNext n m P tp ↔
      mq ∈ biSuffixSet n (m + 1) P ∧
        (fun k : Fin m ↦ mq.1 k.succ) = tp.1 ∧ (fun k : Fin m ↦ mq.2 k.succ) = tp.2 := by
  rw [biSuffixNext_def, Finset.mem_filter]

/-- Every element of `biSuffixNext n m P tp` restricts to `tp ∈ biSuffixSet n m P`. -/
theorem mem_biSuffixSet_of_mem_biSuffixNext {n m : ℕ} {P : Finset PatternPerm}
    {tp : (Fin m → ℕ) × (Fin m → ℕ)} {mq : (Fin (m + 1) → ℕ) × (Fin (m + 1) → ℕ)}
    (h : mq ∈ biSuffixNext n m P tp) : tp ∈ biSuffixSet n m P := by
  obtain ⟨hmq, h1, h2⟩ := mem_biSuffixNext.mp h
  obtain ⟨hm1, π, hπ, hbi⟩ := mem_biSuffixSet.mp hmq
  refine (mem_biSuffixSet_of_le (Nat.le_of_succ_le hm1)).mpr ⟨π, hπ, ?_⟩
  ext k
  · have hk := congrFun h1 k; rw [← hbi] at hk
    simpa [biSuffix_fst, show n - (m + 1) + (k.val + 1) = n - m + k.val by omega] using hk
  · have hk := congrFun h2 k; rw [← hbi] at hk
    simpa [biSuffix_snd, show n - (m + 1) + (k.val + 1) = n - m + k.val by omega] using hk

/-- The finset `B_n^{(1)}(P)` of length-1 bi-suffix pairs `(i, r) : ℕ × ℕ`. -/
def biSuffixSet1 (n : ℕ) (P : Finset PatternPerm) : Finset (ℕ × ℕ) :=
  if hn : 0 < n then (avPerm n P).image (biSuffix1 hn) else ∅

/-- Definitional unfolding of `Papers.arxiv_2609_28650.biSuffixSet1`. -/
theorem biSuffixSet1_def (n : ℕ) (P : Finset PatternPerm) :
    biSuffixSet1 n P = if hn : 0 < n then (avPerm n P).image (biSuffix1 hn) else ∅ := rfl

/-- Membership characterization for `biSuffixSet1 n P`. -/
theorem mem_biSuffixSet1 {n : ℕ} {P : Finset PatternPerm} {ir : ℕ × ℕ} :
    ir ∈ biSuffixSet1 n P ↔ ∃ hn : 0 < n, ∃ π ∈ avPerm n P, biSuffix1 hn π = ir := by
  rw [biSuffixSet1_def]; split_ifs with hn
  · simp only [Finset.mem_image]
    exact ⟨fun ⟨π, hπ, h⟩ ↦ ⟨hn, π, hπ, h⟩, fun ⟨_, π, hπ, h⟩ ↦ ⟨π, hπ, h⟩⟩
  · simp only [Finset.notMem_empty, false_iff, not_exists]; exact fun h ↦ absurd h hn

/-- The finset `B_n^{(2)}(P; (i, r))` of length-2 bi-suffix pairs `((j, i), (s, r))` extending
`(i, r)`. -/
def biSuffixNext2 (n : ℕ) (P : Finset PatternPerm) (ir : ℕ × ℕ) :
    Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  if hn : 1 < n then
    ((avPerm n P).image (biSuffix2 hn)).filter fun jsir ↦ (jsir.1.2, jsir.2.2) = ir
  else ∅

/-- Definitional unfolding of `Papers.arxiv_2609_28650.biSuffixNext2`. -/
theorem biSuffixNext2_def (n : ℕ) (P : Finset PatternPerm) (ir : ℕ × ℕ) :
    biSuffixNext2 n P ir =
      if hn : 1 < n then
        ((avPerm n P).image (biSuffix2 hn)).filter fun jsir ↦ (jsir.1.2, jsir.2.2) = ir
      else ∅ := rfl

/-- Membership characterization for `biSuffixNext2 n P ir`. -/
theorem mem_biSuffixNext2 {n : ℕ} {P : Finset PatternPerm} {ir : ℕ × ℕ}
    {jsir : (ℕ × ℕ) × (ℕ × ℕ)} :
    jsir ∈ biSuffixNext2 n P ir ↔
      ∃ hn : 1 < n, ∃ π ∈ avPerm n P, biSuffix2 hn π = jsir ∧ (jsir.1.2, jsir.2.2) = ir := by
  rw [biSuffixNext2_def]; split_ifs with hn
  · simp only [Finset.mem_filter, Finset.mem_image]
    exact ⟨fun ⟨⟨π, hπ, h2⟩, hir⟩ ↦ ⟨hn, π, hπ, h2, hir⟩,
      fun ⟨_, π, hπ, h2, hir⟩ ↦ ⟨⟨π, hπ, h2⟩, hir⟩⟩
  · simp only [Finset.notMem_empty, false_iff, not_exists]; exact fun h ↦ absurd h hn

/-- If `((j, i'), (s, r')) ∈ biSuffixNext2 n P (i, r)`, then `(i', r') = (i, r) ∈ biSuffixSet1 n P`.
-/
theorem mem_biSuffixSet1_of_mem_biSuffixNext2 {n : ℕ} {P : Finset PatternPerm} {ir : ℕ × ℕ}
    {jsir : (ℕ × ℕ) × (ℕ × ℕ)} (h : jsir ∈ biSuffixNext2 n P ir) :
    ir ∈ biSuffixSet1 n P := by
  obtain ⟨hn, π, hπ, h2, hir⟩ := mem_biSuffixNext2.mp h
  refine mem_biSuffixSet1.mpr ⟨Nat.zero_lt_of_lt hn, π, hπ, ?_⟩
  rw [← biSuffix2_right_eq_biSuffix1 hn π, h2, hir]

end AvoidingAndBiSuffix

/-! ### 4. Definition 2.4 erratum witness and Section 2 worked examples -/

section ErratumAndExamples

/-- Contiguous bi-factor `((π_k, ..., π_j), (p_k, ..., p_j))` for 1-indexed bounds
`1 ≤ k ≤ j ≤ n`. -/
def biFactor {n : ℕ} (π : Equiv.Perm (Fin n)) (k j : ℕ)
    (hk : 1 ≤ k) (hkj : k ≤ j) (hj : j ≤ n) :
    (Fin (j - k + 1) → ℕ) × (Fin (j - k + 1) → ℕ) :=
  (fun t : Fin (j - k + 1) ↦ (π ⟨k - 1 + t.val, by omega⟩).val + 1,
   fun t : Fin (j - k + 1) ↦ parkingTable π ⟨k - 1 + t.val, by omega⟩)

/-- Definitional unfolding of `Papers.arxiv_2609_28650.biFactor`. -/
theorem biFactor_def {n : ℕ} (π : Equiv.Perm (Fin n)) (k j : ℕ)
    (hk : 1 ≤ k) (hkj : k ≤ j) (hj : j ≤ n) :
    biFactor π k j hk hkj hj =
      (fun t : Fin (j - k + 1) ↦ (π ⟨k - 1 + t.val, by omega⟩).val + 1,
       fun t : Fin (j - k + 1) ↦ parkingTable π ⟨k - 1 + t.val, by omega⟩) := rfl

/-- When `j = n`, `biFactor` coincides with `biSuffix`. -/
theorem biFactor_right_eq_biSuffix {n k : ℕ} (π : Equiv.Perm (Fin n))
    (hk : 1 ≤ k) (hkn : k ≤ n) :
    biFactor π k n hk hkn le_rfl = biSuffix π (n - k + 1) (by omega) := by
  ext t
  · simp only [biFactor_def, biSuffix_fst]
    exact congrArg (fun idx ↦ (π idx).val + 1) (Fin.ext (by dsimp; omega))
  · simp only [biFactor_def, biSuffix_snd]
    exact congrArg (parkingTable π) (Fin.ext (by dsimp; omega))

/-- Erratum witness for `n = 3`: `132 ∈ Av_3(123)` has interior length-1 bi-factor `(3, 2)` at
`k = j = 2`, whereas `(3, 2) ∉ B_3^{(1)}(123)`. -/
theorem biFactor_perm132_erratum_witness :
    (PatternPerm.perm132.perm : Equiv.Perm (Fin 3)) ∈ avPerm 3 {PatternPerm.perm123} ∧
      ((biFactor (PatternPerm.perm132.perm : Equiv.Perm (Fin 3))
          2 2 (by decide) (by decide) (by decide)).1 0,
       (biFactor (PatternPerm.perm132.perm : Equiv.Perm (Fin 3))
          2 2 (by decide) (by decide) (by decide)).2 0) = (3, 2) ∧
      (3, 2) ∉ biSuffixSet1 3 {PatternPerm.perm123} := by
  refine ⟨mem_avPerm.mpr fun σ hσ ↦ ?_, by decide, fun hmem ↦ ?_⟩
  · rw [Finset.mem_singleton.mp hσ]
    refine (Equiv.Perm.avoidsPattern_perm123_iff _).mpr fun i j k hij hjk ↦ ?_
    revert hij hjk
    fin_cases i <;> fin_cases j <;> fin_cases k <;> decide
  · obtain ⟨_, π, _, hbi⟩ := mem_biSuffixSet1.mp hmem
    have hpi2 : π 2 = 2 := Fin.ext (by
      have h := congrArg Prod.fst hbi; change (π ⟨3 - 1, by decide⟩).val + 1 = 3 at h
      have hidx : (⟨3 - 1, by decide⟩ : Fin 3) = 2 := rfl
      rw [hidx] at h; omega)
    have hp2 : parkingTable π 2 = 2 := by
      have h := congrArg Prod.snd hbi; exact h
    have hp2_eq : parkingTable π 2 = (2 : Fin 3).val + 1 := by
      rw [parkingTable_def]
      refine parkingRunLength_eq_succ_of_forall_le fun j _ ↦ ?_
      rw [hpi2]; exact Nat.lt_succ_iff.mp (π j).isLt
    change parkingTable π 2 = 3 at hp2_eq; omega

/-- Erratum witness for `n = 4`: `3421 ∈ Av_4(123)` has interior length-2 bi-factor
`((4, 2), (2, 1))` at `k = 2, j = 3`, whereas `((4, 2), (2, 1)) ∉ B_4^{(2)}(123; (2, 1))`. -/
theorem biFactor_perm3421_erratum_witness :
    (PatternPerm.perm3421.perm : Equiv.Perm (Fin 4)) ∈ avPerm 4 {PatternPerm.perm123} ∧
      let bf := biFactor (PatternPerm.perm3421.perm : Equiv.Perm (Fin 4))
        2 3 (by decide) (by decide) (by decide)
      ((bf.1 0, bf.1 1), (bf.2 0, bf.2 1)) = ((4, 2), (2, 1)) ∧
      ((4, 2), (2, 1)) ∉ biSuffixNext2 4 {PatternPerm.perm123} (2, 1) := by
  refine ⟨mem_avPerm.mpr fun σ hσ ↦ ?_, by decide, fun hmem ↦ ?_⟩
  · rw [Finset.mem_singleton.mp hσ]
    refine (Equiv.Perm.avoidsPattern_perm123_iff _).mpr fun i j k hij hjk ↦ ?_
    revert hij hjk
    fin_cases i <;> fin_cases j <;> fin_cases k <;> decide
  · obtain ⟨_, π, _, h2, _⟩ := mem_biSuffixNext2.mp hmem
    have hpi2 : π 2 = 3 := Fin.ext (by
      have h := congrArg (fun p : (ℕ × ℕ) × (ℕ × ℕ) ↦ p.1.1) h2
      change (π ⟨4 - 2, by omega⟩).val + 1 = 4 at h
      have hidx : (⟨4 - 2, by omega⟩ : Fin 4) = 2 := rfl
      rw [hidx] at h; omega)
    have hp2 : parkingTable π 2 = 2 := by
      have h := congrArg (fun p : (ℕ × ℕ) × (ℕ × ℕ) ↦ p.2.1) h2
      change parkingTable π ⟨4 - 2, by omega⟩ = 2 at h; exact h
    have hp2_eq : parkingTable π 2 = (2 : Fin 4).val + 1 := by
      rw [parkingTable_def]
      refine parkingRunLength_eq_succ_of_forall_le fun j hj ↦ ?_
      rcases eq_or_lt_of_le hj with rfl | hlt
      · exact le_rfl
      · have hne : π j ≠ π 2 := fun h ↦ hlt.ne (π.injective h)
        have hle : π j ≤ 3 := Nat.lt_succ_iff.mp (π j).isLt
        rw [hpi2] at hne ⊢; exact (lt_of_le_of_ne hle hne).le
    change parkingTable π 2 = 3 at hp2_eq; omega

/-- Worked example on `23154`: parking table `[1, 2, 1, 4, 1]`, product `8`, and `8` parking
functions realizing outcome `23154`. -/
theorem example_23154 :
    (List.finRange 5).map (parkingTable perm23154) = [1, 2, 1, 4, 1] ∧
      (∏ i : Fin 5, parkingTable perm23154 i) = 8 ∧
      (Finset.univ.filter fun x : Fin 5 → Fin 5 ↦ parkPerm? x = some perm23154).card = 8 ∧
      (Finset.univ.filter fun x : {x : Fin 5 → Fin 5 // IsParkingFunction x} ↦
        parkingPerm x.1 x.2 = perm23154).card = 8 :=
  ⟨parkingTable_perm23154, prod_parkingTable_perm23154,
    card_filter_parkPerm?_perm23154,
    (card_filter_parkingPerm_eq perm23154).trans prod_parkingTable_perm23154⟩

/-- Worked reduction example on `23154` and `2354`: deleting `π_3 = 1` from `23154` gives `2354`,
whose reduction is `1243` (`PatternPerm.perm1243.perm`), and both `2354` and `1243` have parking
table `[1, 2, 3, 1]`. -/
theorem example_reduction_2354 :
    (perm23154 2).val + 1 = 1 ∧
      (List.finRange 4).map (deletePos (fun i : Fin 5 ↦ (perm23154 i).val + 1) 2) =
        [2, 3, 5, 4] ∧
      (List.finRange 4).map (wordRed (![2, 3, 5, 4] : Fin 4 → ℕ)) = [1, 2, 4, 3] ∧
      (List.finRange 4).map (wordRed (deletePos perm23154 2)) = [1, 2, 4, 3] ∧
      redPerm (deletePos perm23154 2) (deletePos_injective perm23154.injective 2) =
        PatternPerm.perm1243.perm ∧
      (List.finRange 4).map (parkingRunLength ![2, 3, 5, 4]) = [1, 2, 3, 1] ∧
      (List.finRange 4).map (parkingTable PatternPerm.perm1243.perm) = [1, 2, 3, 1] := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, by decide, by decide⟩
  ext i; fin_cases i <;> decide

/-- The permutation `2471635` on `Fin 7` (`0 ↦ 1, 1 ↦ 3, 2 ↦ 6, 3 ↦ 0, 4 ↦ 5, 5 ↦ 2, 6 ↦ 4`). -/
def perm2471635 : Equiv.Perm (Fin 7) where
  toFun := ![1, 3, 6, 0, 5, 2, 4]
  invFun := ![3, 0, 5, 1, 6, 4, 2]
  left_inv := by decide
  right_inv := by decide

/-- Definitional unfolding of `Papers.arxiv_2609_28650.perm2471635`. -/
theorem perm2471635_def :
    perm2471635 =
      ({ toFun := ![1, 3, 6, 0, 5, 2, 4]
         invFun := ![3, 0, 5, 1, 6, 4, 2]
         left_inv := by decide
         right_inv := by decide } : Equiv.Perm (Fin 7)) := rfl

/-- Worked bi-suffix example on `2471635`: its parking table is `[1, 2, 3, 1, 2, 1, 2]` and its
length-4 bi-suffix is `([1, 6, 3, 5], [1, 2, 1, 2])`. -/
theorem example_suffix_2471635 :
    (List.finRange 7).map (parkingTable perm2471635) = [1, 2, 3, 1, 2, 1, 2] ∧
      (List.finRange 4).map (biSuffix perm2471635 4 (by decide)).1 = [1, 6, 3, 5] ∧
      (List.finRange 4).map (biSuffix perm2471635 4 (by decide)).2 = [1, 2, 1, 2] :=
  ⟨by decide, by decide, by decide⟩

/-- The permutation `2413` on `Fin 4` (`0 ↦ 1, 1 ↦ 3, 2 ↦ 0, 3 ↦ 2`). -/
def perm2413 : Equiv.Perm (Fin 4) where
  toFun := ![1, 3, 0, 2]
  invFun := ![2, 0, 3, 1]
  left_inv := by decide
  right_inv := by decide

/-- Definitional unfolding of `Papers.arxiv_2609_28650.perm2413`. -/
theorem perm2413_def :
    perm2413 =
      ({ toFun := ![1, 3, 0, 2]
         invFun := ![2, 0, 3, 1]
         left_inv := by decide
         right_inv := by decide } : Equiv.Perm (Fin 4)) := rfl

/-- Worked bi-suffix membership example on `2413 ∈ Av_4(123)`: its parking table is
`[1, 2, 1, 2]`, `(3, 2) ∈ B_4^{(1)}(123)`, and `((1, 3), (1, 2)) ∈ B_4^{(2)}(123; (3, 2))`
(and in functional form `(![1, 3], ![1, 2]) ∈ biSuffixNext 4 1 {perm123} (![3], ![2])`). -/
theorem example_2413_avoids_123 :
    perm2413 ∈ avPerm 4 {PatternPerm.perm123} ∧
      (List.finRange 4).map (parkingTable perm2413) = [1, 2, 1, 2] ∧
      (3, 2) ∈ biSuffixSet1 4 {PatternPerm.perm123} ∧
      ((1, 3), (1, 2)) ∈ biSuffixNext2 4 {PatternPerm.perm123} (3, 2) ∧
      (![1, 3], ![1, 2]) ∈ biSuffixNext 4 1 {PatternPerm.perm123} (![3], ![2]) := by
  have hav : perm2413 ∈ avPerm 4 {PatternPerm.perm123} := mem_avPerm.mpr fun σ hσ ↦ by
    rw [Finset.mem_singleton.mp hσ]; decide
  refine ⟨hav, by decide,
    mem_biSuffixSet1.mpr ⟨by decide, perm2413, hav, by decide⟩,
    mem_biSuffixNext2.mpr ⟨by decide, perm2413, hav, by decide, rfl⟩,
    mem_biSuffixNext.mpr ⟨(mem_biSuffixSet_of_le (by decide)).mpr ⟨perm2413, hav, ?_⟩, ?_, ?_⟩⟩
  · ext k <;> fin_cases k <;> decide
  · ext k; fin_cases k; decide
  · ext k; fin_cases k; decide

end ErratumAndExamples

end Papers.arxiv_2609_28650
