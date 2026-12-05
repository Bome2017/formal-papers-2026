module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei Smolensky, "Cayley graph diameters
   for fixed cycle types are eventually quasipolynomial", arXiv:2610.08385v1,
   https://arxiv.org/abs/2610.08385v1. Original paper copyright © 2026 Andrei Smolensky, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_2610_08385.BaselineWords
public import Papers.arxiv_2610_08385.WordDefect

import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.WellFoundedSet
import Mathlib.Order.WellQuasiOrder

/-!
# Dickson's Lemma, Residue Dictionary, and Finite Domination

Formalization of Dickson's lemma, the finite residue dictionary `dictionary`, and the finite
domination lemma from Section 1 of Andrei Smolensky, *Cayley graph diameters for fixed cycle types
are eventually quasipolynomial* (`arXiv:2610.08385`):

1. **Dickson's lemma**: `dickson_finite_pi`, `dickson_fin`, and `dickson_pair` via
   `WellQuasiOrderedLE`.
2. **Residue realizable sets and dictionary**: `residueRealizableSet`, `DictEntry`,
   `dictEntry_sum_resourceVec_pos`, `dictionary` (minimal realized entries per residue class
   modulo `r + 1` together with baseline words), `baselineEntryIndex` and its injectivity,
   resource vector, and target-count lemmas, plus `dictionary_mem_minimal`.
3. **Finite domination**: `finite_domination_multiplicities` and `finite_domination`, showing that
   any constituent word of target cycle type `r ^ s` is dominated by a disjoint concatenation of
   dictionary words with the exact same resource vector and at least `s` target `r`-cycles.

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2610.08385».dickson_finite_pi`,
  `Papers.«arxiv-2610.08385».dickson_fin`,
  `Papers.«arxiv-2610.08385».dickson_pair`.
- `Papers.«arxiv-2610.08385».residueRealizableSet`,
  `Papers.«arxiv-2610.08385».residueRealizableSet_def`,
  `Papers.«arxiv-2610.08385».mem_residueRealizableSet_iff`,
  `Papers.«arxiv-2610.08385».DictEntry`,
  `Papers.«arxiv-2610.08385».dictEntry_sum_resourceVec_pos`,
  `Papers.«arxiv-2610.08385».dictionary`,
  `Papers.«arxiv-2610.08385».baselineEntryIndex`,
  `Papers.«arxiv-2610.08385».baselineEntryIndex_injective`,
  `Papers.«arxiv-2610.08385».baselineEntryIndex_resourceVec`,
  `Papers.«arxiv-2610.08385».baselineEntryIndex_targetCount`,
  `Papers.«arxiv-2610.08385».dictionary_mem_minimal`.
- `Papers.«arxiv-2610.08385».finite_domination_multiplicities`,
  `Papers.«arxiv-2610.08385».finite_domination`.

## Source correspondence

- `conjugacy_diameter_porc.tex`:
  - Dickson's lemma (`\label{lemma:dickson}`, `L211–L215`).
  - Residue sets `X_\rho` and dictionary `\mathcal{A}_r` (`L217–L221`).
  - Finite domination lemma (`\label{lemma:finite-domination}`,
    `\label{eq:finite-domination:resource-vector}`, `L223–L250`).
-/

public section

namespace Papers.arxiv_2610_08385

open Finset

/-! ### 1. Dickson's Lemma -/

section Dickson

private lemma dickson_of_wellQuasiOrderedLE {α : Type*} [PartialOrder α]
    [WellQuasiOrderedLE α] (X : Set α) :
    {y : α | Minimal (· ∈ X) y}.Finite ∧ ∀ x ∈ X, ∃ y, Minimal (· ∈ X) y ∧ y ≤ x := by
  refine ⟨WellQuasiOrderedLE.finite_of_isAntichain ?_, fun x hx ↦ ?_⟩
  · intro y hy z hz hne hle
    exact hne (hz.eq_of_le hy.prop hle)
  · obtain ⟨y, hy_le, hy_min⟩ := (Set.isPWO_of_wellQuasiOrderedLE X).exists_le_minimal hx
    exact ⟨y, hy_min, hy_le⟩

/-- Dickson's lemma for `ι → ℕ` with `ι` finite under the coordinatewise order. -/
theorem dickson_finite_pi {ι : Type*} [Finite ι] (X : Set (ι → ℕ)) :
    {y : ι → ℕ | Minimal (· ∈ X) y}.Finite ∧ ∀ x ∈ X, ∃ y, Minimal (· ∈ X) y ∧ y ≤ x :=
  dickson_of_wellQuasiOrderedLE X

/-- Dickson's lemma for `Fin k → ℕ` under the coordinatewise order. -/
theorem dickson_fin (k : ℕ) (X : Set (Fin k → ℕ)) :
    {y : Fin k → ℕ | Minimal (· ∈ X) y}.Finite ∧ ∀ x ∈ X, ∃ y, Minimal (· ∈ X) y ∧ y ≤ x :=
  dickson_of_wellQuasiOrderedLE X

/-- Dickson's lemma for `(ι → ℕ) × ℕ` with `ι` finite under the product coordinatewise order. -/
theorem dickson_pair {ι : Type*} [Finite ι] (X : Set ((ι → ℕ) × ℕ)) :
    {y : (ι → ℕ) × ℕ | Minimal (· ∈ X) y}.Finite ∧ ∀ x ∈ X, ∃ y, Minimal (· ∈ X) y ∧ y ≤ x :=
  dickson_of_wellQuasiOrderedLE X

end Dickson

/-! ### 2. Residue Realizable Sets and Dictionary -/

section Dictionary

/-- The set of pairs `(c, E)` in `(J → ℕ) × ℕ` realized by nonempty connected constituent words
of target cycle type `r ^ s` whose resource vector `c` has residue class `ρ` modulo `r + 1` and
whose word defect `wordDefect J r c s` equals `E`. -/
def residueRealizableSet (J : Finset ℕ) (r : ℕ) (ρ : J → ZMod (r + 1)) :
    Set ((J → ℕ) × ℕ) :=
  { p | ∃ (deg : ℕ) (w : ConstituentWord J (Fin deg)) (s : ℕ),
    w.factors ≠ [] ∧ w.IsConnected ∧ w.HasTargetType r s ∧ w.resourceVec = p.1 ∧
      wordDefect J r p.1 s = (p.2 : ℤ) ∧ (fun ℓ ↦ (p.1 ℓ : ZMod (r + 1))) = ρ }

/-- Unfolding lemma for `residueRealizableSet`. -/
theorem residueRealizableSet_def (J : Finset ℕ) (r : ℕ) (ρ : J → ZMod (r + 1)) :
    residueRealizableSet J r ρ =
      { p | ∃ (deg : ℕ) (w : ConstituentWord J (Fin deg)) (s : ℕ),
        w.factors ≠ [] ∧ w.IsConnected ∧ w.HasTargetType r s ∧ w.resourceVec = p.1 ∧
          wordDefect J r p.1 s = (p.2 : ℤ) ∧ (fun ℓ ↦ (p.1 ℓ : ZMod (r + 1))) = ρ } :=
  by rfl

/-- Membership characterization for `residueRealizableSet`. -/
@[simp, grind =]
theorem mem_residueRealizableSet_iff (J : Finset ℕ) (r : ℕ) (ρ : J → ZMod (r + 1))
    (p : (J → ℕ) × ℕ) :
    p ∈ residueRealizableSet J r ρ ↔
      ∃ (deg : ℕ) (w : ConstituentWord J (Fin deg)) (s : ℕ),
        w.factors ≠ [] ∧ w.IsConnected ∧ w.HasTargetType r s ∧ w.resourceVec = p.1 ∧
          wordDefect J r p.1 s = (p.2 : ℤ) ∧ (fun ℓ ↦ (p.1 ℓ : ZMod (r + 1))) = ρ :=
  by rfl

/-- An entry in the finite constituent-word dictionary: a nonempty constituent word on `Fin deg`
together with its target-cycle count `targetCount`. -/
structure DictEntry (J : Finset ℕ) (r : ℕ) where
  /-- The degree of the finite permutation domain `Fin deg`. -/
  deg : ℕ
  /-- The constituent word realizing this dictionary entry. -/
  word : ConstituentWord J (Fin deg)
  /-- The target-cycle count `s` of `word`. -/
  targetCount : ℕ
  /-- The constituent word has at least one cycle factor. -/
  ne_nil : word.factors ≠ []
  /-- The permutation value of `word` has cycle type `r ^ targetCount`. -/
  hasTargetType : word.HasTargetType r targetCount

/-- Every dictionary entry has resource vector coordinate sum at least `1`. -/
theorem dictEntry_sum_resourceVec_pos {J : Finset ℕ} {r : ℕ} (e : DictEntry J r) :
    1 ≤ ∑ ℓ : J, e.word.resourceVec ℓ := by
  rw [e.word.sum_resourceVec_eq_length]
  exact List.length_pos_of_ne_nil e.ne_nil

private lemma finite_minimal_residueRealizableSet (J : Finset ℕ) (r : ℕ)
    (ρ : J → ZMod (r + 1)) :
    { p : (J → ℕ) × ℕ | Minimal (· ∈ residueRealizableSet J r ρ) p }.Finite :=
  (dickson_pair (residueRealizableSet J r ρ)).1

private noncomputable def minimalDictEntry (J : Finset ℕ) (r : ℕ)
    (ρ : J → ZMod (r + 1)) (p : (J → ℕ) × ℕ)
    (hp : Minimal (· ∈ residueRealizableSet J r ρ) p) : DictEntry J r :=
  let hex : ∃ (deg : ℕ) (w : ConstituentWord J (Fin deg)) (s : ℕ),
      w.factors ≠ [] ∧ w.IsConnected ∧ w.HasTargetType r s ∧ w.resourceVec = p.1 ∧
        wordDefect J r p.1 s = (p.2 : ℤ) ∧ (fun ℓ ↦ (p.1 ℓ : ZMod (r + 1))) = ρ := hp.prop
  { deg := hex.choose
    word := hex.choose_spec.choose
    targetCount := hex.choose_spec.choose_spec.choose
    ne_nil := hex.choose_spec.choose_spec.choose_spec.1
    hasTargetType := hex.choose_spec.choose_spec.choose_spec.2.2.1 }

private lemma minimalDictEntry_resourceVec (J : Finset ℕ) (r : ℕ)
    (ρ : J → ZMod (r + 1)) (p : (J → ℕ) × ℕ)
    (hp : Minimal (· ∈ residueRealizableSet J r ρ) p) :
    (minimalDictEntry J r ρ p hp).word.resourceVec = p.1 := by
  let hex : ∃ (deg : ℕ) (w : ConstituentWord J (Fin deg)) (s : ℕ),
      w.factors ≠ [] ∧ w.IsConnected ∧ w.HasTargetType r s ∧ w.resourceVec = p.1 ∧
        wordDefect J r p.1 s = (p.2 : ℤ) ∧ (fun ℓ ↦ (p.1 ℓ : ZMod (r + 1))) = ρ := hp.prop
  exact hex.choose_spec.choose_spec.choose_spec.2.2.2.1

private lemma minimalDictEntry_wordDefect (J : Finset ℕ) (r : ℕ)
    (ρ : J → ZMod (r + 1)) (p : (J → ℕ) × ℕ)
    (hp : Minimal (· ∈ residueRealizableSet J r ρ) p) :
    wordDefect J r (minimalDictEntry J r ρ p hp).word.resourceVec
      (minimalDictEntry J r ρ p hp).targetCount = (p.2 : ℤ) := by
  let hex : ∃ (deg : ℕ) (w : ConstituentWord J (Fin deg)) (s : ℕ),
      w.factors ≠ [] ∧ w.IsConnected ∧ w.HasTargetType r s ∧ w.resourceVec = p.1 ∧
        wordDefect J r p.1 s = (p.2 : ℤ) ∧ (fun ℓ ↦ (p.1 ℓ : ZMod (r + 1))) = ρ := hp.prop
  rw [minimalDictEntry_resourceVec]
  exact hex.choose_spec.choose_spec.choose_spec.2.2.2.2.1

private noncomputable def minimalDictEntriesFor (J : Finset ℕ) (r : ℕ)
    (ρ : J → ZMod (r + 1)) : List (DictEntry J r) :=
  let hfin := finite_minimal_residueRealizableSet J r ρ
  hfin.toFinset.attach.toList.map fun p ↦
    minimalDictEntry J r ρ p.1 (hfin.mem_toFinset.mp p.2)

private noncomputable def minimalDictEntries (J : Finset ℕ) (r : ℕ) : List (DictEntry J r) :=
  (Finset.univ : Finset (J → ZMod (r + 1))).toList.flatMap (minimalDictEntriesFor J r)

private lemma mem_minimalDictEntries_of_minimal (J : Finset ℕ) (r : ℕ)
    (ρ : J → ZMod (r + 1)) (p : (J → ℕ) × ℕ)
    (hp : Minimal (· ∈ residueRealizableSet J r ρ) p) :
    minimalDictEntry J r ρ p hp ∈ minimalDictEntries J r := by
  rw [minimalDictEntries, List.mem_flatMap]
  refine ⟨ρ, Finset.mem_toList.mpr (Finset.mem_univ ρ), ?_⟩
  rw [minimalDictEntriesFor, List.mem_map]
  have hp_mem : p ∈ (finite_minimal_residueRealizableSet J r ρ).toFinset :=
    (finite_minimal_residueRealizableSet J r ρ).mem_toFinset.mpr hp
  exact ⟨⟨p, hp_mem⟩, Finset.mem_toList.mpr (Finset.mem_attach _ ⟨p, hp_mem⟩), rfl⟩

private def baselineDictEntry (J : Finset ℕ) {r : ℕ} (hr : 2 ≤ r)
    (hJ : ∀ ℓ ∈ J, 2 ≤ ℓ) (ℓ : J) : DictEntry J r where
  deg := r * (ℓ.1 - 1) + 1
  word := baselineWord J hr ℓ.2 (hJ ℓ.1 ℓ.2)
  targetCount := ℓ.1 - 1
  ne_nil := by
    intro h
    have hlen := baselineWord_length J hr ℓ.2 (hJ ℓ.1 ℓ.2)
    rw [h] at hlen
    simp at hlen
  hasTargetType := baselineWord_hasTargetType J hr ℓ.2 (hJ ℓ.1 ℓ.2)

private noncomputable def baselineDictEntries (J : Finset ℕ) {r : ℕ} (hr : 2 ≤ r)
    (hJ : ∀ ℓ ∈ J, 2 ≤ ℓ) : List (DictEntry J r) :=
  J.attach.toList.map (baselineDictEntry J hr hJ)

/-- The finite constituent-word dictionary `dictionary J r hr hJ`, consisting of one chosen
realization for each minimal element of every `residueRealizableSet J r ρ` together with the
baseline words for all `ℓ ∈ J`. -/
noncomputable def dictionary (J : Finset ℕ) (r : ℕ) (hr : 2 ≤ r)
    (hJ : ∀ ℓ ∈ J, 2 ≤ ℓ) : List (DictEntry J r) :=
  minimalDictEntries J r ++ baselineDictEntries J hr hJ

private lemma mem_attach_toList {J : Finset ℕ} (ℓ : J) : ℓ ∈ J.attach.toList :=
  Finset.mem_toList.mpr (Finset.mem_attach J ℓ)

/-- The index in `dictionary J r hr hJ` corresponding to the baseline word for `ℓ ∈ J`. -/
noncomputable def baselineEntryIndex (J : Finset ℕ) (r : ℕ) (hr : 2 ≤ r)
    (hJ : ∀ ℓ ∈ J, 2 ≤ ℓ) (ℓ : J) : Fin (dictionary J r hr hJ).length :=
  ⟨(minimalDictEntries J r).length + J.attach.toList.idxOf ℓ, by
    have hidx : J.attach.toList.idxOf ℓ < J.attach.toList.length :=
      List.idxOf_lt_length_of_mem (mem_attach_toList ℓ)
    rw [dictionary, List.length_append, baselineDictEntries, List.length_map]
    omega⟩

/-- The baseline entry index map `baselineEntryIndex J r hr hJ` is injective on `J`. -/
theorem baselineEntryIndex_injective (J : Finset ℕ) (r : ℕ) (hr : 2 ≤ r)
    (hJ : ∀ ℓ ∈ J, 2 ≤ ℓ) :
    Function.Injective (baselineEntryIndex J r hr hJ) := by
  intro ℓ₁ ℓ₂ heq
  have hval : J.attach.toList.idxOf ℓ₁ = J.attach.toList.idxOf ℓ₂ := by
    have hfin := congrArg Fin.val heq
    dsimp only [baselineEntryIndex] at hfin
    omega
  have h1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem (mem_attach_toList ℓ₁))
  have h2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem (mem_attach_toList ℓ₂))
  rw [← h1, ← h2]
  simp only [hval]

private lemma getElem_baselineEntryIndex (J : Finset ℕ) (r : ℕ) (hr : 2 ≤ r)
    (hJ : ∀ ℓ ∈ J, 2 ≤ ℓ) (ℓ : J) :
    (dictionary J r hr hJ)[baselineEntryIndex J r hr hJ ℓ] = baselineDictEntry J hr hJ ℓ := by
  have hidx : J.attach.toList.idxOf ℓ < J.attach.toList.length :=
    List.idxOf_lt_length_of_mem (mem_attach_toList ℓ)
  have hlen : (minimalDictEntries J r).length + J.attach.toList.idxOf ℓ <
      (minimalDictEntries J r ++ baselineDictEntries J hr hJ).length := by
    rw [List.length_append, baselineDictEntries, List.length_map]
    omega
  change (minimalDictEntries J r ++ baselineDictEntries J hr hJ)[
      (minimalDictEntries J r).length + J.attach.toList.idxOf ℓ]'hlen =
    baselineDictEntry J hr hJ ℓ
  rw [List.getElem_append_right (by omega)]
  simp only [Nat.add_sub_cancel_left, baselineDictEntries, List.getElem_map,
    List.getElem_idxOf hidx]

/-- The resource vector of the baseline dictionary entry for `ℓ` is `Pi.single ℓ (r + 1)`. -/
theorem baselineEntryIndex_resourceVec (J : Finset ℕ) (r : ℕ) (hr : 2 ≤ r)
    (hJ : ∀ ℓ ∈ J, 2 ≤ ℓ) (ℓ : J) :
    (dictionary J r hr hJ)[baselineEntryIndex J r hr hJ ℓ].word.resourceVec =
      Pi.single ℓ (r + 1) := by
  rw [getElem_baselineEntryIndex]
  exact baselineWord_resourceVec J hr ℓ.2 (hJ ℓ.1 ℓ.2)

/-- The target-cycle count of the baseline dictionary entry for `ℓ` is `ℓ.1 - 1`. -/
theorem baselineEntryIndex_targetCount (J : Finset ℕ) (r : ℕ) (hr : 2 ≤ r)
    (hJ : ∀ ℓ ∈ J, 2 ≤ ℓ) (ℓ : J) :
    (dictionary J r hr hJ)[baselineEntryIndex J r hr hJ ℓ].targetCount = ℓ.1 - 1 := by
  rw [getElem_baselineEntryIndex]
  rfl

/-- Every minimal pair in `residueRealizableSet J r ρ` is realized by an entry of
`dictionary J r hr hJ` with matching resource vector and word defect. -/
theorem dictionary_mem_minimal (J : Finset ℕ) (r : ℕ) (hr : 2 ≤ r)
    (hJ : ∀ ℓ ∈ J, 2 ≤ ℓ) (ρ : J → ZMod (r + 1)) (p : (J → ℕ) × ℕ)
    (hp : Minimal (· ∈ residueRealizableSet J r ρ) p) :
    ∃ i : Fin (dictionary J r hr hJ).length,
      (dictionary J r hr hJ)[i].word.resourceVec = p.1 ∧
      wordDefect J r (dictionary J r hr hJ)[i].word.resourceVec
        (dictionary J r hr hJ)[i].targetCount = (p.2 : ℤ) := by
  have hmem : minimalDictEntry J r ρ p hp ∈ dictionary J r hr hJ := by
    rw [dictionary]
    exact List.mem_append_left _ (mem_minimalDictEntries_of_minimal J r ρ p hp)
  obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hmem
  refine ⟨⟨k, hk⟩, ?_, ?_⟩
  · change (dictionary J r hr hJ)[k].word.resourceVec = p.1
    rw [hget]
    exact minimalDictEntry_resourceVec J r ρ p hp
  · change wordDefect J r (dictionary J r hr hJ)[k].word.resourceVec
      (dictionary J r hr hJ)[k].targetCount = (p.2 : ℤ)
    rw [hget]
    exact minimalDictEntry_wordDefect J r ρ p hp

end Dictionary

/-! ### 3. Finite Domination -/

section FiniteDomination

private lemma delta_sum {ι : Type*} (J : Finset ℕ) (t : Finset ι) (g : ι → J → ℕ) :
    delta J (∑ i ∈ t, g i) = ∑ i ∈ t, delta J (g i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih => rw [Finset.sum_insert ha, delta_add, Finset.sum_insert ha, ih]

private lemma component_domination {J : Finset ℕ} {r : ℕ} (hr : 2 ≤ r)
    (hJ : ∀ ℓ ∈ J, 2 ≤ ℓ) {d : ℕ} (w : ConstituentWord J (Fin d)) {s : ℕ}
    (hne : w.factors ≠ []) (hconn : w.IsConnected) (hs : w.HasTargetType r s) :
    ∃ z : Fin (dictionary J r hr hJ).length → ℕ,
      (∑ i, z i • (dictionary J r hr hJ)[i].word.resourceVec = w.resourceVec) ∧
      s ≤ ∑ i, z i * (dictionary J r hr hJ)[i].targetCount := by
  have hle_supp : r * s ≤ #w.support := mul_le_card_support_of_hasTargetType hs
  set f : ℕ := #w.support - r * s
  have hcard : #w.support = r * s + f := by omega
  have hdef_nonneg : 0 ≤ wordDefect J r w.resourceVec s :=
    (connected_word_defect hr hconn hs hcard).2
  set E : ℕ := (wordDefect J r w.resourceVec s).toNat
  have hE_eq : wordDefect J r w.resourceVec s = (E : ℤ) :=
    (Int.toNat_of_nonneg hdef_nonneg).symm
  set ρ : J → ZMod (r + 1) := fun ℓ ↦ (w.resourceVec ℓ : ZMod (r + 1))
  set p : (J → ℕ) × ℕ := (w.resourceVec, E)
  have hp_mem : p ∈ residueRealizableSet J r ρ :=
    ⟨d, w, s, hne, hconn, hs, rfl, hE_eq, rfl⟩
  obtain ⟨p₀, hp₀_min, hp₀_le⟩ :=
    (dickson_pair (residueRealizableSet J r ρ)).2 p hp_mem
  obtain ⟨i₀, hi₀_res, hi₀_def⟩ := dictionary_mem_minimal J r hr hJ ρ p₀ hp₀_min
  obtain ⟨_, _, _, _, _, _, hp₀_res, _, hp₀_mod⟩ := hp₀_min.prop
  have hp₀_le_vec : ∀ ℓ : J, p₀.1 ℓ ≤ w.resourceVec ℓ := fun ℓ ↦ hp₀_le.1 ℓ
  have hp₀_le_E : p₀.2 ≤ E := hp₀_le.2
  have hdvd : ∀ ℓ : J, r + 1 ∣ w.resourceVec ℓ - p₀.1 ℓ := by
    intro ℓ
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (hp₀_le_vec ℓ)]
    have hmod : (p₀.1 ℓ : ZMod (r + 1)) = (w.resourceVec ℓ : ZMod (r + 1)) :=
      congrFun hp₀_mod ℓ
    rw [hmod, sub_self]
  let k : J → ℕ := fun ℓ ↦ (w.resourceVec ℓ - p₀.1 ℓ) / (r + 1)
  have hk_mul : ∀ ℓ : J, p₀.1 ℓ + k ℓ * (r + 1) = w.resourceVec ℓ := by
    intro ℓ
    have hk_eq : k ℓ * (r + 1) = w.resourceVec ℓ - p₀.1 ℓ :=
      Nat.div_mul_cancel (hdvd ℓ)
    rw [hk_eq]
    exact Nat.add_sub_cancel' (hp₀_le_vec ℓ)
  let z : Fin (dictionary J r hr hJ).length → ℕ :=
    Pi.single i₀ 1 + ∑ ℓ : J, Pi.single (baselineEntryIndex J r hr hJ ℓ) (k ℓ)
  refine ⟨z, ?_, ?_⟩
  · have hsum_z :
        ∑ i : Fin (dictionary J r hr hJ).length,
          z i • (dictionary J r hr hJ)[i].word.resourceVec =
        (dictionary J r hr hJ)[i₀].word.resourceVec +
          ∑ ℓ : J, k ℓ •
            (dictionary J r hr hJ)[baselineEntryIndex J r hr hJ ℓ].word.resourceVec := by
      simp only [z, Pi.add_apply, add_smul, Finset.sum_add_distrib, Finset.sum_apply]
      congr 1
      · rw [Finset.sum_eq_single i₀]
        · simp
        · intro i _ hi
          simp [Pi.single_eq_of_ne hi]
        · intro hnot
          exact (hnot (Finset.mem_univ _)).elim
      · simp only [Finset.sum_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        rw [Finset.sum_eq_single (baselineEntryIndex J r hr hJ ℓ)]
        · simp
        · intro i _ hi
          simp [Pi.single_eq_of_ne hi]
        · intro hnot
          exact (hnot (Finset.mem_univ _)).elim
    rw [hsum_z, hi₀_res]
    ext ℓ'
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      baselineEntryIndex_resourceVec]
    rw [Finset.sum_eq_single ℓ']
    · simp [hk_mul ℓ']
    · intro ℓ _ hne_ℓ
      simp [Pi.single_eq_of_ne hne_ℓ.symm]
    · intro hnot
      exact (hnot (Finset.mem_univ ℓ')).elim
  · set s₀ : ℕ := (dictionary J r hr hJ)[i₀].targetCount
    set s' : ℕ := ∑ i, z i * (dictionary J r hr hJ)[i].targetCount
    have hs'_eq : s' = s₀ + ∑ ℓ : J, k ℓ * (ℓ.1 - 1) := by
      simp only [s', z, Pi.add_apply, add_mul, Finset.sum_add_distrib, Finset.sum_apply]
      congr 1
      · rw [Finset.sum_eq_single i₀]
        · simp [s₀]
        · intro i _ hi
          simp [Pi.single_eq_of_ne hi]
        · intro hnot
          exact (hnot (Finset.mem_univ _)).elim
      · simp only [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        rw [Finset.sum_eq_single (baselineEntryIndex J r hr hJ ℓ)]
        · rw [Pi.single_eq_same, baselineEntryIndex_targetCount]
        · intro i _ hi
          simp [Pi.single_eq_of_ne hi]
        · intro hnot
          exact (hnot (Finset.mem_univ _)).elim
    have hdelta_eq : delta J w.resourceVec =
        delta J p₀.1 + (r + 1) * ∑ ℓ : J, k ℓ * (ℓ.1 - 1) := by
      have hvec : w.resourceVec = p₀.1 + ∑ ℓ : J, k ℓ • Pi.single ℓ (r + 1) := by
        ext ℓ'
        simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single ℓ']
        · simp [hk_mul ℓ']
        · intro ℓ _ hne_ℓ
          simp [Pi.single_eq_of_ne hne_ℓ.symm]
        · intro hnot
          exact (hnot (Finset.mem_univ ℓ')).elim
      rw [hvec, delta_add, delta_sum]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [delta_smul, delta_single]
      ring
    have hs₀_int : ((r + 1 : ℕ) * s₀ : ℤ) = (delta J p₀.1 : ℤ) + 2 - (p₀.2 : ℤ) := by
      rw [hi₀_res, wordDefect_def] at hi₀_def
      omega
    have hs_int : ((r + 1 : ℕ) * s : ℤ) = (delta J w.resourceVec : ℤ) + 2 - (E : ℤ) := by
      rw [wordDefect_def] at hE_eq
      omega
    have hs'_int : ((r + 1 : ℕ) * s' : ℤ) = (delta J w.resourceVec : ℤ) + 2 - (p₀.2 : ℤ) := by
      have hcast_s' : ((r + 1 : ℕ) * s' : ℤ) =
          ((r + 1 : ℕ) * s₀ : ℤ) + ((r + 1 : ℕ) * ∑ ℓ : J, k ℓ * (ℓ.1 - 1) : ℤ) := by
        rw [hs'_eq]
        push_cast
        ring
      have hcast_delta : (delta J w.resourceVec : ℤ) =
          (delta J p₀.1 : ℤ) + ((r + 1 : ℕ) * ∑ ℓ : J, k ℓ * (ℓ.1 - 1) : ℤ) := by
        rw [hdelta_eq]
        push_cast
        ring
      omega
    have hmul_le : (r + 1) * s ≤ (r + 1) * s' := by
      have hle_int : ((r + 1 : ℕ) * s : ℤ) ≤ ((r + 1 : ℕ) * s' : ℤ) := by omega
      exact Int.ofNat_le.mp hle_int
    exact Nat.le_of_mul_le_mul_left hmul_le (Nat.succ_pos r)

/-- Multiplicities version of Lemma 4 (finite domination): for any constituent word `w` of
target cycle type `r ^ s`, there is a dictionary multiplicity vector `z` whose weighted resource
vector sum equals `w.resourceVec` and whose weighted target-cycle count is at least `s`. -/
theorem finite_domination_multiplicities {J : Finset ℕ} {r : ℕ} (hr : 2 ≤ r)
    (hJ : ∀ ℓ ∈ J, 2 ≤ ℓ) {α : Type*} [Fintype α] [DecidableEq α]
    (w : ConstituentWord J α) {s : ℕ} (hs : w.HasTargetType r s) :
    ∃ z : Fin (dictionary J r hr hJ).length → ℕ,
      (∑ i, z i • (dictionary J r hr hJ)[i].word.resourceVec = w.resourceVec) ∧
      s ≤ ∑ i, z i * (dictionary J r hr hJ)[i].targetCount := by
  obtain ⟨k, deg, comp, s_comp, hcomp, hres, hs_sum⟩ := exists_connected_decomposition w hs
  have hcomp_dom : ∀ j : Fin k,
      ∃ zj : Fin (dictionary J r hr hJ).length → ℕ,
        (∑ i, zj i • (dictionary J r hr hJ)[i].word.resourceVec = (comp j).resourceVec) ∧
        s_comp j ≤ ∑ i, zj i * (dictionary J r hr hJ)[i].targetCount := fun j ↦
    component_domination hr hJ (comp j) (hcomp j).1 (hcomp j).2.1 (hcomp j).2.2
  choose zj hzj_res hzj_count using hcomp_dom
  let z : Fin (dictionary J r hr hJ).length → ℕ := fun i ↦ ∑ j : Fin k, zj j i
  refine ⟨z, ?_, ?_⟩
  · have hsum :
        ∑ i : Fin (dictionary J r hr hJ).length,
          (∑ j : Fin k, zj j i) • (dictionary J r hr hJ)[i].word.resourceVec =
        ∑ j : Fin k, ∑ i : Fin (dictionary J r hr hJ).length,
          zj j i • (dictionary J r hr hJ)[i].word.resourceVec := by
      simp_rw [Finset.sum_smul]
      exact Finset.sum_comm
    rw [show (∑ i, z i • (dictionary J r hr hJ)[i].word.resourceVec) =
        ∑ i, (∑ j : Fin k, zj j i) • (dictionary J r hr hJ)[i].word.resourceVec by rfl, hsum]
    calc
      ∑ j : Fin k, ∑ i, zj j i • (dictionary J r hr hJ)[i].word.resourceVec
        = ∑ j : Fin k, (comp j).resourceVec := Finset.sum_congr rfl fun j _ ↦ hzj_res j
      _ = w.resourceVec := hres
  · have hsum :
        ∑ i : Fin (dictionary J r hr hJ).length,
          (∑ j : Fin k, zj j i) * (dictionary J r hr hJ)[i].targetCount =
        ∑ j : Fin k, ∑ i : Fin (dictionary J r hr hJ).length,
          zj j i * (dictionary J r hr hJ)[i].targetCount := by
      simp_rw [Finset.sum_mul]
      exact Finset.sum_comm
    rw [show (∑ i, z i * (dictionary J r hr hJ)[i].targetCount) =
        ∑ i, (∑ j : Fin k, zj j i) * (dictionary J r hr hJ)[i].targetCount by rfl, hsum, ← hs_sum]
    exact Finset.sum_le_sum fun j _ ↦ hzj_count j

private def repeatWordDeg (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => repeatWordDeg d m + d

private def repeatWord {J : Finset ℕ} {d : ℕ} (u : ConstituentWord J (Fin d)) :
    ∀ m : ℕ, ConstituentWord J (Fin (repeatWordDeg d m))
  | 0 => ConstituentWord.empty J (Fin 0)
  | m + 1 => ((repeatWord u m).sum u).relabel finSumFinEquiv

private lemma repeatWord_resourceVec {J : Finset ℕ} {d : ℕ}
    (u : ConstituentWord J (Fin d)) :
    ∀ m : ℕ, (repeatWord u m).resourceVec = m • u.resourceVec
  | 0 => by
    change (ConstituentWord.empty J (Fin 0)).resourceVec = 0 • u.resourceVec
    rw [ConstituentWord.empty_resourceVec, zero_smul]
  | m + 1 => by
    change (((repeatWord u m).sum u).relabel finSumFinEquiv).resourceVec = (m + 1) • u.resourceVec
    rw [ConstituentWord.relabel_resourceVec, ConstituentWord.sum_resourceVec,
      repeatWord_resourceVec u m, succ_nsmul]

private lemma repeatWord_hasTargetType {J : Finset ℕ} {d : ℕ}
    (u : ConstituentWord J (Fin d)) {r su : ℕ} (hu : u.HasTargetType r su) :
    ∀ m : ℕ, (repeatWord u m).HasTargetType r (m * su)
  | 0 => by
    change (ConstituentWord.empty J (Fin 0)).HasTargetType r (0 * su)
    rw [Nat.zero_mul]
    exact ConstituentWord.empty_hasTargetType r
  | m + 1 => by
    change (((repeatWord u m).sum u).relabel finSumFinEquiv).HasTargetType r ((m + 1) * su)
    rw [ConstituentWord.relabel_hasTargetType_iff, Nat.succ_mul]
    exact ConstituentWord.sum_hasTargetType (repeatWord_hasTargetType u hu m) hu

private def concatFinDeg : ∀ {k : ℕ}, (Fin k → ℕ) → ℕ
  | 0, _ => 0
  | _ + 1, deg => deg 0 + concatFinDeg fun i ↦ deg i.succ

private def concatFinWords {J : Finset ℕ} :
    ∀ {k : ℕ} (deg : Fin k → ℕ), (∀ i : Fin k, ConstituentWord J (Fin (deg i))) →
      ConstituentWord J (Fin (concatFinDeg deg))
  | 0, _, _ => ConstituentWord.empty J (Fin 0)
  | _ + 1, deg, f =>
    ((f 0).sum (concatFinWords (fun i ↦ deg i.succ) (fun i ↦ f i.succ))).relabel finSumFinEquiv

private lemma concatFinWords_resourceVec {J : Finset ℕ} :
    ∀ {k : ℕ} (deg : Fin k → ℕ) (f : ∀ i : Fin k, ConstituentWord J (Fin (deg i))),
      (concatFinWords deg f).resourceVec = ∑ i : Fin k, (f i).resourceVec
  | 0, _, f => by
    change (ConstituentWord.empty J (Fin 0)).resourceVec = ∑ i : Fin 0, (f i).resourceVec
    rw [ConstituentWord.empty_resourceVec, Fin.sum_univ_zero]
  | _ + 1, deg, f => by
    change (((f 0).sum (concatFinWords (fun i ↦ deg i.succ) (fun i ↦ f i.succ))).relabel
      finSumFinEquiv).resourceVec = ∑ i, (f i).resourceVec
    rw [ConstituentWord.relabel_resourceVec, ConstituentWord.sum_resourceVec,
      concatFinWords_resourceVec (fun i ↦ deg i.succ) (fun i ↦ f i.succ), Fin.sum_univ_succ]

private lemma concatFinWords_hasTargetType {J : Finset ℕ} {r : ℕ} :
    ∀ {k : ℕ} (deg : Fin k → ℕ) (f : ∀ i : Fin k, ConstituentWord J (Fin (deg i)))
      (sf : Fin k → ℕ), (∀ i, (f i).HasTargetType r (sf i)) →
      (concatFinWords deg f).HasTargetType r (∑ i : Fin k, sf i)
  | 0, _, _, sf, _ => by
    change (ConstituentWord.empty J (Fin 0)).HasTargetType r (∑ i : Fin 0, sf i)
    rw [Fin.sum_univ_zero]
    exact ConstituentWord.empty_hasTargetType r
  | _ + 1, deg, f, sf, hs => by
    change (((f 0).sum (concatFinWords (fun i ↦ deg i.succ) (fun i ↦ f i.succ))).relabel
      finSumFinEquiv).HasTargetType r (∑ i, sf i)
    rw [ConstituentWord.relabel_hasTargetType_iff, Fin.sum_univ_succ]
    exact ConstituentWord.sum_hasTargetType (hs 0)
      (concatFinWords_hasTargetType (fun i ↦ deg i.succ) (fun i ↦ f i.succ)
        (fun i ↦ sf i.succ) (fun i ↦ hs i.succ))

/-- Lemma 4 (finite domination): any constituent word `w` with value of cycle type `r ^ s` can
be replaced on an explicit finite domain `Fin N` by a disjoint concatenation `w'` of dictionary
words from `dictionary J r hr hJ` having the same resource vector and target-cycle count
`s' ≥ s`. -/
theorem finite_domination {J : Finset ℕ} {r : ℕ} (hr : 2 ≤ r)
    (hJ : ∀ ℓ ∈ J, 2 ≤ ℓ) {α : Type*} [Fintype α] [DecidableEq α]
    (w : ConstituentWord J α) {s : ℕ} (hs : w.HasTargetType r s) :
    ∃ (N : ℕ) (w' : ConstituentWord J (Fin N)) (s' : ℕ),
      w'.resourceVec = w.resourceVec ∧
      w'.HasTargetType r s' ∧
      s ≤ s' ∧
      ∃ z : Fin (dictionary J r hr hJ).length → ℕ,
        (∑ i, z i • (dictionary J r hr hJ)[i].word.resourceVec = w.resourceVec) ∧
        s' = ∑ i, z i * (dictionary J r hr hJ)[i].targetCount := by
  obtain ⟨z, hz_res, hz_count⟩ := finite_domination_multiplicities hr hJ w hs
  let deg : Fin (dictionary J r hr hJ).length → ℕ :=
    fun i ↦ repeatWordDeg (dictionary J r hr hJ)[i].deg (z i)
  let rep : ∀ i : Fin (dictionary J r hr hJ).length, ConstituentWord J (Fin (deg i)) :=
    fun i ↦ repeatWord (dictionary J r hr hJ)[i].word (z i)
  let w' := concatFinWords deg rep
  refine ⟨concatFinDeg deg, w', ∑ i, z i * (dictionary J r hr hJ)[i].targetCount,
    ?_, ?_, hz_count, z, hz_res, rfl⟩
  · dsimp only [w']
    rw [concatFinWords_resourceVec]
    have hrep : ∑ i, (rep i).resourceVec =
        ∑ i, z i • (dictionary J r hr hJ)[i].word.resourceVec :=
      Finset.sum_congr rfl fun i _ ↦ repeatWord_resourceVec _ (z i)
    rw [hrep, hz_res]
  · dsimp only [w']
    exact concatFinWords_hasTargetType deg rep
      (fun i ↦ z i * (dictionary J r hr hJ)[i].targetCount) fun i ↦
        repeatWord_hasTargetType (dictionary J r hr hJ)[i].word
          (dictionary J r hr hJ)[i].hasTargetType (z i)

end FiniteDomination

end Papers.arxiv_2610_08385
