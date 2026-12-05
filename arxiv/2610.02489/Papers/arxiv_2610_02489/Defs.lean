module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kassie Archer, Robert Laudone, "Pattern
   restricted parking functions with limited preferences", arXiv:2610.02489,
   https://arxiv.org/abs/2610.02489. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ParkingFunction.Basic
public import PaperLib.Combinatorics.PermutationPattern.Defs
public import Mathlib.Combinatorics.Enumerative.DyckWord

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Definitions for Pattern-Restricted Parking Functions with Limited Preferences

Core definitions, pattern containment and avoidance predicates, reversal symmetry, Dyck-path
ascent-run counts, parking-function witnesses, and index statistics (`maxEntry` and `mexPref`) for
the formalization of Kassie Archer and Robert P. Laudone, *Pattern restricted parking functions
with limited preferences* (`arXiv:2610.02489`).

## Main declarations

- `Papers.«arxiv-2610.02489».ContainsWord`, `Papers.«arxiv-2610.02489».AvoidsWord`,
  `Papers.«arxiv-2610.02489».AvoidsList`, `Papers.«arxiv-2610.02489».avoidingParkingFunctions`,
  `Papers.«arxiv-2610.02489».avoidingCount`: word pattern containment and avoidance via
  `IsOrderIsomorphic`, and the finset/cardinality $p_n(S)$ of pattern-avoiding parking functions.
- `Papers.«arxiv-2610.02489».HasLimitedPreferences`,
  `Papers.«arxiv-2610.02489».hasLimitedPreferences_iff_avoidsList_replicate`: $\ell$-limited
  preferences and equivalence with avoiding $1^{\ell+1}$.
- `Papers.«arxiv-2610.02489».avoidingCount_reverse_set`,
  `Papers.«arxiv-2610.02489».maxEntry`, `Papers.«arxiv-2610.02489».mexPref`: reversal symmetry
  and section statistics on parking functions.
- `Papers.«arxiv-2610.02489».uRuns`, `Papers.«arxiv-2610.02489».dyckRunCount`,
  `Papers.«arxiv-2610.02489».dyckDoubleCount`: maximal `U`-runs of Dyck words and the counts
  $a_{n, k_2, \dots, k_\ell}$ and $a_{n, k}$.
- Concrete witnesses from the background section (`witness_34152_isParkingFunction`,
  `witness_33122_isParkingFunction`, `witness_454122862`, `witness_dyck_runs`).

## Source correspondence

* `Pattern-restricted-parking-functions.tex`:
  Section 2 (`\label{sec:background}`) and Dyck-run definitions in Sections 3 & 5.
-/

public section

namespace Papers.arxiv_2610_02489

open Combinatorics DyckStep

/-! ### Pattern containment and avoidance for finite words -/

section PatternAvoidance

/-- A finite word `w : Fin n → α` contains a pattern `σ : Fin k → β` when there is a strictly
increasing embedding `e : Fin k → Fin n` such that `w ∘ e` is order-isomorphic to `σ`. -/
def ContainsWord {n k : ℕ} {α β : Type*} [LT α] [LT β]
    (w : Fin n → α) (σ : Fin k → β) : Prop :=
  ∃ e : Fin k → Fin n, StrictMono e ∧ IsOrderIsomorphic (w ∘ e) σ

theorem containsWord_def {n k : ℕ} {α β : Type*} [LT α] [LT β]
    (w : Fin n → α) (σ : Fin k → β) :
    ContainsWord w σ =
      ∃ e : Fin k → Fin n, StrictMono e ∧ IsOrderIsomorphic (w ∘ e) σ := by
  rfl

theorem containsWord_iff {n k : ℕ} {α β : Type*} [LT α] [LT β]
    {w : Fin n → α} {σ : Fin k → β} :
    ContainsWord w σ ↔ ∃ e : Fin k → Fin n, StrictMono e ∧ IsOrderIsomorphic (w ∘ e) σ := by
  rfl

/-- Over linear orders, order-isomorphism of `w ∘ e` and `σ` captures both `<` and `=`. -/
theorem containsWord_iff_lt_and_eq {n k : ℕ} {α β : Type*} [LinearOrder α] [LinearOrder β]
    {w : Fin n → α} {σ : Fin k → β} :
    ContainsWord w σ ↔
      ∃ e : Fin k → Fin n, StrictMono e ∧
        (∀ r s, w (e r) < w (e s) ↔ σ r < σ s) ∧
        (∀ r s, w (e r) = w (e s) ↔ σ r = σ s) := by
  constructor
  · rintro ⟨e, he, hiso⟩
    refine ⟨e, he, hiso, fun r s ↦ ?_⟩
    have h1 := hiso r s
    have h2 := hiso s r
    simp only [Function.comp_apply] at h1 h2
    constructor
    · intro h
      rw [h, lt_self_iff_false, false_iff] at h1 h2
      exact le_antisymm (not_lt.mp h2) (not_lt.mp h1)
    · intro h
      rw [h, lt_self_iff_false, iff_false] at h1 h2
      exact le_antisymm (not_lt.mp h2) (not_lt.mp h1)
  · rintro ⟨e, he, hlt, _⟩
    exact ⟨e, he, hlt⟩

/-- A word `w : Fin n → α` avoids a pattern `σ : Fin k → β` when `w` does not contain `σ`. -/
def AvoidsWord {n k : ℕ} {α β : Type*} [LT α] [LT β]
    (w : Fin n → α) (σ : Fin k → β) : Prop :=
  ¬ ContainsWord w σ

theorem avoidsWord_def {n k : ℕ} {α β : Type*} [LT α] [LT β]
    (w : Fin n → α) (σ : Fin k → β) :
    AvoidsWord w σ = ¬ ContainsWord w σ := by
  rfl

@[simp, grind =]
theorem avoidsWord_iff {n k : ℕ} {α β : Type*} [LT α] [LT β]
    {w : Fin n → α} {σ : Fin k → β} :
    AvoidsWord w σ ↔ ¬ ContainsWord w σ := by
  rfl

/-- A word `w : Fin n → α` avoids a list pattern `σ : List β` when `w` avoids `fun i ↦ σ[i]`. -/
def AvoidsList {n : ℕ} {α β : Type*} [LT α] [LT β] (w : Fin n → α) (σ : List β) : Prop :=
  AvoidsWord w (fun i : Fin σ.length ↦ σ[i])

theorem avoidsList_def {n : ℕ} {α β : Type*} [LT α] [LT β]
    (w : Fin n → α) (σ : List β) :
    AvoidsList w σ = AvoidsWord w (fun i : Fin σ.length ↦ σ[i]) := by
  rfl

@[simp, grind =]
theorem avoidsList_iff {n : ℕ} {α β : Type*} [LT α] [LT β]
    {w : Fin n → α} {σ : List β} :
    AvoidsList w σ ↔
      ¬ ∃ e : Fin σ.length → Fin n, StrictMono e ∧
        IsOrderIsomorphic (w ∘ e) (fun i : Fin σ.length ↦ σ[i]) := by
  rfl

/-- Over linear orders, `AvoidsList w σ` is negation of a subsequence matching both `<` and `=`. -/
theorem avoidsList_iff_lt_and_eq {n : ℕ} {α β : Type*} [LinearOrder α] [LinearOrder β]
    {w : Fin n → α} {σ : List β} :
    AvoidsList w σ ↔
      ¬ ∃ e : Fin σ.length → Fin n, StrictMono e ∧
        (∀ r s, w (e r) < w (e s) ↔ σ[r] < σ[s]) ∧
        (∀ r s, w (e r) = w (e s) ↔ σ[r] = σ[s]) := by
  rw [avoidsList_def, avoidsWord_iff, containsWord_iff_lt_and_eq]

/-- Order-isomorphic words avoid the exact same list patterns. -/
theorem avoidsList_congr_of_isOrderIsomorphic {n : ℕ} {α γ β : Type*}
    [LT α] [LT γ] [LT β] {w₁ : Fin n → α} {w₂ : Fin n → γ}
    (h : IsOrderIsomorphic w₁ w₂) (σ : List β) :
    AvoidsList w₁ σ ↔ AvoidsList w₂ σ := by
  simp only [avoidsList_iff]
  constructor <;> rintro hnot ⟨e, he, hiso⟩ <;> apply hnot
  · exact ⟨e, he, (h.comp e).trans hiso⟩
  · exact ⟨e, he, (h.comp e).symm.trans hiso⟩

/-- Precomposing a word by a strictly monotone map preserves avoidance of every pattern. -/
theorem avoidsList_comp_strictMono {m n : ℕ} {α β : Type*} [LT α] [LT β]
    {w : Fin n → α} {f : Fin m → Fin n} (hf : StrictMono f) {σ : List β}
    (hw : AvoidsList w σ) : AvoidsList (w ∘ f) σ := by
  intro ⟨e, he, hiso⟩
  exact hw ⟨f ∘ e, hf.comp he, hiso⟩

/-- Order-preserving relabelings preserve pattern avoidance. -/
theorem avoidsList_comp_strictMono_left {n : ℕ} {α γ β : Type*}
    [LinearOrder α] [Preorder γ] [LT β]
    {w : Fin n → α} {g : α → γ} (hg : StrictMono g) (σ : List β) :
    AvoidsList (g ∘ w) σ ↔ AvoidsList w σ :=
  avoidsList_congr_of_isOrderIsomorphic (fun _ _ ↦ hg.lt_iff_lt) σ

/-- Reversing a word swaps avoidance of `σ` and `σ.reverse`. -/
theorem avoidsList_comp_rev_iff {n : ℕ} {α β : Type*} [LT α] [LT β]
    (w : Fin n → α) (σ : List β) :
    AvoidsList (w ∘ Fin.rev) σ ↔ AvoidsList w σ.reverse := by
  have hlen : σ.reverse.length = σ.length := List.length_reverse
  have hidx1 : ∀ k : Fin σ.length,
      σ.reverse[(k.rev.cast hlen.symm).1] = σ[k.1] := by
    intro k
    rw [List.getElem_reverse]
    congr 1
    simp only [Fin.val_cast, Fin.val_rev]
    omega
  have hidx2 : ∀ k : Fin σ.reverse.length,
      σ[((k.cast hlen).rev).1] = σ.reverse[k.1] := by
    intro k
    rw [List.getElem_reverse]
    congr 1
    have hk : k.1 < σ.length := hlen ▸ k.isLt
    simp only [Fin.val_rev, Fin.val_cast]
    omega
  constructor
  · intro h ⟨e, he, hiso⟩
    apply h
    let e' : Fin σ.length → Fin n :=
      fun i ↦ (e (i.rev.cast hlen.symm)).rev
    refine ⟨e', fun i j hij ↦ ?_, fun i j ↦ ?_⟩
    · exact Fin.rev_lt_rev.mpr (he (Fin.lt_def.mpr (by
        simp only [Fin.val_cast]; exact Fin.rev_lt_rev.mpr hij)))
    · have hiso' := hiso (i.rev.cast hlen.symm) (j.rev.cast hlen.symm)
      simp only [Function.comp_apply, e', Fin.rev_rev, Fin.getElem_fin] at hiso' ⊢
      rw [hidx1 i, hidx1 j] at hiso'
      exact hiso'
  · intro h ⟨e, he, hiso⟩
    apply h
    let e' : Fin σ.reverse.length → Fin n :=
      fun i ↦ (e (i.cast hlen).rev).rev
    refine ⟨e', fun i j hij ↦ ?_, fun i j ↦ ?_⟩
    · exact Fin.rev_lt_rev.mpr (he (Fin.rev_lt_rev.mpr (Fin.lt_def.mpr (by
        simp only [Fin.val_cast]; exact hij))))
    · have hiso' := hiso (i.cast hlen).rev (j.cast hlen).rev
      simp only [Function.comp_apply, e', Fin.getElem_fin] at hiso' ⊢
      rw [hidx2 i, hidx2 j] at hiso'
      exact hiso'

end PatternAvoidance

/-! ### Pattern-avoiding parking functions and limited preferences -/

section ParkingSets

/-- The finset of length-`n` parking functions avoiding every pattern in `S`. -/
noncomputable def avoidingParkingFunctions (n : ℕ) (S : Set (List ℕ)) :
    Finset (Fin n → Fin n) := by
  classical
  exact (parkingFunctions n).filter fun x ↦ ∀ σ ∈ S, AvoidsList x σ

theorem avoidingParkingFunctions_def (n : ℕ) (S : Set (List ℕ)) :
    avoidingParkingFunctions n S = by
      classical
      exact (parkingFunctions n).filter fun x ↦ ∀ σ ∈ S, AvoidsList x σ := by
  rfl

@[simp, grind =]
theorem mem_avoidingParkingFunctions {n : ℕ} {S : Set (List ℕ)} {x : Fin n → Fin n} :
    x ∈ avoidingParkingFunctions n S ↔ IsParkingFunction x ∧ ∀ σ ∈ S, AvoidsList x σ := by
  classical
  rw [avoidingParkingFunctions_def]
  simp

/-- The number $p_n(S)$ of length-`n` parking functions avoiding all patterns in `S`. -/
noncomputable def avoidingCount (n : ℕ) (S : Set (List ℕ)) : ℕ :=
  (avoidingParkingFunctions n S).card

theorem avoidingCount_def (n : ℕ) (S : Set (List ℕ)) :
    avoidingCount n S = (avoidingParkingFunctions n S).card := by
  rfl

@[simp]
theorem avoidingCount_zero (S : Set (List ℕ)) (hne : ∀ σ ∈ S, σ ≠ []) :
    avoidingCount 0 S = 1 := by
  have huni : avoidingParkingFunctions 0 S = {Fin.elim0} := by
    ext x
    simp only [mem_avoidingParkingFunctions, Finset.mem_singleton]
    constructor
    · intro _; funext i; exact Fin.elim0 i
    · rintro rfl
      refine ⟨isParkingFunction_iff.mpr fun j ↦ Fin.elim0 j, fun σ hσ ⟨e, _, _⟩ ↦ ?_⟩
      have hpos : 0 < σ.length := List.length_pos_of_ne_nil (hne σ hσ)
      exact Fin.elim0 (e ⟨0, hpos⟩)
  rw [avoidingCount_def, huni, Finset.card_singleton]

/-- Reversal gives a bijection between `avoidingParkingFunctions n S` and
`avoidingParkingFunctions n (List.reverse '' S)`. -/
theorem avoidingCount_reverse_set (n : ℕ) (S : Set (List ℕ)) :
    avoidingCount n (List.reverse '' S) = avoidingCount n S := by
  simp only [avoidingCount_def]
  refine Finset.card_bij (fun x _ ↦ x ∘ Fin.rev) (fun x hx ↦ ?_)
    (fun _ _ _ _ h ↦ funext fun i ↦ by simpa using congrFun h i.rev)
    (fun y hy ↦ ⟨y ∘ Fin.rev, ?_, funext fun i ↦ by simp⟩)
  · simp only [mem_avoidingParkingFunctions] at hx ⊢
    refine ⟨(isParkingFunction_comp_equiv x Fin.revPerm).mpr hx.1, fun σ hσ ↦ ?_⟩
    exact (avoidsList_comp_rev_iff x σ).mpr (hx.2 σ.reverse ⟨σ, hσ, rfl⟩)
  · simp only [mem_avoidingParkingFunctions] at hy ⊢
    refine ⟨(isParkingFunction_comp_equiv y Fin.revPerm).mpr hy.1, ?_⟩
    rintro _ ⟨σ, hσ, rfl⟩
    exact (avoidsList_comp_rev_iff y σ.reverse).mpr (by simpa using hy.2 σ hσ)

/-- A preference vector `x : Fin n → Fin n` has `l`-limited preferences if every slot is
preferred by at most `l` cars. -/
def HasLimitedPreferences {n : ℕ} (l : ℕ) (x : Fin n → Fin n) : Prop :=
  ∀ j : Fin n, occupationCount x j ≤ l

theorem hasLimitedPreferences_def {n : ℕ} (l : ℕ) (x : Fin n → Fin n) :
    HasLimitedPreferences l x = ∀ j : Fin n, occupationCount x j ≤ l := by
  rfl

@[simp, grind =]
theorem hasLimitedPreferences_iff {n : ℕ} {l : ℕ} {x : Fin n → Fin n} :
    HasLimitedPreferences l x ↔
      ∀ j : Fin n, (Finset.univ.filter fun i : Fin n ↦ x i = j).card ≤ l := by
  simp only [hasLimitedPreferences_def, occupationCount_apply]

/-- A word `x : Fin n → Fin n` has `l`-limited preferences iff it avoids `1^{l+1}`. -/
theorem hasLimitedPreferences_iff_avoidsList_replicate (l : ℕ) {n : ℕ} (x : Fin n → Fin n) :
    HasLimitedPreferences l x ↔ AvoidsList x (List.replicate (l + 1) 1) := by
  rw [hasLimitedPreferences_iff, avoidsList_iff]
  constructor
  · intro h ⟨e, he, hiso⟩
    let i0 : Fin (List.replicate (l + 1) 1).length := ⟨0, by simp⟩
    let j : Fin n := x (e i0)
    have hsub : (Finset.univ : Finset (Fin (List.replicate (l + 1) 1).length)).image e ⊆
        Finset.univ.filter fun i : Fin n ↦ x i = j := by
      intro i hi
      rcases Finset.mem_image.mp hi with ⟨r, _, rfl⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have h1 : ¬ x (e r) < x (e i0) := by
        intro hlt
        have hlt' := (hiso r i0).mp hlt
        simp at hlt'
      have h2 : ¬ x (e i0) < x (e r) := by
        intro hlt
        have hlt' := (hiso i0 r).mp hlt
        simp at hlt'
      exact le_antisymm (not_lt.mp h2) (not_lt.mp h1)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ he.injective, Finset.card_univ, Fintype.card_fin,
      List.length_replicate] at hcard
    have hj := h j
    omega
  · intro h j
    by_contra hgt
    have hge : l + 1 ≤ (Finset.univ.filter fun i : Fin n ↦ x i = j).card := by omega
    let S := Finset.univ.filter fun i : Fin n ↦ x i = j
    let iso : Fin S.card ≃o S := S.orderIsoOfFin rfl
    have hfin : ∀ t : Fin (List.replicate (l + 1) 1).length, t.1 < S.card := fun t ↦
      lt_of_lt_of_le (by simpa only [List.length_replicate] using t.2) hge
    let e : Fin (List.replicate (l + 1) 1).length → Fin n :=
      fun r ↦ (iso ⟨r.1, hfin r⟩).1
    apply h
    refine ⟨e, fun r s hrs ↦ ?_, fun r s ↦ ?_⟩
    · exact iso.strictMono (Fin.lt_def.mpr hrs)
    · have hr : x (e r) = j := (Finset.mem_filter.mp (iso ⟨r.1, hfin r⟩).2).2
      have hs : x (e s) = j := (Finset.mem_filter.mp (iso ⟨s.1, hfin s⟩).2).2
      simp only [Function.comp_apply, hr, hs, Fin.getElem_fin, List.getElem_replicate,
        lt_self_iff_false]

/-- The finset of weakly increasing parking functions of length `n`. -/
def weaklyIncreasingParkingFunctions (n : ℕ) : Finset (Fin n → Fin n) :=
  (parkingFunctions n).filter Monotone

theorem weaklyIncreasingParkingFunctions_def (n : ℕ) :
    weaklyIncreasingParkingFunctions n = (parkingFunctions n).filter Monotone := by
  rfl

@[simp, grind =]
theorem mem_weaklyIncreasingParkingFunctions {n : ℕ} {x : Fin n → Fin n} :
    x ∈ weaklyIncreasingParkingFunctions n ↔ IsParkingFunction x ∧ Monotone x := by
  simp [weaklyIncreasingParkingFunctions_def]

end ParkingSets

/-! ### Canonical small patterns and section index statistics -/

section PatternsAndStats

/-- Pattern $1^{\ell+1}$ representing $(\ell+1)$ equal entries. -/
abbrev patOnes (l : ℕ) : List ℕ := List.replicate (l + 1) 1

theorem patOnes_two : patOnes 2 = [1, 1, 1] := by rfl

theorem length_patOnes (l : ℕ) : (patOnes l).length = l + 1 :=
  List.length_replicate

/-- Pattern `111`. -/
abbrev pat111 : List ℕ := [1, 1, 1]
/-- Pattern `112`. -/
abbrev pat112 : List ℕ := [1, 1, 2]
/-- Pattern `121`. -/
abbrev pat121 : List ℕ := [1, 2, 1]
/-- Pattern `211`. -/
abbrev pat211 : List ℕ := [2, 1, 1]
/-- Pattern `122`. -/
abbrev pat122 : List ℕ := [1, 2, 2]
/-- Pattern `212`. -/
abbrev pat212 : List ℕ := [2, 1, 2]
/-- Pattern `221`. -/
abbrev pat221 : List ℕ := [2, 2, 1]
/-- Pattern `1122`. -/
abbrev pat1122 : List ℕ := [1, 1, 2, 2]
/-- Pattern `1212`. -/
abbrev pat1212 : List ℕ := [1, 2, 1, 2]
/-- Pattern `1221`. -/
abbrev pat1221 : List ℕ := [1, 2, 2, 1]
/-- Pattern `2112`. -/
abbrev pat2112 : List ℕ := [2, 1, 1, 2]
/-- Pattern `2121`. -/
abbrev pat2121 : List ℕ := [2, 1, 2, 1]
/-- Pattern `2211`. -/
abbrev pat2211 : List ℕ := [2, 2, 1, 1]

/-- The 1-indexed maximum entry of `x : Fin n → Fin n` (`0` when `n = 0`). -/
def maxEntry {n : ℕ} (x : Fin n → Fin n) : ℕ :=
  Finset.univ.sup fun i : Fin n ↦ (x i : ℕ) + 1

theorem maxEntry_def {n : ℕ} (x : Fin n → Fin n) :
    maxEntry x = Finset.univ.sup fun i : Fin n ↦ (x i : ℕ) + 1 := by
  rfl

theorem maxEntry_zero (x : Fin 0 → Fin 0) : maxEntry x = 0 := by
  rw [maxEntry_def]
  simp

theorem maxEntry_pos {n : ℕ} (hn : 0 < n) (x : Fin n → Fin n) : 1 ≤ maxEntry x := by
  rw [maxEntry_def]
  have hle : (x ⟨0, hn⟩ : ℕ) + 1 ≤ Finset.univ.sup fun i : Fin n ↦ (x i : ℕ) + 1 :=
    Finset.le_sup (f := fun i : Fin n ↦ (x i : ℕ) + 1) (Finset.mem_univ (⟨0, hn⟩ : Fin n))
  omega

theorem maxEntry_le {n : ℕ} (x : Fin n → Fin n) : maxEntry x ≤ n := by
  rw [maxEntry_def]
  refine Finset.sup_le fun i _ ↦ ?_
  have := (x i).isLt
  omega

theorem maxEntry_eq_iff {n : ℕ} (hn : 0 < n) (x : Fin n → Fin n) (k : ℕ) :
    maxEntry x = k ↔
      (∃ i : Fin n, (x i : ℕ) + 1 = k) ∧ ∀ i : Fin n, (x i : ℕ) + 1 ≤ k := by
  rw [maxEntry_def]
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  constructor
  · rintro rfl
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ hne (fun i ↦ (x i : ℕ) + 1)
    exact ⟨⟨i, hi.symm⟩, fun j ↦ Finset.le_sup (f := fun i : Fin n ↦ (x i : ℕ) + 1)
      (Finset.mem_univ j)⟩
  · rintro ⟨⟨i, hi⟩, hle⟩
    exact le_antisymm (Finset.sup_le fun j _ ↦ hle j)
      (hi ▸ Finset.le_sup (f := fun j : Fin n ↦ (x j : ℕ) + 1) (Finset.mem_univ i))

/-- The 1-indexed prefix-alphabet statistic `mexPref x`: the largest `k ≤ n` such that every
1-indexed value `1, …, k` appears in `x`, while `k + 1` does not appear. -/
def mexPref {n : ℕ} (x : Fin n → Fin n) : ℕ :=
  ((Finset.range (n + 1)).filter fun k ↦ ¬ ∃ i : Fin n, (x i : ℕ) = k).min'
    ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self n),
      fun ⟨i, hi⟩ ↦ Nat.ne_of_lt (x i).isLt hi⟩⟩

theorem mexPref_def {n : ℕ} (x : Fin n → Fin n) :
    mexPref x =
      ((Finset.range (n + 1)).filter fun k ↦ ¬ ∃ i : Fin n, (x i : ℕ) = k).min'
        ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self n),
          fun ⟨i, hi⟩ ↦ Nat.ne_of_lt (x i).isLt hi⟩⟩ := by
  rfl

theorem mexPref_le {n : ℕ} (x : Fin n → Fin n) : mexPref x ≤ n := by
  rw [mexPref_def]
  exact Finset.min'_le _ n (Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_self n), fun ⟨i, hi⟩ ↦ Nat.ne_of_lt (x i).isLt hi⟩)

theorem mexPref_eq_iff {n : ℕ} (x : Fin n → Fin n) (k : ℕ) :
    mexPref x = k ↔
      (∀ j < k, ∃ i : Fin n, (x i : ℕ) = j) ∧ ¬ ∃ i : Fin n, (x i : ℕ) = k := by
  let S := (Finset.range (n + 1)).filter fun m ↦ ¬ ∃ i : Fin n, (x i : ℕ) = m
  have hn_mem : n ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self n),
      fun ⟨i, hi⟩ ↦ Nat.ne_of_lt (x i).isLt hi⟩
  have hne : S.Nonempty := ⟨n, hn_mem⟩
  have hm : mexPref x = S.min' hne := by rw [mexPref_def]
  rw [hm]
  constructor
  · rintro rfl
    have hmem := Finset.min'_mem S hne
    have hle : ∀ m ∈ S, S.min' hne ≤ m := fun m hm' ↦ Finset.min'_le S m hm'
    refine ⟨fun j hj ↦ ?_, (Finset.mem_filter.mp hmem).2⟩
    by_contra hno
    have hj_lt : j < n + 1 := lt_trans hj (Nat.lt_succ_of_le (Finset.min'_le S n hn_mem))
    have hj_mem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj_lt, hno⟩
    exact absurd (hle j hj_mem) (not_le_of_gt hj)
  · rintro ⟨hall, hno⟩
    by_cases hk : k ≤ n
    · have hk_mem : k ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk), hno⟩
      refine le_antisymm (Finset.min'_le S k hk_mem) ?_
      refine Finset.le_min' S hne k fun m hm' ↦ ?_
      by_contra hlt
      exact (Finset.mem_filter.mp hm').2 (hall m (not_le.mp hlt))
    · exfalso
      have hn_lt : n < k := not_le.mp hk
      obtain ⟨i, hi⟩ := hall n hn_lt
      exact Nat.ne_of_lt (x i).isLt hi

theorem one_le_mexPref_of_isParkingFunction {n : ℕ} (hn : 0 < n) {x : Fin n → Fin n}
    (hx : IsParkingFunction x) : 1 ≤ mexPref x := by
  have h0 := isParkingFunction_iff.mp hx ⟨0, hn⟩
  have hpos : 0 < (Finset.univ.filter fun i : Fin n ↦ x i ≤ ⟨0, hn⟩).card := by
    dsimp at h0
    omega
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
  have hxi0 : (x i : ℕ) = 0 := Nat.eq_zero_of_le_zero (Finset.mem_filter.mp hi).2
  by_contra hlt
  have hz : mexPref x = 0 := by omega
  exact ((mexPref_eq_iff x 0).mp hz).2 ⟨i, hxi0⟩

end PatternsAndStats

/-! ### Maximal `U`-runs in Dyck paths -/

section DyckRuns

/-- Auxiliary accumulator computing maximal consecutive `U`-run lengths in a `List DyckStep`. -/
def uRunsAux (acc : ℕ) : List DyckStep → List ℕ
  | [] => if acc = 0 then [] else [acc]
  | U :: rest => uRunsAux (acc + 1) rest
  | D :: rest => if acc = 0 then uRunsAux 0 rest else acc :: uRunsAux 0 rest

theorem uRunsAux_nil (acc : ℕ) :
    uRunsAux acc [] = if acc = 0 then [] else [acc] := by
  rfl

theorem uRunsAux_U (acc : ℕ) (l : List DyckStep) :
    uRunsAux acc (U :: l) = uRunsAux (acc + 1) l := by
  rfl

theorem uRunsAux_D (acc : ℕ) (l : List DyckStep) :
    uRunsAux acc (D :: l) = if acc = 0 then uRunsAux 0 l else acc :: uRunsAux 0 l := by
  rfl

/-- The list of maximal consecutive `U`-run lengths of a `List DyckStep` from left to right. -/
def uRuns (l : List DyckStep) : List ℕ :=
  uRunsAux 0 l

theorem uRuns_def (l : List DyckStep) : uRuns l = uRunsAux 0 l := by
  rfl

@[simp]
theorem uRuns_nil : uRuns [] = [] := by
  rw [uRuns_def, uRunsAux_nil]; rfl

theorem uRunsAux_append_snoc_D (pref l₂ : List DyckStep) :
    ∀ acc : ℕ, uRunsAux acc ((pref ++ [D]) ++ l₂) =
      uRunsAux acc (pref ++ [D]) ++ uRunsAux 0 l₂ := by
  induction pref with
  | nil =>
    intro acc
    cases acc with
    | zero => simp [uRunsAux_D, uRunsAux_nil]
    | succ a => simp [uRunsAux_D, uRunsAux_nil]
  | cons s ts ih =>
    intro acc
    cases s with
    | U =>
      simp only [List.cons_append, uRunsAux_U]
      exact ih (acc + 1)
    | D =>
      cases acc with
      | zero =>
        simp only [List.cons_append, uRunsAux_D, ↓reduceIte]
        simpa [List.append_assoc] using ih 0
      | succ a =>
        simp only [List.cons_append, uRunsAux_D, Nat.add_eq_zero_iff, one_ne_zero,
          and_false, ↓reduceIte, List.cons_append]
        congr 1
        simpa [List.append_assoc] using ih 0

theorem uRuns_dyckWord_append (p : DyckWord) (l : List DyckStep) :
    uRuns (p.toList ++ l) = uRuns p.toList ++ uRuns l := by
  rw [uRuns_def, uRuns_def, uRuns_def]
  by_cases hp : p = 0
  · subst hp
    rw [DyckWord.toList_eq_nil.mpr rfl, List.nil_append, uRunsAux_nil]
    simp
  · have hne : p.toList ≠ [] := DyckWord.toList_ne_nil.mpr hp
    have hlast : p.toList = p.toList.dropLast ++ [D] := by
      have h := p.getLast_eq_D hne
      conv_lhs => rw [← List.dropLast_append_getLast hne, h]
    rw [hlast]
    exact uRunsAux_append_snoc_D p.toList.dropLast l 0

theorem uRuns_replicate_U_cons_D (i : ℕ) (hi : 1 ≤ i) (l : List DyckStep) :
    uRuns (List.replicate i U ++ D :: l) = i :: uRuns l := by
  have hrun : ∀ m r : ℕ, uRunsAux r (List.replicate m U ++ D :: l) =
      if r + m = 0 then uRunsAux 0 l else (r + m) :: uRunsAux 0 l := by
    intro m
    induction m with
    | zero =>
      intro r
      cases r <;> simp [uRunsAux_D]
    | succ m ih =>
      intro r
      simp only [List.replicate_succ, List.cons_append, uRunsAux_U]
      rw [ih (r + 1)]
      simp [Nat.add_left_comm, Nat.add_comm]
  rw [uRuns_def, hrun i 0, uRuns_def]
  simp [show i ≠ 0 by omega]

theorem uRunsAux_pos (acc : ℕ) (l : List DyckStep) :
    ∀ r ∈ uRunsAux acc l, 0 < r := by
  induction l generalizing acc with
  | nil =>
    intro r hr
    rw [uRunsAux_nil] at hr
    cases acc with
    | zero => simp at hr
    | succ m =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        List.mem_singleton] at hr
      omega
  | cons s rest ih =>
    intro r hr
    cases s with
    | U =>
      rw [uRunsAux_U] at hr
      exact ih (acc + 1) r hr
    | D =>
      rw [uRunsAux_D] at hr
      cases acc with
      | zero => simp only [↓reduceIte] at hr; exact ih 0 r hr
      | succ m =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          List.mem_cons] at hr
        rcases hr with rfl | hr
        · omega
        · exact ih 0 r hr

theorem pos_of_mem_uRuns {l : List DyckStep} {r : ℕ} (hr : r ∈ uRuns l) : 0 < r := by
  rw [uRuns_def] at hr
  exact uRunsAux_pos 0 l r hr

theorem sum_uRunsAux (acc : ℕ) (l : List DyckStep) :
    (uRunsAux acc l).sum = acc + l.count U := by
  induction l generalizing acc with
  | nil =>
    rw [uRunsAux_nil]
    cases acc <;> simp
  | cons s rest ih =>
    cases s with
    | U =>
      rw [uRunsAux_U, ih (acc + 1)]
      simp
      omega
    | D =>
      rw [uRunsAux_D]
      cases acc with
      | zero => simp [ih 0]
      | succ m => simp [ih 0]

theorem sum_uRuns (l : List DyckStep) : (uRuns l).sum = l.count U := by
  simpa [uRuns_def] using sum_uRunsAux 0 l

/-- Every `U`-run in `uRuns l` has length `≤ m` iff `l` has no `m + 1` consecutive `U`s. -/
theorem forall_mem_uRuns_le_iff_not_infix_replicate (l : List DyckStep) (m : ℕ) :
    (∀ r ∈ uRuns l, r ≤ m) ↔ ¬ List.replicate (m + 1) U <:+: l := by
  have haux : ∀ (acc : ℕ) (xs : List DyckStep),
      (∀ r ∈ uRunsAux acc xs, r ≤ m) ↔
        acc ≤ m ∧ ¬ List.replicate (m + 1) U <:+: List.replicate acc U ++ xs := by
    intro acc xs
    induction xs generalizing acc with
    | nil =>
      simp only [uRunsAux_nil, List.append_nil]
      cases acc with
      | zero =>
        simp only [↓reduceIte, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
          Nat.zero_le, List.replicate_zero, List.infix_nil, List.replicate_eq_nil_iff,
          Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true, and_self]
      | succ a =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, List.mem_singleton,
          forall_eq]
        constructor
        · intro h
          refine ⟨h, fun hinf ↦ ?_⟩
          have hlen := hinf.length_le
          simp only [List.length_replicate] at hlen
          omega
        · exact fun h ↦ h.1
    | cons s rest ih =>
      cases s with
      | U =>
        have hrep : List.replicate acc U ++ U :: rest =
            List.replicate (acc + 1) U ++ rest := by
          rw [List.replicate_succ', List.append_assoc, List.singleton_append]
        rw [uRunsAux_U, hrep, ih (acc + 1)]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨by omega, h2⟩
        · rintro ⟨h1, h2⟩
          refine ⟨?_, h2⟩
          by_contra hgt
          apply h2
          have hm1 : m + 1 ≤ acc + 1 := by omega
          refine ⟨[], List.replicate (acc + 1 - (m + 1)) U ++ rest, ?_⟩
          rw [List.nil_append, ← List.append_assoc, ← List.replicate_add,
            show m + 1 + (acc + 1 - (m + 1)) = acc + 1 by omega]
      | D =>
        have hinf : List.replicate (m + 1) U <:+: List.replicate acc U ++ D :: rest ↔
            m + 1 ≤ acc ∨ List.replicate (m + 1) U <:+: rest := by
          constructor
          · rintro ⟨p, q, hpq⟩
            by_cases hle : p.length + (m + 1) ≤ acc
            · left; omega
            · by_cases hpacc : p.length ≤ acc
              · exfalso
                have hget := congrArg (fun xs : List DyckStep ↦ xs[acc]?) hpq
                have hlen1 : (List.replicate acc U ++ D :: rest)[acc]? = some D := by
                  simp
                have hlt : acc - p.length < (List.replicate (m + 1) U).length := by
                  rw [List.length_replicate]; omega
                have hlen2 : (p ++ List.replicate (m + 1) U ++ q)[acc]? = some U := by
                  rw [List.append_assoc, List.getElem?_append_right hpacc,
                    List.getElem?_append_left hlt]
                  simp [List.getElem?_replicate]
                  omega
                rw [hlen1, hlen2] at hget
                cases hget
              · right
                have hdrop := congrArg (List.drop (acc + 1)) hpq
                have hleft : (List.replicate acc U ++ D :: rest).drop (acc + 1) = rest := by
                  rw [List.drop_append]
                  simp
                have hright : (p ++ List.replicate (m + 1) U ++ q).drop (acc + 1) =
                    p.drop (acc + 1) ++ List.replicate (m + 1) U ++ q := by
                  rw [List.append_assoc, List.drop_append_of_le_length (by omega),
                    List.append_assoc]
                rw [hleft, hright] at hdrop
                exact ⟨p.drop (acc + 1), q, hdrop⟩
          · rintro (hle | ⟨p, q, hpq⟩)
            · refine ⟨[], List.replicate (acc - (m + 1)) U ++ D :: rest, ?_⟩
              rw [List.nil_append, ← List.append_assoc, ← List.replicate_add,
                show m + 1 + (acc - (m + 1)) = acc by omega]
            · refine ⟨List.replicate acc U ++ D :: p, q, ?_⟩
              simp only [List.append_assoc, List.cons_append] at hpq ⊢
              rw [hpq]
        rw [uRunsAux_D]
        cases acc with
        | zero =>
          simp only [↓reduceIte, Nat.zero_le, true_and]
          rw [ih 0, hinf]
          simp
        | succ a =>
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            List.mem_cons, forall_eq_or_imp]
          rw [ih 0, hinf]
          simp only [Nat.zero_le, List.replicate_zero, List.nil_append, true_and, not_or]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by omega, by omega, h2⟩, fun ⟨_, h1, h2⟩ ↦ ⟨by omega, h2⟩⟩
  simpa [uRuns_def] using haux 0 l

/-- Number $a_{n, k_2, \dots, k_\ell}$ of Dyck paths of semilength `n` with at most `l`
consecutive `U` steps and `k i` maximal `U^i` runs for each `2 ≤ i ≤ l`. -/
noncomputable def dyckRunCount (l n : ℕ) (k : ℕ → ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun p : { p : DyckWord // p.semilength = n } ↦
    (∀ r ∈ uRuns p.1.toList, r ≤ l) ∧
      ∀ i ∈ Finset.Icc 2 l, (uRuns p.1.toList).count i = k i).card

theorem dyckRunCount_def (l n : ℕ) (k : ℕ → ℕ) :
    dyckRunCount l n k = by
      classical
      exact (Finset.univ.filter fun p : { p : DyckWord // p.semilength = n } ↦
        (∀ r ∈ uRuns p.1.toList, r ≤ l) ∧
          ∀ i ∈ Finset.Icc 2 l, (uRuns p.1.toList).count i = k i).card := by
  rfl

theorem dyckRunCount_eq_card_filter (l n : ℕ) (k : ℕ → ℕ)
    [DecidablePred fun p : { p : DyckWord // p.semilength = n } ↦
      (∀ r ∈ uRuns p.1.toList, r ≤ l) ∧ ∀ i ∈ Finset.Icc 2 l, (uRuns p.1.toList).count i = k i] :
    dyckRunCount l n k =
      (Finset.univ.filter fun p : { p : DyckWord // p.semilength = n } ↦
        (∀ r ∈ uRuns p.1.toList, r ≤ l) ∧
          ∀ i ∈ Finset.Icc 2 l, (uRuns p.1.toList).count i = k i).card := by
  classical
  rw [dyckRunCount_def]
  exact congrArg Finset.card (Finset.ext fun p ↦ by simp)

/-- Number $a_{n, k}$ of Dyck paths of semilength `n` with at most `2` consecutive `U` steps and
exactly `k` occurrences of `UU`. -/
noncomputable def dyckDoubleCount (n k : ℕ) : ℕ :=
  (Finset.univ.filter fun p : { p : DyckWord // p.semilength = n } ↦
    (∀ r ∈ uRuns p.1.toList, r ≤ 2) ∧ (uRuns p.1.toList).count 2 = k).card

theorem dyckDoubleCount_def (n k : ℕ) :
    dyckDoubleCount n k =
      (Finset.univ.filter fun p : { p : DyckWord // p.semilength = n } ↦
        (∀ r ∈ uRuns p.1.toList, r ≤ 2) ∧ (uRuns p.1.toList).count 2 = k).card := by
  rfl

theorem dyckDoubleCount_eq_dyckRunCount (n k : ℕ) :
    dyckDoubleCount n k = dyckRunCount 2 n (fun _ ↦ k) := by
  classical
  simp only [dyckDoubleCount_def, dyckRunCount_def]
  refine congrArg Finset.card (Finset.ext fun p ↦ ?_)
  simp

end DyckRuns

/-! ### Reversal preservation of statistics and background witnesses -/

section StatsAndWitnesses

theorem maxEntry_comp_rev {n : ℕ} (x : Fin n → Fin n) :
    maxEntry (x ∘ Fin.rev) = maxEntry x := by
  by_cases hn : n = 0
  · subst hn; simp [maxEntry_zero]
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn
    refine (maxEntry_eq_iff hpos (x ∘ Fin.rev) (maxEntry x)).mpr ?_
    obtain ⟨⟨i, hi⟩, hle⟩ := (maxEntry_eq_iff hpos x (maxEntry x)).mp rfl
    exact ⟨⟨i.rev, by simpa using hi⟩, fun j ↦ hle j.rev⟩

theorem mexPref_comp_rev {n : ℕ} (x : Fin n → Fin n) :
    mexPref (x ∘ Fin.rev) = mexPref x := by
  refine (mexPref_eq_iff (x ∘ Fin.rev) (mexPref x)).mpr ?_
  obtain ⟨hall, hno⟩ := (mexPref_eq_iff x (mexPref x)).mp rfl
  refine ⟨fun j hj ↦ ?_, fun ⟨i, hi⟩ ↦ hno ⟨i.rev, hi⟩⟩
  obtain ⟨i, hi⟩ := hall j hj
  exact ⟨i.rev, by simpa using hi⟩

theorem card_avoiding_maxEntry_reverse {n k : ℕ} (S : Set (List ℕ)) :
    ((avoidingParkingFunctions n (List.reverse '' S)).filter
        fun x ↦ maxEntry x = k).card =
      ((avoidingParkingFunctions n S).filter fun x ↦ maxEntry x = k).card := by
  refine Finset.card_bij (fun x _ ↦ x ∘ Fin.rev) (fun x hx ↦ ?_)
    (fun _ _ _ _ h ↦ funext fun i ↦ by simpa using congrFun h i.rev)
    (fun y hy ↦ ⟨y ∘ Fin.rev, ?_, funext fun i ↦ by simp⟩)
  · simp only [Finset.mem_filter, mem_avoidingParkingFunctions] at hx ⊢
    refine ⟨⟨(isParkingFunction_comp_equiv x Fin.revPerm).mpr hx.1.1, fun σ hσ ↦ ?_⟩, ?_⟩
    · exact (avoidsList_comp_rev_iff x σ).mpr (hx.1.2 σ.reverse ⟨σ, hσ, rfl⟩)
    · simpa [maxEntry_comp_rev] using hx.2
  · simp only [Finset.mem_filter, mem_avoidingParkingFunctions] at hy ⊢
    refine ⟨⟨(isParkingFunction_comp_equiv y Fin.revPerm).mpr hy.1.1, ?_⟩, ?_⟩
    · rintro _ ⟨σ, hσ, rfl⟩
      exact (avoidsList_comp_rev_iff y σ.reverse).mpr (by simpa using hy.1.2 σ hσ)
    · simpa [maxEntry_comp_rev] using hy.2

theorem card_avoiding_mexPref_reverse {n k : ℕ} (S : Set (List ℕ)) :
    ((avoidingParkingFunctions n (List.reverse '' S)).filter
        fun x ↦ mexPref x = k).card =
      ((avoidingParkingFunctions n S).filter fun x ↦ mexPref x = k).card := by
  refine Finset.card_bij (fun x _ ↦ x ∘ Fin.rev) (fun x hx ↦ ?_)
    (fun _ _ _ _ h ↦ funext fun i ↦ by simpa using congrFun h i.rev)
    (fun y hy ↦ ⟨y ∘ Fin.rev, ?_, funext fun i ↦ by simp⟩)
  · simp only [Finset.mem_filter, mem_avoidingParkingFunctions] at hx ⊢
    refine ⟨⟨(isParkingFunction_comp_equiv x Fin.revPerm).mpr hx.1.1, fun σ hσ ↦ ?_⟩, ?_⟩
    · exact (avoidsList_comp_rev_iff x σ).mpr (hx.1.2 σ.reverse ⟨σ, hσ, rfl⟩)
    · simpa [mexPref_comp_rev] using hx.2
  · simp only [Finset.mem_filter, mem_avoidingParkingFunctions] at hy ⊢
    refine ⟨⟨(isParkingFunction_comp_equiv y Fin.revPerm).mpr hy.1.1, ?_⟩, ?_⟩
    · rintro _ ⟨σ, hσ, rfl⟩
      exact (avoidsList_comp_rev_iff y σ.reverse).mpr (by simpa using hy.1.2 σ hσ)
    · simpa [mexPref_comp_rev] using hy.2

/-- Example `34152` (0-indexed `![2, 3, 0, 4, 1]`) is a parking function of length 5. -/
theorem witness_34152_isParkingFunction :
    IsParkingFunction (![2, 3, 0, 4, 1] : Fin 5 → Fin 5) := by
  rw [isParkingFunction_iff]; intro j; fin_cases j <;> decide

/-- Example `33122` (0-indexed `![2, 2, 0, 1, 1]`) is a parking function of length 5. -/
theorem witness_33122_isParkingFunction :
    IsParkingFunction (![2, 2, 0, 1, 1] : Fin 5 → Fin 5) := by
  rw [isParkingFunction_iff]; intro j; fin_cases j <;> decide

/-- Example `454122862` (0-indexed `![3, 4, 3, 0, 1, 1, 7, 5, 1]`) is a parking function of
length 9 with 3-limited preferences that contains `121` and `111` while avoiding `212` and
`1111`. -/
theorem witness_454122862 :
    let w : Fin 9 → Fin 9 := ![3, 4, 3, 0, 1, 1, 7, 5, 1]
    IsParkingFunction w ∧
      HasLimitedPreferences 3 w ∧
      ContainsWord w (fun i : Fin 3 ↦ pat121[i]) ∧
      AvoidsList w pat212 ∧
      AvoidsList w (patOnes 3) := by
  intro w
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [isParkingFunction_iff]; intro j; fin_cases j <;> decide
  · rw [hasLimitedPreferences_iff]
    intro j; fin_cases j <;> decide
  · refine ⟨![0, 1, 2], by decide, fun r s ↦ ?_⟩
    fin_cases r <;> fin_cases s <;> decide
  · rintro ⟨e, he, hiso⟩
    have h02 : w (e 0) = w (e 2) := by
      have ha : ¬ w (e 0) < w (e 2) := (hiso 0 2).not.mpr (by decide)
      have hb : ¬ w (e 2) < w (e 0) := (hiso 2 0).not.mpr (by decide)
      exact le_antisymm (not_lt.mp hb) (not_lt.mp ha)
    have h10 : w (e 1) < w (e 0) := (hiso 1 0).mpr (by decide)
    have hno : ∀ a b c : Fin 9, a < b → b < c → w a = w c → ¬ w b < w a := by
      intro a
      fin_cases a <;> decide
    exact hno (e 0) (e 1) (e 2) (he (by decide)) (he (by decide)) h02 h10
  · rw [patOnes, ← hasLimitedPreferences_iff_avoidsList_replicate]
    rw [hasLimitedPreferences_iff]
    intro j; fin_cases j <;> decide

/-- Example Dyck word `UUUDUDDUUUDUUDDDDDUDUD` has `uRuns` equal to `[3, 1, 3, 2, 1, 1]`,
so `k₁ = 3`, `k₂ = 1`, `k₃ = 2`. -/
theorem witness_dyck_runs :
    uRuns [U, U, U, D, U, D, D, U, U, U, D, U, U, D, D, D, D, D, U, D, U, D] =
      [3, 1, 3, 2, 1, 1] := by
  decide

end StatsAndWitnesses

end Papers.arxiv_2610_02489
