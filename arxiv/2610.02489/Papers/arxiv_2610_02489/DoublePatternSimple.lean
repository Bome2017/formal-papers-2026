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

public import Papers.arxiv_2610_02489.Defs
public import Mathlib.Data.Rat.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FinCases

/-!
# Avoiding 111 and a Pair of Patterns of Length 3 (Simple Cases)

Formalization of the first three theorems of Section 5 (`\label{sec:111-double}`) of Kassie Archer
and Robert P. Laudone, *Pattern restricted parking functions with limited preferences*
(`arXiv:2610.02489`), proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2610.02489».pMex`, `Papers.«arxiv-2610.02489».pMex_def`: number $p_{n,k}$ of
  `S`-avoiding parking functions of length `n` with `mexPref x = k`.
- `Papers.«arxiv-2610.02489».avoidingCount_eq_sum_pMex`, `Papers.«arxiv-2610.02489».pMex_one_one`,
  `Papers.«arxiv-2610.02489».pMex_eq_avoidingCount_sub_two`, `Papers.«arxiv-2610.02489».pMex_rec`,
  `Papers.«arxiv-2610.02489».pMex_self`,
  `Papers.«arxiv-2610.02489».avoidingCount_112_211_eq_112_121`,
  `Papers.«arxiv-2610.02489».avoidingCount_112_121_eq_211_121`:
  Theorem `\label{thm: 112-121}`.
- `Papers.«arxiv-2610.02489».pMax`, `Papers.«arxiv-2610.02489».pMax_def`: number $p_{n,k}$ of
  `S`-avoiding parking functions of length `n` with `maxEntry x = k`.
- `Papers.«arxiv-2610.02489».avoidingCount_zero_maxTriple`,
  `Papers.«arxiv-2610.02489».pMax_zero_zero`,
  `Papers.«arxiv-2610.02489».avoidingCount_eq_sum_pMax`, `Papers.«arxiv-2610.02489».pMax_rec`,
  `Papers.«arxiv-2610.02489».pMax_diag`, `Papers.«arxiv-2610.02489».pMax_eq_zero_of_outside`,
  `Papers.«arxiv-2610.02489».avoidingCount_122_221_eq_212_221`,
  `Papers.«arxiv-2610.02489».avoidingCount_212_221_eq_212_122`:
  Theorem `\label{thm: 122-221}`.
- `Papers.«arxiv-2610.02489».avoidingCount_211_122_eq_112_221`,
  `Papers.«arxiv-2610.02489».two_mul_avoidingCount_211_122`,
  `Papers.«arxiv-2610.02489».avoidingCount_211_122_eq_factorial_div_two`,
  `Papers.«arxiv-2610.02489».avoidingCount_211_122_eq_rat`:
  Theorem `\label{thm: 211-122}`.

## Source correspondence

* `Pattern-restricted-parking-functions.tex`:
  Section 5 (`\label{sec:111-double}`), lines 275–335 (`\label{thm: 112-121}`,
  `\label{thm: 122-221}`, and `\label{thm: 211-122}`).
-/

public section

namespace Papers.arxiv_2610_02489

open Combinatorics

/-! ### Statistics and shared avoidance infrastructure -/

/-- The number `p_{n,k}` of `S`-avoiding parking functions of length `n` with `mexPref x = k`. -/
noncomputable def pMex (S : Set (List ℕ)) (n k : ℕ) : ℕ :=
  ((avoidingParkingFunctions n S).filter fun x ↦ mexPref x = k).card

theorem pMex_def (S : Set (List ℕ)) (n k : ℕ) :
    pMex S n k = ((avoidingParkingFunctions n S).filter fun x ↦ mexPref x = k).card := by
  rfl

/-- The number `p_{n,k}` of `S`-avoiding parking functions of length `n` with `maxEntry x = k`. -/
noncomputable def pMax (S : Set (List ℕ)) (n k : ℕ) : ℕ :=
  ((avoidingParkingFunctions n S).filter fun x ↦ maxEntry x = k).card

theorem pMax_def (S : Set (List ℕ)) (n k : ℕ) :
    pMax S n k = ((avoidingParkingFunctions n S).filter fun x ↦ maxEntry x = k).card := by
  rfl

section Helpers

private lemma reverse_triple (σ₁ σ₂ τ₁ τ₂ : List ℕ) (h1 : σ₁.reverse = τ₁)
    (h2 : σ₂.reverse = τ₂) :
    List.reverse '' ({pat111, σ₁, σ₂} : Set (List ℕ)) = {pat111, τ₁, τ₂} := by
  subst h1 h2; ext τ; simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨by rintro ⟨s, rfl | rfl | rfl, rfl⟩ <;> simp, by
    rintro (rfl | rfl | rfl); exacts
      [⟨pat111, Or.inl rfl, rfl⟩, ⟨σ₁, Or.inr (.inl rfl), rfl⟩, ⟨σ₂, Or.inr (.inr rfl), rfl⟩]⟩

private lemma avoids_pat111_iff {n : ℕ} (x : Fin n → Fin n) :
    AvoidsList x pat111 ↔ ∀ j : Fin n, (Finset.univ.filter fun i : Fin n ↦ x i = j).card ≤ 2 := by
  simpa [patOnes_two] using
    (hasLimitedPreferences_iff_avoidsList_replicate 2 x).symm.trans hasLimitedPreferences_iff

private lemma card_val_eq_le_two {n : ℕ} (x : Fin n → Fin n) (h111 : AvoidsList x pat111)
    (a : ℕ) : (Finset.univ.filter fun i : Fin n ↦ (x i : ℕ) = a).card ≤ 2 := by
  by_cases ha : a < n
  · simpa only [Fin.ext_iff] using (avoids_pat111_iff x).mp h111 ⟨a, ha⟩
  · have h0 : (Finset.univ.filter fun i : Fin n ↦ (x i : ℕ) = a) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun i _ ↦ by have := (x i).isLt; omega
    simp [h0]

private lemma avoidsList_of_lt_length {n : ℕ} {α β : Type*} [LT α] [LT β]
    (x : Fin n → α) (σ : List β) (hn : n < σ.length) : AvoidsList x σ := by
  rw [avoidsList_iff]; rintro ⟨e, he, _⟩
  have := Fintype.card_le_of_injective e he.injective; simp at this; omega

private lemma iso_lt_of {α : Type*} [LT α] {σ : List ℕ} {w : Fin σ.length → α}
    (h : IsOrderIsomorphic w (fun i ↦ σ[i])) {r s : Fin σ.length} (hrs : σ[r] < σ[s]) :
    w r < w s := ((isOrderIsomorphic_def _ _).mp h r s).mpr hrs

private lemma iso_eq_of {α : Type*} [LinearOrder α] {σ : List ℕ} {w : Fin σ.length → α}
    (h : IsOrderIsomorphic w (fun i ↦ σ[i])) {r s : Fin σ.length} (hrs : σ[r] = σ[s]) :
    w r = w s := le_antisymm
  (not_lt.mp fun hlt ↦ by have := ((isOrderIsomorphic_def _ _).mp h s r).mp hlt; omega)
  (not_lt.mp fun hlt ↦ by have := ((isOrderIsomorphic_def _ _).mp h r s).mp hlt; omega)

private def insertAt {m : ℕ} {α : Type*} (p : Fin (m + 1)) (a : α) (y : Fin m → α) :
    Fin (m + 1) → α := Fin.insertNth (α := fun _ ↦ α) p a y

@[simp] private lemma insertAt_apply_same {m : ℕ} {α : Type*} (p : Fin (m + 1)) (a : α)
    (y : Fin m → α) : insertAt p a y p = a := Fin.insertNth_apply_same (α := fun _ ↦ α) p a y

@[simp] private lemma insertAt_apply_succAbove {m : ℕ} {α : Type*} (p : Fin (m + 1)) (a : α)
    (y : Fin m → α) (t : Fin m) : insertAt p a y (p.succAbove t) = y t :=
  Fin.insertNth_apply_succAbove (α := fun _ ↦ α) p a y t

private lemma eq_insertAt_iff {m : ℕ} {α : Type*} {p : Fin (m + 1)} {a : α} {y : Fin m → α}
    {x : Fin (m + 1) → α} : x = insertAt p a y ↔ x p = a ∧ x ∘ p.succAbove = y :=
  ⟨by rintro rfl; exact ⟨insertAt_apply_same p a y, funext (insertAt_apply_succAbove p a y)⟩,
   fun ⟨hp, hc⟩ ↦ funext fun i ↦ if hi : i = p then by subst hi; simpa using hp else
     let ⟨t, ht⟩ := Fin.exists_succAbove_eq hi
     by rw [← ht, insertAt_apply_succAbove]; exact congrFun hc t⟩

private lemma insertAt_right_injective {m : ℕ} {α : Type*} (p : Fin (m + 1)) (a : α) :
    Function.Injective (insertAt p a : (Fin m → α) → Fin (m + 1) → α) := fun _ _ h ↦
  funext fun t ↦ by simpa [insertAt_apply_succAbove] using congrFun h (p.succAbove t)

private lemma card_filter_insertAt {m : ℕ} {α : Type*} (p : Fin (m + 1)) (a : α)
    (y : Fin m → α) (P : α → Prop) [DecidablePred P] :
    (Finset.univ.filter fun i : Fin (m + 1) ↦ P (insertAt p a y i)).card =
      (if P a then 1 else 0) + (Finset.univ.filter fun t : Fin m ↦ P (y t)).card := by
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succAbove _ p]
  simp only [insertAt_apply_same, insertAt_apply_succAbove]

private lemma card_filter_insertAt_le {m : ℕ} {α : Type*} [LE α] [DecidableLE α]
    (p : Fin (m + 1)) (a : α) (y : Fin m → α) (b : α) :
    (Finset.univ.filter fun i : Fin (m + 1) ↦ insertAt p a y i ≤ b).card =
      (if a ≤ b then 1 else 0) + (Finset.univ.filter fun t : Fin m ↦ y t ≤ b).card :=
  card_filter_insertAt p a y (· ≤ b)

private lemma exists_lift_insertAt {m : ℕ} {α : Type*} (p : Fin (m + 1)) (a : α)
    (y : Fin m → α) {k : ℕ} {e : Fin k → Fin (m + 1)} (he : StrictMono e)
    (hne : ∀ r, e r ≠ p) :
    ∃ f : Fin k → Fin m, StrictMono f ∧ insertAt p a y ∘ e = y ∘ f := by
  choose f hf using fun r ↦ Fin.exists_succAbove_eq (hne r)
  exact ⟨f, fun r s hrs ↦ (Fin.strictMono_succAbove p).lt_iff_lt.mp
      (by rw [hf r, hf s]; exact he hrs),
    funext fun r ↦ by simp only [Function.comp_apply, ← hf r, insertAt_apply_succAbove]⟩

private lemma avoidsList_insertAt_of_ne {m : ℕ} {α : Type*} [LinearOrder α]
    (p : Fin (m + 1)) (a : α) (y : Fin m → α) {σ : List ℕ}
    (hno : ∀ e : Fin σ.length → Fin (m + 1), StrictMono e →
      IsOrderIsomorphic (insertAt p a y ∘ e) (fun i ↦ σ[i]) → ∀ r, e r ≠ p) :
    AvoidsList (insertAt p a y) σ ↔ AvoidsList y σ := by
  refine ⟨fun h ↦ by simpa only [(funext (insertAt_apply_succAbove p a y) :
      insertAt p a y ∘ p.succAbove = y)] using
      avoidsList_comp_strictMono (Fin.strictMono_succAbove p) h, fun hy_av ↦ ?_⟩
  rw [avoidsList_iff] at hy_av ⊢; rintro ⟨e, he, hiso⟩
  obtain ⟨f, hf, hc⟩ := exists_lift_insertAt p a y he (hno e he hiso)
  exact hy_av ⟨f, hf, hc ▸ hiso⟩

private lemma avoidsList_insertAt_of_lt {m : ℕ} {α : Type*} [LinearOrder α]
    (p : Fin (m + 1)) (a : α) (y : Fin m → α) (hy : ∀ t, y t < a) {σ : List ℕ}
    (hno : ∀ r : Fin σ.length, ∃ s : Fin σ.length, s ≠ r ∧ σ[r] ≤ σ[s]) :
    AvoidsList (insertAt p a y) σ ↔ AvoidsList y σ :=
  avoidsList_insertAt_of_ne p a y fun e he hiso r hr ↦ by
    obtain ⟨s, hsr, hrs⟩ := hno r
    obtain ⟨t, ht⟩ := Fin.exists_succAbove_eq (hr ▸ he.injective.ne hsr)
    have hlt : insertAt p a y (e s) < insertAt p a y (e r) := by
      rw [← ht, hr, insertAt_apply_succAbove, insertAt_apply_same]; exact hy t
    have := ((isOrderIsomorphic_def _ _).mp hiso s r).mp hlt; omega

private lemma avoidsList_insertAt_of_gt {m : ℕ} {α : Type*} [LinearOrder α]
    (p : Fin (m + 1)) (a : α) (y : Fin m → α) (hy : ∀ t, a < y t) {σ : List ℕ}
    (hno : ∀ r : Fin σ.length, ∃ s : Fin σ.length, s ≠ r ∧ σ[s] ≤ σ[r]) :
    AvoidsList (insertAt p a y) σ ↔ AvoidsList y σ :=
  avoidsList_insertAt_of_ne p a y fun e he hiso r hr ↦ by
    obtain ⟨s, hsr, hrs⟩ := hno r
    obtain ⟨t, ht⟩ := Fin.exists_succAbove_eq (hr ▸ he.injective.ne hsr)
    have hlt : insertAt p a y (e r) < insertAt p a y (e s) := by
      rw [← ht, hr, insertAt_apply_succAbove, insertAt_apply_same]; exact hy t
    have := ((isOrderIsomorphic_def _ _).mp hiso r s).mp hlt; omega

private inductive PairMode | ends | tail

private def pairOuter (mode : PairMode) (m : ℕ) : Fin (m + 2) :=
  match mode with | .ends => 0 | .tail => Fin.last (m + 1)

private def pairInsert (mode : PairMode) {m : ℕ} {α : Type*} (a : α) (y : Fin m → α) :
    Fin (m + 2) → α := insertAt (pairOuter mode m) a (insertAt (Fin.last m) a y)

private lemma pairInsert_apply_outer (mode : PairMode) {m : ℕ} {α : Type*} (a : α)
    (y : Fin m → α) : pairInsert mode a y (pairOuter mode m) = a := insertAt_apply_same _ _ _

private lemma pairInsert_apply_inner (mode : PairMode) {m : ℕ} {α : Type*} (a : α)
    (y : Fin m → α) : pairInsert mode a y ((pairOuter mode m).succAbove (Fin.last m)) = a :=
  (insertAt_apply_succAbove _ _ _ _).trans (insertAt_apply_same _ _ _)

private lemma pairInsert_apply_rest (mode : PairMode) {m : ℕ} {α : Type*} (a : α) (y : Fin m → α)
    (t : Fin m) : pairInsert mode a y ((pairOuter mode m).succAbove ((Fin.last m).succAbove t)) =
      y t := (insertAt_apply_succAbove _ _ _ _).trans (insertAt_apply_succAbove _ _ _ _)

private lemma pairOuter_succAbove_last (mode : PairMode) (m : ℕ) :
    (pairOuter mode m).succAbove (Fin.last m) =
      match mode with | .ends => Fin.last (m + 1) | .tail => (Fin.last m).castSucc := by
  cases mode <;> simp [pairOuter, Fin.ext_iff]

private lemma strictMono_pairRest (mode : PairMode) (m : ℕ) :
    StrictMono ((pairOuter mode m).succAbove ∘ (Fin.last m).succAbove) :=
  (Fin.strictMono_succAbove _).comp (Fin.strictMono_succAbove _)

private lemma pairInsert_injective (mode : PairMode) {m : ℕ} {α : Type*} (a : α) :
    Function.Injective (pairInsert mode a : (Fin m → α) → Fin (m + 2) → α) := fun _ _ h ↦
  insertAt_right_injective (Fin.last m) a (insertAt_right_injective (pairOuter mode m) a h)

private lemma eq_pairInsert_of (mode : PairMode) {m : ℕ} {α : Type*} (a : α) (x : Fin (m + 2) → α)
    (h1 : x (pairOuter mode m) = a) (h2 : x ((pairOuter mode m).succAbove (Fin.last m)) = a) :
    x = pairInsert mode a (x ∘ (pairOuter mode m).succAbove ∘ (Fin.last m).succAbove) :=
  eq_insertAt_iff.mpr ⟨h1, eq_insertAt_iff.mpr ⟨h2, rfl⟩⟩

private lemma card_filter_pairInsert (mode : PairMode) {m : ℕ} {α : Type*} (a : α)
    (y : Fin m → α) (P : α → Prop) [DecidablePred P] :
    (Finset.univ.filter fun i : Fin (m + 2) ↦ P (pairInsert mode a y i)).card =
      (if P a then 2 else 0) + (Finset.univ.filter fun t : Fin m ↦ P (y t)).card := by
  rw [pairInsert, card_filter_insertAt, card_filter_insertAt]; split_ifs <;> omega

private lemma card_filter_pairInsert_le (mode : PairMode) {m : ℕ} {α : Type*} [LE α]
    [DecidableLE α] (a : α) (y : Fin m → α) (b : α) :
    (Finset.univ.filter fun i : Fin (m + 2) ↦ pairInsert mode a y i ≤ b).card =
      (if a ≤ b then 2 else 0) + (Finset.univ.filter fun t : Fin m ↦ y t ≤ b).card :=
  card_filter_pairInsert mode a y (· ≤ b)

private lemma pairInsert_cases {mode : PairMode} {m : ℕ} (i : Fin (m + 2)) :
    i = pairOuter mode m ∨ i = (pairOuter mode m).succAbove (Fin.last m) ∨
      ∃ t : Fin m, i = (pairOuter mode m).succAbove ((Fin.last m).succAbove t) := by
  rcases eq_or_ne i (pairOuter mode m) with rfl | h1
  · exact Or.inl rfl
  · obtain ⟨u, rfl⟩ := Fin.exists_succAbove_eq h1
    rcases eq_or_ne u (Fin.last m) with rfl | h2
    · exact Or.inr (Or.inl rfl)
    · obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq h2; exact Or.inr (Or.inr ⟨t, rfl⟩)

private lemma pairInsert_eq_val_iff (mode : PairMode) {m : ℕ} {α : Type*} (a : α)
    (y : Fin m → α) (hy : ∀ t, y t ≠ a) (i : Fin (m + 2)) : pairInsert mode a y i = a ↔
      i = pairOuter mode m ∨ i = (pairOuter mode m).succAbove (Fin.last m) := by
  rcases pairInsert_cases (mode := mode) i with rfl | rfl | ⟨t, rfl⟩
  · simp [pairInsert_apply_outer]
  · simp [pairInsert_apply_inner]
  · rw [pairInsert_apply_rest]; simp only [hy t, false_iff, not_or]
    exact ⟨Fin.succAbove_ne _ _, Fin.succAbove_right_injective.ne (Fin.succAbove_ne _ _)⟩

private lemma exists_lift_pairInsert (mode : PairMode) {m : ℕ} {α : Type*} (a : α) (y : Fin m → α)
    {k : ℕ} {e : Fin k → Fin (m + 2)} (he : StrictMono e) (h1 : ∀ r, e r ≠ pairOuter mode m)
    (h2 : ∀ r, e r ≠ (pairOuter mode m).succAbove (Fin.last m)) :
    ∃ f : Fin k → Fin m, StrictMono f ∧ pairInsert mode a y ∘ e = y ∘ f := by
  choose u hu using fun r ↦ Fin.exists_succAbove_eq (h1 r)
  choose f hf using fun r ↦ Fin.exists_succAbove_eq
    (show u r ≠ Fin.last m from fun h ↦ h2 r (by rw [← hu r, h]))
  exact ⟨f, fun r s hrs ↦ (strictMono_pairRest mode m).lt_iff_lt.mp
      (by simp only [Function.comp_apply, hf r, hf s, hu r, hu s]; exact he hrs),
    funext fun r ↦ by simp only [Function.comp_apply, ← hu r, ← hf r, pairInsert_apply_rest]⟩

private lemma avoids_pairInsert_of_ne (mode : PairMode) {m : ℕ} {α : Type*} [LinearOrder α]
    (a : α) (y : Fin m → α) {σ : List ℕ} (hy_av : AvoidsList y σ)
    (hne : ∀ e : Fin σ.length → Fin (m + 2), StrictMono e →
      IsOrderIsomorphic (pairInsert mode a y ∘ e) (fun i ↦ σ[i]) →
      ∀ r : Fin σ.length, pairInsert mode a y (e r) ≠ a) :
    AvoidsList (pairInsert mode a y) σ := by
  rw [avoidsList_iff] at hy_av ⊢; rintro ⟨e, he, hiso⟩
  obtain ⟨f, hf_mono, hf_eq⟩ := exists_lift_pairInsert mode a y he
    (fun r h ↦ hne e he hiso r (by rw [h, pairInsert_apply_outer]))
    (fun r h ↦ hne e he hiso r (by rw [h, pairInsert_apply_inner]))
  exact hy_av ⟨f, hf_mono, hf_eq ▸ hiso⟩

private lemma avoids_pat111_pairInsert {m : ℕ} (mode : PairMode) (a : Fin (m + 2))
    (f : Fin m → Fin (m + 2)) (hf : Function.Injective f) (y : Fin m → Fin m)
    (hy : ∀ t, f (y t) ≠ a) :
    AvoidsList y pat111 → AvoidsList (pairInsert mode a (f ∘ y)) pat111 := fun hy111 ↦ by
  rw [avoids_pat111_iff] at hy111 ⊢; intro j
  rw [card_filter_pairInsert mode a (f ∘ y) (fun v ↦ v = j)]
  rcases eq_or_ne j a with rfl | hj
  · simp [Finset.filter_eq_empty_iff.mpr fun t _ ↦ hy t]
  · simp only [hj.symm, ↓reduceIte, zero_add]
    by_cases hmem : ∃ v : Fin m, f v = j
    · obtain ⟨v, rfl⟩ := hmem; simpa only [Function.comp_apply, hf.eq_iff] using hy111 v
    · simp [Finset.filter_eq_empty_iff.mpr fun t _ ht ↦ hmem ⟨y t, ht⟩]

private lemma pairInsert_ge_of_gt {m : ℕ} {α : Type*} [LinearOrder α] (mode : PairMode)
    (a : α) (y : Fin m → α) (hy : ∀ t, a < y t) (i : Fin (m + 2)) :
    a ≤ pairInsert mode a y i := by
  rcases pairInsert_cases (mode := mode) i with rfl | rfl | ⟨t, rfl⟩
  exacts [by rw [pairInsert_apply_outer], by rw [pairInsert_apply_inner],
    by rw [pairInsert_apply_rest]; exact le_of_lt (hy t)]

private lemma pairInsert_le_of_lt {m : ℕ} {α : Type*} [LinearOrder α] (mode : PairMode)
    (a : α) (y : Fin m → α) (hy : ∀ t, y t < a) (i : Fin (m + 2)) :
    pairInsert mode a y i ≤ a :=
  OrderDual.toDual_le_toDual.mp (pairInsert_ge_of_gt mode (OrderDual.toDual a)
    (OrderDual.toDual ∘ y) (fun t ↦ OrderDual.toDual_lt_toDual.mpr (hy t)) i)

private lemma avoidsList_toDual_iff {n : ℕ} {α : Type*} [LT α] {x : Fin n → α}
    {σ₁ σ₂ : List ℕ} (hlen : σ₁.length = σ₂.length) (hflip : ∀ r s : Fin σ₁.length,
      σ₁[r] < σ₁[s] ↔ σ₂[(s.cast hlen).1] < σ₂[(r.cast hlen).1]) :
    AvoidsList (OrderDual.toDual ∘ x) σ₁ ↔ AvoidsList x σ₂ := by
  rw [avoidsList_iff, avoidsList_iff]; constructor <;> rintro h ⟨e, he, hiso⟩ <;> apply h
  · refine ⟨fun i ↦ e (i.cast hlen), fun _ _ hrs ↦ he hrs, fun r s ↦ ?_⟩
    have h1 := hiso (s.cast hlen) (r.cast hlen)
    simp only [Function.comp_apply, Fin.getElem_fin] at h1; exact h1.trans (hflip r s).symm
  · refine ⟨fun i ↦ e (i.cast hlen.symm), fun _ _ hrs ↦ he hrs, fun r s ↦ ?_⟩
    have h1 := hiso (s.cast hlen.symm) (r.cast hlen.symm)
    simp only [Function.comp_apply, OrderDual.toDual_lt_toDual, Fin.getElem_fin] at h1
    exact h1.trans (by simpa [Fin.val_cast] using hflip (s.cast hlen.symm) (r.cast hlen.symm))

private lemma contains_three {n : ℕ} {α : Type*} [LinearOrder α] {x : Fin n → α} {a b c : ℕ}
    {i₀ i₁ i₂ : Fin n} (h01 : i₀ < i₁) (h12 : i₁ < i₂) (hiso : ∀ r s : Fin 3,
      x (![i₀, i₁, i₂] r) < x (![i₀, i₁, i₂] s) ↔ [a, b, c][r.1] < [a, b, c][s.1]) :
    ¬ AvoidsList x [a, b, c] := fun h ↦ avoidsList_iff.mp h ⟨![i₀, i₁, i₂], fun r s hrs ↦ by
  fin_cases r <;> fin_cases s <;> first | exact h01 | exact h12 | exact lt_trans h01 h12 |
    exact absurd (Fin.lt_def.mp hrs) (by simp),
  fun r s ↦ by simpa only [Function.comp_apply, Fin.getElem_fin] using hiso r s⟩

private lemma avoids_pairInsert_pat3 (mode : PairMode) {m : ℕ} {α : Type*} [LinearOrder α]
    (a : α) (y : Fin m → α) (hy : ∀ t, a < y t) {p₀ p₁ p₂ : ℕ} (u v w : Fin 3)
    (hc : ∀ r : Fin 3, r = u ∨ r = v ∨ r = w) (huv : [p₀, p₁, p₂][u] = [p₀, p₁, p₂][v])
    (huw : [p₀, p₁, p₂][u] < [p₀, p₁, p₂][w])
    (hbad : ∀ e : Fin 3 → Fin (m + 2), (e 0).1 < (e 1).1 → (e 1).1 < (e 2).1 →
      (e u = pairOuter mode m ∨ e u = (pairOuter mode m).succAbove (Fin.last m)) →
      (e v = pairOuter mode m ∨ e v = (pairOuter mode m).succAbove (Fin.last m)) → False) :
    AvoidsList y [p₀, p₁, p₂] → AvoidsList (pairInsert mode a y) [p₀, p₁, p₂] := fun hy_av ↦
  avoids_pairInsert_of_ne mode a y hy_av fun e he hiso r ↦ by
    have heq := iso_eq_of hiso (r := u) (s := v) huv
    have hmem := pairInsert_eq_val_iff mode a y (fun t ↦ ne_of_gt (hy t))
    have hne_u : pairInsert mode a y (e u) ≠ a := fun ha ↦ hbad e
      (Fin.lt_def.mp (he (Fin.lt_def.mpr Nat.zero_lt_one)))
      (Fin.lt_def.mp (he (Fin.lt_def.mpr Nat.one_lt_two)))
      ((hmem _).mp ha) ((hmem _).mp (heq.symm.trans ha))
    rcases hc r with hr | hr | hr <;> rw [hr]
    exacts [hne_u, fun ha ↦ hne_u (heq.trans ha), fun ha ↦ not_lt.mpr
      (pairInsert_ge_of_gt mode a y hy (e u)) ((iso_lt_of hiso (r := u) (s := w) huw).trans_eq ha)]

private lemma avoids_pat112_pairInsert (mode : PairMode) {m : ℕ} {α : Type*} [LinearOrder α]
    (a : α) (y : Fin m → α) (hy : ∀ t, a < y t) :
    AvoidsList y pat112 → AvoidsList (pairInsert mode a y) pat112 :=
  avoids_pairInsert_pat3 mode a y hy 0 1 2 (by decide) rfl (by decide) fun e _ _ h0 h1 ↦ by
    rw [pairOuter_succAbove_last] at h0 h1
    cases mode <;> simp only [pairOuter, Fin.ext_iff, Fin.val_zero, Fin.val_last,
      Fin.val_castSucc] at h0 h1 <;> omega

private lemma avoids_pat211_pairInsert_ends {m : ℕ} {α : Type*} [LinearOrder α]
    (a : α) (y : Fin m → α) (hy : ∀ t, a < y t) :
    AvoidsList y pat211 → AvoidsList (pairInsert .ends a y) pat211 :=
  avoids_pairInsert_pat3 .ends a y hy 1 2 0 (by decide) rfl (by decide) fun e _ _ h1 h2 ↦ by
    rw [pairOuter_succAbove_last] at h1 h2
    simp only [pairOuter, Fin.ext_iff, Fin.val_zero, Fin.val_last] at h1 h2; omega

private lemma avoids_pat121_pairInsert_tail {m : ℕ} {α : Type*} [LinearOrder α]
    (a : α) (y : Fin m → α) (hy : ∀ t, a < y t) :
    AvoidsList y pat121 → AvoidsList (pairInsert .tail a y) pat121 :=
  avoids_pairInsert_pat3 .tail a y hy 0 2 1 (by decide) rfl (by decide) fun e _ _ h0 h2 ↦ by
    rw [pairOuter_succAbove_last] at h0 h2
    simp only [pairOuter, Fin.ext_iff, Fin.val_last, Fin.val_castSucc] at h0 h2; omega

private lemma extract_two_indices {n : ℕ} {α : Type*} [DecidableEq α] {x : Fin n → α} {a : α}
    (hcard : (Finset.univ.filter fun i : Fin n ↦ x i = a).card = 2) :
    ∃ i₁ i₂ : Fin n, i₁ < i₂ ∧ x i₁ = a ∧ x i₂ = a ∧ ∀ j, x j = a → j = i₁ ∨ j = i₂ := by
  obtain ⟨u, v, huv, hs⟩ := Finset.card_eq_two.mp hcard
  have hmem : ∀ j : Fin n, x j = a ↔ j = u ∨ j = v := fun j ↦ by
    simpa using Finset.ext_iff.mp hs j
  rcases lt_trichotomy u v with h | rfl | h
  · exact ⟨u, v, h, (hmem u).mpr (.inl rfl), (hmem v).mpr (.inr rfl), fun j ↦ (hmem j).mp⟩
  · exact absurd rfl huv
  · exact ⟨v, u, h, (hmem v).mpr (.inr rfl), (hmem u).mpr (.inl rfl),
      fun j hj ↦ ((hmem j).mp hj).symm⟩

private lemma extract_pair_of_ge (mode : PairMode) {m : ℕ} {α : Type*} [LinearOrder α]
    {x : Fin (m + 2) → α} {a : α} (hge : ∀ i, a ≤ x i)
    (hcard : (Finset.univ.filter fun i : Fin (m + 2) ↦ x i = a).card = 2)
    (h112 : AvoidsList x pat112)
    (hother : (mode = .ends → AvoidsList x pat211) ∧ (mode = .tail → AvoidsList x pat121)) :
    x (pairOuter mode m) = a ∧ x ((pairOuter mode m).succAbove (Fin.last m)) = a ∧
      ∀ t : Fin m, a < x ((pairOuter mode m).succAbove ((Fin.last m).succAbove t)) := by
  obtain ⟨i₁, i₂, hi12, hxi1, hxi2, huniq⟩ := extract_two_indices hcard
  have hne_lt : ∀ j : Fin (m + 2), j ≠ i₁ → j ≠ i₂ → a < x j := fun j hj1 hj2 ↦
    lt_of_le_of_ne (hge j) fun heq ↦ (huniq j heq.symm).elim hj1 hj2
  have hi2 : i₂ = Fin.last (m + 1) := by_contra fun hne ↦ by
    have hlt := lt_of_le_of_ne (Fin.le_last i₂) hne
    have hgt := hne_lt _ (ne_of_gt (lt_trans hi12 hlt)) (ne_of_gt hlt)
    exact contains_three hi12 hlt (fun r s ↦ by
      fin_cases r <;> fin_cases s <;> simp [hxi1, hxi2, hgt, not_lt_of_gt hgt]) h112
  have h1 : x (pairOuter mode m) = a := by cases mode with
    | tail => simpa [pairOuter, hi2] using hxi2
    | ends =>
      by_contra hne; have hi1_pos : (0 : Fin (m + 2)) < i₁ :=
        lt_of_le_of_ne (Fin.zero_le i₁) fun heq ↦ hne (by simpa [pairOuter, heq] using hxi1)
      have hgt := hne_lt 0 (ne_of_lt hi1_pos) (ne_of_lt (lt_trans hi1_pos hi12))
      exact contains_three hi1_pos hi12 (fun r s ↦ by
        fin_cases r <;> fin_cases s <;> simp [hxi1, hxi2, hgt, not_lt_of_gt hgt]) (hother.1 rfl)
  have h2 : x ((pairOuter mode m).succAbove (Fin.last m)) = a := by
    rw [pairOuter_succAbove_last]; cases mode with
    | ends => simpa [hi2] using hxi2
    | tail =>
      by_contra hne; have hi1_lt : i₁ < (Fin.last m).castSucc := lt_of_le_of_ne
        (Fin.le_def.mpr (by simpa using Nat.le_of_lt_succ (Fin.lt_def.mp (hi2 ▸ hi12))))
        (fun heq ↦ hne (heq ▸ hxi1))
      have hi2_gt : (Fin.last m).castSucc < i₂ := hi2 ▸ Fin.castSucc_lt_last (Fin.last m)
      have hgt := hne_lt ((Fin.last m).castSucc) (ne_of_gt hi1_lt) (ne_of_lt hi2_gt)
      exact contains_three hi1_lt hi2_gt (fun r s ↦ by
        fin_cases r <;> fin_cases s <;> simp [hxi1, hxi2, hgt, not_lt_of_gt hgt]) (hother.2 rfl)
  refine ⟨h1, h2, fun t ↦ lt_of_le_of_ne (hge _) fun heq ↦ ?_⟩
  rcases huniq _ h1 with ha | ha <;> rcases huniq _ h2 with hb | hb <;>
    rcases huniq _ heq.symm with hc | hc <;> first
      | exact (Fin.succAbove_ne _ _).symm (ha.trans hb.symm)
      | exact Fin.succAbove_ne _ _ (hc.trans ha.symm)
      | exact (Fin.succAbove_right_injective.ne (Fin.succAbove_ne _ _)) (hc.trans hb.symm)

private lemma extract_pair_of_le (mode : PairMode) {m : ℕ} {α : Type*} [LinearOrder α]
    {x : Fin (m + 2) → α} {a : α} (hle : ∀ i, x i ≤ a)
    (hcard : (Finset.univ.filter fun i : Fin (m + 2) ↦ x i = a).card = 2)
    (h221 : AvoidsList x pat221)
    (hother : (mode = .ends → AvoidsList x pat122) ∧ (mode = .tail → AvoidsList x pat212)) :
    x (pairOuter mode m) = a ∧ x ((pairOuter mode m).succAbove (Fin.last m)) = a ∧
      ∀ t : Fin m, x ((pairOuter mode m).succAbove ((Fin.last m).succAbove t)) < a := by
  have hres := extract_pair_of_ge mode (x := OrderDual.toDual ∘ x) (a := OrderDual.toDual a)
    (fun i ↦ OrderDual.toDual_le_toDual.mpr (hle i))
    (by simpa [OrderDual.toDual.injective.eq_iff] using hcard)
    ((avoidsList_toDual_iff (σ₁ := pat112) (σ₂ := pat221) rfl (by decide)).mpr h221)
    ⟨fun hm ↦ (avoidsList_toDual_iff (σ₁ := pat211) (σ₂ := pat122) rfl (by decide)).mpr
       (hother.1 hm),
     fun hm ↦ (avoidsList_toDual_iff (σ₁ := pat121) (σ₂ := pat212) rfl (by decide)).mpr
       (hother.2 hm)⟩
  exact ⟨OrderDual.toDual.injective hres.1, OrderDual.toDual.injective hres.2.1,
    fun t ↦ OrderDual.toDual_lt_toDual.mp (hres.2.2 t)⟩

private lemma card_inj_avoiding (S : Set (List ℕ))
    (hrep : ∀ τ ∈ S, ∃ r s : Fin τ.length, r ≠ s ∧ τ[r] = τ[s]) (n : ℕ) :
    ((avoidingParkingFunctions n S).filter Function.Injective).card = n.factorial := by
  suffices h : (Finset.univ : Finset (Equiv.Perm (Fin n))).card =
      ((avoidingParkingFunctions n S).filter Function.Injective).card by
    simpa [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] using h.symm
  refine Finset.card_bij (fun (π : Equiv.Perm (Fin n)) _ ↦ fun i ↦ π i) (fun π _ ↦ ?_)
    (fun _ _ _ _ h ↦ Equiv.ext fun i ↦ congrFun h i) (fun x hx ↦ ?_)
  · simp only [Finset.mem_filter, mem_avoidingParkingFunctions]
    refine ⟨⟨(isParkingFunction_iff_exists_perm_le _).mpr ⟨π.symm, fun i ↦ by simp⟩,
        fun τ hτ ↦ ?_⟩, π.injective⟩
    obtain ⟨r, s, hrs, hτeq⟩ := hrep τ hτ; rw [avoidsList_iff_lt_and_eq]
    rintro ⟨e, he, _, heq⟩; exact hrs (he.injective (π.injective ((heq r s).mpr hτeq)))
  · simp only [Finset.mem_filter, mem_avoidingParkingFunctions] at hx
    exact ⟨Equiv.ofBijective x ⟨hx.2, Finite.injective_iff_surjective.mp hx.2⟩,
      Finset.mem_univ _, rfl⟩

private lemma card_filter_one_or_two {n : ℕ} {S : Set (List ℕ)} (h111S : pat111 ∈ S)
    (P : (Fin n → Fin n) → Prop) [DecidablePred P] (a : ℕ)
    (hpos : ∀ x ∈ avoidingParkingFunctions n S, P x → ∃ i : Fin n, (x i : ℕ) = a) :
    ((avoidingParkingFunctions n S).filter P).card =
      ((avoidingParkingFunctions n S).filter fun x ↦ P x ∧
        (Finset.univ.filter fun i : Fin n ↦ (x i : ℕ) = a).card = 1).card +
      ((avoidingParkingFunctions n S).filter fun x ↦ P x ∧
        (Finset.univ.filter fun i : Fin n ↦ (x i : ℕ) = a).card = 2).card := by
  rw [← Finset.card_filter_add_card_filter_not (s := (avoidingParkingFunctions n S).filter P)
    (p := fun x ↦ (Finset.univ.filter fun i : Fin n ↦ (x i : ℕ) = a).card = 1)]
  congr 1; · congr 1; ext x; simp [and_assoc]
  · congr 1; ext x; simp only [Finset.mem_filter]
    refine ⟨fun ⟨⟨hxS, hP⟩, hne1⟩ ↦ ⟨hxS, hP, ?_⟩, fun ⟨hxS, hP, hc2⟩ ↦ ⟨⟨hxS, hP⟩, by omega⟩⟩
    have hle := card_val_eq_le_two x ((mem_avoidingParkingFunctions.mp hxS).2 pat111 h111S) a
    obtain ⟨i, hi⟩ := hpos x hxS hP
    have hpos_c : 0 < (Finset.univ.filter fun i : Fin n ↦ (x i : ℕ) = a).card :=
      Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩; omega

private lemma card_filter_eq_sum_fibers {α : Type*} (s : Finset α) (P : α → Prop)
    [DecidablePred P] (f : α → ℕ) (t : Finset ℕ) (ht : ∀ a ∈ s, P a → f a ∈ t)
    (hp : ∀ a ∈ s, f a ∈ t → P a) :
    (s.filter P).card = ∑ j ∈ t, (s.filter fun a ↦ f a = j).card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := t) fun a ha ↦
    Finset.mem_coe.mpr (ht a (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2)]
  refine Finset.sum_congr rfl fun j hj ↦ congrArg Finset.card (Finset.ext fun a ↦ ?_)
  simp only [Finset.mem_filter]
  exact ⟨fun ⟨⟨ha, _⟩, hfa⟩ ↦ ⟨ha, hfa⟩, fun ⟨ha, hfa⟩ ↦ ⟨⟨ha, hp a ha (hfa ▸ hj)⟩, hfa⟩⟩

end Helpers

/-! ### Theorem `\label{thm: 112-121}`: `{111, 112, 211}`, `{111, 112, 121}`, `{111, 211, 121}` -/

section Theorem112_121

private def mexTriple (mode : PairMode) : Set (List ℕ) :=
  match mode with | .ends => {pat111, pat112, pat211} | .tail => {pat111, pat112, pat121}

private lemma avoids_mexTriple_insertAt_gt (mode : PairMode) {m : ℕ} (p : Fin (m + 1))
    (y : Fin m → Fin m) :
    (∀ τ ∈ mexTriple mode, AvoidsList (insertAt p 0 (fun t ↦ (y t).succ)) τ) ↔
      ∀ τ ∈ mexTriple mode, AvoidsList y τ := by
  have hins : ∀ (τ : List ℕ), (∀ r : Fin τ.length, ∃ s, s ≠ r ∧ τ[s] ≤ τ[r]) →
      (AvoidsList (insertAt p 0 (fun t ↦ (y t).succ)) τ ↔ AvoidsList y τ) := fun τ hno ↦
    (avoidsList_insertAt_of_gt p 0 _ (fun _ ↦ Fin.succ_pos _) hno).trans
      (avoidsList_comp_strictMono_left (fun _ _ h ↦ Fin.succ_lt_succ_iff.mpr h) τ)
  cases mode <;> simp only [mexTriple, Set.mem_insert_iff, Set.mem_singleton_iff,
    forall_eq_or_imp, forall_eq] <;>
    rw [hins _ (by decide), hins _ (by decide), hins _ (by decide)]

private lemma avoids_mexTriple_pairInsert (mode : PairMode) {m : ℕ}
    (f : Fin m → Fin (m + 2)) (hf : StrictMono f) (hgt : ∀ v, (0 : Fin (m + 2)) < f v)
    {y : Fin m → Fin m} (hy : ∀ τ ∈ mexTriple mode, AvoidsList y τ) :
    ∀ τ ∈ mexTriple mode, AvoidsList (pairInsert mode 0 (f ∘ y)) τ := by
  have hcast : ∀ τ : List ℕ, AvoidsList (f ∘ y) τ ↔ AvoidsList y τ :=
    fun τ ↦ avoidsList_comp_strictMono_left hf τ
  cases mode <;> simp only [mexTriple, Set.mem_insert_iff, Set.mem_singleton_iff,
    forall_eq_or_imp, forall_eq] at hy ⊢
  · exact ⟨avoids_pat111_pairInsert .ends 0 f hf.injective y (fun t ↦ ne_of_gt (hgt _)) hy.1,
      avoids_pat112_pairInsert .ends 0 (f ∘ y) (fun t ↦ hgt _) ((hcast pat112).mpr hy.2.1),
      avoids_pat211_pairInsert_ends 0 (f ∘ y) (fun t ↦ hgt _) ((hcast pat211).mpr hy.2.2)⟩
  · exact ⟨avoids_pat111_pairInsert .tail 0 f hf.injective y (fun t ↦ ne_of_gt (hgt _)) hy.1,
      avoids_pat112_pairInsert .tail 0 (f ∘ y) (fun t ↦ hgt _) ((hcast pat112).mpr hy.2.1),
      avoids_pat121_pairInsert_tail 0 (f ∘ y) (fun t ↦ hgt _) ((hcast pat121).mpr hy.2.2)⟩

private lemma isPF_insertAt_succ {m : ℕ} (p : Fin (m + 1)) {y : Fin m → Fin m}
    (hy : IsParkingFunction y) : IsParkingFunction (insertAt p 0 (fun t ↦ (y t).succ)) := by
  rw [isParkingFunction_iff]; intro j; rw [card_filter_insertAt_le]
  simp only [Fin.zero_le, ↓reduceIte]
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
  · simp
  · have hsub : (Finset.univ.filter fun t : Fin m ↦ (y t).succ ≤ j'.succ) =
        Finset.univ.filter fun t : Fin m ↦ y t ≤ j' := by ext t; simp [Fin.succ_le_succ_iff]
    rw [hsub]; have hy' := isParkingFunction_iff.mp hy j'; simp only [Fin.val_succ]; omega

private lemma isPF_of_insertAt_succ {m : ℕ} (p : Fin (m + 1)) {x : Fin (m + 1) → Fin (m + 1)}
    (hx : IsParkingFunction x) (hxp : x p = 0) (hne0 : ∀ t : Fin m, x (p.succAbove t) ≠ 0) :
    IsParkingFunction fun t : Fin m ↦ (x (p.succAbove t)).pred (hne0 t) := by
  let y : Fin m → Fin m := fun t ↦ (x (p.succAbove t)).pred (hne0 t)
  change IsParkingFunction y; rw [isParkingFunction_iff]; intro j
  have hxeq : x = insertAt p 0 (fun t ↦ (y t).succ) :=
    eq_insertAt_iff.mpr ⟨hxp, funext fun t ↦ (Fin.succ_pred _ (hne0 t)).symm⟩
  have hcard := card_filter_insertAt_le p 0 (fun t ↦ (y t).succ) j.succ
  have hsub : (Finset.univ.filter fun t : Fin m ↦ (y t).succ ≤ j.succ) =
      Finset.univ.filter fun t : Fin m ↦ y t ≤ j := by ext t; simp [Fin.succ_le_succ_iff]
  have hx' := isParkingFunction_iff.mp hx j.succ
  rw [← hxeq, ite_eq_left_iff.mpr (fun h ↦ absurd (Fin.zero_le _) h), hsub] at hcard
  simp only [Fin.val_succ] at hx'; omega

theorem avoidingCount_eq_sum_pMex (S : Set (List ℕ)) {n : ℕ} (hn : 1 ≤ n) :
    avoidingCount n S = ∑ k ∈ Finset.Icc 1 n, pMex S n k := by
  rw [avoidingCount_def]; simp only [pMex_def]
  refine Finset.card_eq_sum_card_fiberwise fun x hx ↦ ?_
  simp only [Finset.mem_coe, mem_avoidingParkingFunctions] at hx
  rw [Finset.mem_coe, Finset.mem_Icc]
  exact ⟨one_le_mexPref_of_isParkingFunction hn hx.1, mexPref_le x⟩

theorem pMex_112_121_eq_211_121 (n k : ℕ) :
    pMex {pat111, pat112, pat121} n k = pMex {pat111, pat211, pat121} n k := by
  simp only [pMex_def]
  rw [← reverse_triple pat112 pat121 pat211 pat121 rfl rfl, card_avoiding_mexPref_reverse]

theorem avoidingCount_112_121_eq_211_121 (n : ℕ) :
    avoidingCount n {pat111, pat112, pat121} = avoidingCount n {pat111, pat211, pat121} := by
  rw [← reverse_triple pat112 pat121 pat211 pat121 rfl rfl, avoidingCount_reverse_set]

private lemma pMex_zero_eq_zero (S : Set (List ℕ)) {n : ℕ} (hn : 1 ≤ n) : pMex S n 0 = 0 := by
  rw [pMex_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x hx _; rw [mem_avoidingParkingFunctions] at hx
  have := one_le_mexPref_of_isParkingFunction hn hx.1; omega

private lemma pMex_gt_eq_zero (S : Set (List ℕ)) {n k : ℕ} (hk : n < k) : pMex S n k = 0 := by
  rw [pMex_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x _ _; have := mexPref_le x; omega

private lemma pMex_at_zero {S : Set (List ℕ)} (hne : ∀ τ ∈ S, τ ≠ []) (k : ℕ) :
    pMex S 0 k = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk; have hfilt : (avoidingParkingFunctions 0 S).filter (fun x ↦ mexPref x = 0) =
        avoidingParkingFunctions 0 S :=
      Finset.filter_eq_self.mpr fun x _ ↦ Nat.eq_zero_of_le_zero (mexPref_le x)
    rw [pMex_def, hfilt, ← avoidingCount_def, avoidingCount_zero S hne]; simp
  · simp only [hk, ↓reduceIte]; exact pMex_gt_eq_zero S (by omega)

theorem pMex_one_one {S : Set (List ℕ)}
    (hS : S ∈ ({ {pat111, pat112, pat211}, {pat111, pat112, pat121},
      {pat111, pat211, pat121} } : Set (Set (List ℕ)))) : pMex S 1 1 = 1 := by
  have hfilt : (avoidingParkingFunctions 1 S).filter (fun x ↦ mexPref x = 1) = {![0]} := by
    ext x; simp only [Finset.mem_filter, mem_avoidingParkingFunctions, Finset.mem_singleton]
    refine ⟨fun _ ↦ funext fun i ↦ by fin_cases i; exact Fin.eq_zero _, ?_⟩
    rintro rfl; refine ⟨⟨isParkingFunction_iff.mpr fun j ↦ by fin_cases j; decide, fun τ hτ ↦
      avoidsList_of_lt_length _ τ (by
        rcases hS with rfl | rfl | rfl <;> rcases hτ with rfl | rfl | rfl <;> simp)⟩,
      (mexPref_eq_iff _ 1).mpr ⟨fun j hj ↦ ⟨0, by simp; omega⟩,
        fun ⟨i, hi⟩ ↦ by fin_cases i; simp at hi⟩⟩
  rw [pMex_def, hfilt, Finset.card_singleton]

theorem pMex_self {S : Set (List ℕ)}
    (hS : S ∈ ({ {pat111, pat112, pat211}, {pat111, pat112, pat121},
      {pat111, pat211, pat121} } : Set (Set (List ℕ))))
    {n : ℕ} (_hn : 1 ≤ n) : pMex S n n = n.factorial := by
  have hrep : ∀ τ ∈ S, ∃ r s : Fin τ.length, r ≠ s ∧ τ[r] = τ[s] := by
    rcases hS with rfl | rfl | rfl <;> rintro τ (rfl | rfl | rfl) <;>
      first | exact ⟨0, 1, by decide, rfl⟩ | exact ⟨1, 2, by decide, rfl⟩ |
        exact ⟨0, 2, by decide, rfl⟩
  have hfilt : (avoidingParkingFunctions n S).filter (fun x ↦ mexPref x = n) =
      (avoidingParkingFunctions n S).filter Function.Injective := by
    ext x; simp only [Finset.mem_filter, and_congr_right_iff, mexPref_eq_iff]; intro _
    refine ⟨fun ⟨hsurj, _⟩ ↦ Finite.injective_iff_surjective.mpr fun j ↦
        let ⟨i, hi⟩ := hsurj j.1 j.isLt; ⟨i, Fin.ext hi⟩,
      fun hinj ↦ ⟨fun j hj ↦ let ⟨i, hi⟩ := Finite.injective_iff_surjective.mp hinj ⟨j, hj⟩
        ⟨i, congrArg Fin.val hi⟩, fun ⟨i, hi⟩ ↦ by have := (x i).isLt; omega⟩⟩
  rw [pMex_def, hfilt]; exact card_inj_avoiding S hrep n

private lemma card_singleZero_pMex (mode : PairMode) {n k : ℕ}
    (hn : 2 ≤ n) (hk1 : 1 < k) (hkn : k < n) :
    ((avoidingParkingFunctions n (mexTriple mode)).filter fun x ↦
        mexPref x = k ∧ (Finset.univ.filter fun i : Fin n ↦ (x i : ℕ) = 0).card = 1).card =
      n * pMex (mexTriple mode) (n - 1) (k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
  simp only [Nat.add_sub_cancel, pMex_def]
  suffices h : (Finset.univ ×ˢ (avoidingParkingFunctions m (mexTriple mode)).filter
        fun y ↦ mexPref y = k - 1 : Finset (Fin (m + 1) × (Fin m → Fin m))).card =
      ((avoidingParkingFunctions (m + 1) (mexTriple mode)).filter fun x ↦
        mexPref x = k ∧ (Finset.univ.filter fun i : Fin (m + 1) ↦ (x i : ℕ) = 0).card = 1).card by
    simpa [Finset.card_product] using h.symm
  let φ : Fin (m + 1) × (Fin m → Fin m) → (Fin (m + 1) → Fin (m + 1)) :=
    fun ⟨p, y⟩ ↦ insertAt p 0 (fun t ↦ (y t).succ)
  refine Finset.card_bij (fun p _ ↦ φ p) ?_ ?_ ?_
  · rintro ⟨p, y⟩ ha; simp only [Finset.mem_product, Finset.mem_univ, true_and,
      Finset.mem_filter, mem_avoidingParkingFunctions] at ha ⊢
    refine ⟨⟨isPF_insertAt_succ p ha.1.1, (avoids_mexTriple_insertAt_gt mode p y).mpr ha.1.2⟩,
      (mexPref_eq_iff _ k).mpr ⟨fun j hj ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩, ?_⟩
    · rcases Nat.eq_zero_or_pos j with rfl | hj0
      · exact ⟨p, by simp [φ]⟩
      · obtain ⟨t, ht⟩ := ((mexPref_eq_iff y (k - 1)).mp ha.2).1 (j - 1) (by omega)
        exact ⟨p.succAbove t, by simp [φ]; omega⟩
    · dsimp [φ] at hi; by_cases hip : i = p
      · subst hip; simp at hi; omega
      · obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq hip; rw [insertAt_apply_succAbove] at hi
        exact ((mexPref_eq_iff y (k - 1)).mp ha.2).2 ⟨t, by simp at hi; omega⟩
    · have hempty : (Finset.univ.filter fun t : Fin m ↦ ((y t).succ : ℕ) = 0) = ∅ := by simp
      dsimp only [φ]
      rw [card_filter_insertAt p 0 (fun t ↦ (y t).succ) (fun v ↦ (v : ℕ) = 0), hempty]; simp
  · rintro ⟨p₁, y₁⟩ _ ⟨p₂, y₂⟩ _ heq
    have hp : p₁ = p₂ := by_contra fun hne ↦ by
      obtain ⟨t, ht⟩ := Fin.exists_succAbove_eq (Ne.symm hne)
      have h1 := congrFun heq (p₁.succAbove t); dsimp only [φ] at h1
      rw [insertAt_apply_succAbove, ht, insertAt_apply_same] at h1; exact Fin.succ_ne_zero _ h1
    subst hp; exact Prod.ext rfl (funext fun t ↦
      Fin.succ_injective _ (congrFun (insertAt_right_injective p₁ 0 heq) t))
  · intro x hx; simp only [Finset.mem_filter, mem_avoidingParkingFunctions] at hx
    rcases hx with ⟨⟨hpf, hav⟩, hmex, hcard⟩; obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hcard
    have hxp : x p = 0 := Fin.ext
      (Finset.mem_filter.mp ((Finset.ext_iff.mp hp p).mpr (Finset.mem_singleton_self p))).2
    have hne0 : ∀ t : Fin m, x (p.succAbove t) ≠ 0 := fun t ht ↦ Fin.succAbove_ne p t
      (Finset.mem_singleton.mp
        (hp ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg Fin.val ht⟩))
    let y : Fin m → Fin m := fun t ↦ (x (p.succAbove t)).pred (hne0 t)
    have hcast : (fun t : Fin m ↦ (y t).succ) = x ∘ p.succAbove :=
      funext fun t ↦ Fin.succ_pred _ (hne0 t)
    refine ⟨⟨p, y⟩, ?_, by dsimp only [φ]; exact (eq_insertAt_iff.mpr ⟨hxp, hcast.symm⟩).symm⟩
    simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter,
      mem_avoidingParkingFunctions]
    refine ⟨⟨isPF_of_insertAt_succ p hpf hxp hne0, fun τ hτ ↦ ?_⟩, (mexPref_eq_iff _ _).mpr
      ⟨fun j hj ↦ ?_, fun ⟨t, ht⟩ ↦ ((mexPref_eq_iff x k).mp hmex).2 ⟨p.succAbove t, ?_⟩⟩⟩
    · rw [← avoidsList_comp_strictMono_left (fun _ _ h ↦ Fin.succ_lt_succ_iff.mpr h),
        show (Fin.succ ∘ y) = x ∘ p.succAbove from hcast]
      exact avoidsList_comp_strictMono (Fin.strictMono_succAbove p) (hav τ hτ)
    · obtain ⟨i, hi⟩ := ((mexPref_eq_iff x k).mp hmex).1 (j + 1) (by omega)
      obtain ⟨t, ht⟩ := Fin.exists_succAbove_eq
        (show i ≠ p from fun h ↦ by subst h; rw [hxp] at hi; simp at hi)
      exact ⟨t, by dsimp [y]; rw [ht, hi]; omega⟩
    · have := congrArg Fin.val (Fin.succ_pred (x (p.succAbove t)) (hne0 t))
      simp only [Fin.val_succ, y] at this ht ⊢; omega

private lemma card_doubleZero_pMex (mode : PairMode) {n k : ℕ}
    (hn : 2 ≤ n) (hk1 : 1 ≤ k) (hkn : k < n) :
    ((avoidingParkingFunctions n (mexTriple mode)).filter fun x ↦
        mexPref x = k ∧ (Finset.univ.filter fun i : Fin n ↦ (x i : ℕ) = 0).card = 2).card =
      ((avoidingParkingFunctions (n - 2) (mexTriple mode)).filter
        fun y ↦ k - 1 ≤ mexPref y).card := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; rw [show m + 2 - 2 = m by omega]
  let shiftUp : Fin m → Fin (m + 2) := fun v ↦
    if v.1 + 1 < k then ⟨v.1 + 1, by omega⟩ else ⟨v.1 + 2, by omega⟩
  have hshift_mono : StrictMono shiftUp := fun u v huv ↦ by
    dsimp [shiftUp]; split_ifs <;> simp only [Fin.lt_def] at huv ⊢ <;> omega
  have hshift_pos : ∀ v : Fin m, (0 : Fin (m + 2)) < shiftUp v := fun v ↦ by
    dsimp [shiftUp]; split_ifs <;> simp only [Fin.lt_def, Fin.val_zero] <;> omega
  let φ : (Fin m → Fin m) → (Fin (m + 2) → Fin (m + 2)) :=
    fun y ↦ pairInsert mode 0 (shiftUp ∘ y)
  refine (Finset.card_bij (fun y _ ↦ φ y) ?_ ?_ ?_).symm
  · intro y hy; simp only [Finset.mem_filter, mem_avoidingParkingFunctions] at hy ⊢
    refine ⟨⟨isParkingFunction_iff.mpr fun j ↦ ?_,
        avoids_mexTriple_pairInsert mode shiftUp hshift_mono hshift_pos hy.1.2⟩, ?_, ?_⟩
    · dsimp only [φ]; rw [card_filter_pairInsert_le]; simp only [Fin.zero_le, ↓reduceIte]
      by_cases hj0 : j.1 = 0 ∨ (j.1 = 1 ∧ k = 1)
      · omega
      · let jv := if j.1 < k then j.1 - 1 else if j.1 = k then k - 2 else j.1 - 2
        have hjlt : jv < m := by dsimp [jv]; split_ifs <;> omega
        have hc := Finset.card_le_card (s := Finset.univ.filter fun t : Fin m ↦ y t ≤ ⟨jv, hjlt⟩)
          (t := Finset.univ.filter fun t : Fin m ↦ (shiftUp ∘ y) t ≤ j) fun t ht ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def,
              Function.comp_apply, shiftUp] at ht ⊢
            dsimp only [jv] at ht; split_ifs at ht ⊢ <;> dsimp only [Fin.val_mk] at * <;> omega
        have hy' := isParkingFunction_iff.mp hy.1.1 ⟨jv, hjlt⟩
        have : j.1 + 1 ≤ 2 + (jv + 1) := by dsimp [jv]; split_ifs <;> omega
        dsimp only [Fin.val_mk] at hy'; omega
    · rw [mexPref_eq_iff]; refine ⟨fun j hj ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
      · rcases Nat.eq_zero_or_pos j with rfl | hj0
        · exact ⟨pairOuter mode m, by simp [φ, pairInsert_apply_outer]⟩
        · obtain ⟨t, ht⟩ := ((mexPref_eq_iff y (mexPref y)).mp rfl).1 (j - 1) (by omega)
          refine ⟨(pairOuter mode m).succAbove ((Fin.last m).succAbove t), ?_⟩
          dsimp [φ]; rw [pairInsert_apply_rest]; dsimp [shiftUp]; split_ifs <;> dsimp <;> omega
      · dsimp [φ] at hi; rcases pairInsert_cases (mode := mode) i with rfl | rfl | ⟨t, rfl⟩
        · rw [pairInsert_apply_outer] at hi; simp at hi; omega
        · rw [pairInsert_apply_inner] at hi; simp at hi; omega
        · rw [pairInsert_apply_rest] at hi; dsimp [shiftUp] at hi
          split_ifs at hi <;> dsimp at hi <;> omega
    · have h0 : (Finset.univ.filter fun t : Fin m ↦ ((shiftUp ∘ y) t : ℕ) = 0) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun t _ ↦ Nat.ne_of_gt (Fin.lt_def.mp (hshift_pos (y t)))
      dsimp only [φ]; rw [card_filter_pairInsert mode 0 (shiftUp ∘ y) (fun v ↦ (v : ℕ) = 0),
        h0, Finset.card_empty]; simp
  · exact fun _ _ _ _ heq ↦ funext fun t ↦
      hshift_mono.injective (congrFun (pairInsert_injective mode 0 heq) t)
  · intro x hx; simp only [Finset.mem_filter, mem_avoidingParkingFunctions] at hx
    rcases hx with ⟨⟨hpf, hav⟩, hmex, hcard⟩
    have hcard0 : (Finset.univ.filter fun i : Fin (m + 2) ↦ x i = 0).card = 2 := by
      simpa only [Fin.ext_iff, Fin.val_zero] using hcard
    obtain ⟨hx1, hx2, hgt⟩ := extract_pair_of_ge mode (fun i ↦ Fin.zero_le (x i)) hcard0
      (hav pat112 (by cases mode <;> exact Or.inr (Or.inl rfl)))
      ⟨fun hm' ↦ hav pat211 (hm' ▸ Or.inr (Or.inr rfl)),
       fun hm' ↦ hav pat121 (hm' ▸ Or.inr (Or.inr rfl))⟩
    have hm := (mexPref_eq_iff x k).mp hmex; have hxeq := eq_pairInsert_of mode 0 x hx1 hx2
    let w : Fin m → Fin (m + 2) :=
      fun t ↦ x ((pairOuter mode m).succAbove ((Fin.last m).succAbove t))
    have hrest : ∀ t : Fin m, (w t : ℕ) ≠ 0 ∧ (w t : ℕ) ≠ k := fun t ↦
      ⟨Nat.ne_of_gt (Fin.lt_def.mp (hgt t)), fun h ↦ hm.2 ⟨_, h⟩⟩
    let y : Fin m → Fin m := fun t ↦
      if hw : (w t).1 < k then ⟨(w t).1 - 1, by have := hkn; have := t.isLt; omega⟩
      else ⟨(w t).1 - 2, by have := hrest t; have := (w t).isLt; omega⟩
    have hy_shift : shiftUp ∘ y = w := funext fun t ↦ by
      have hr := hrest t; have hlt := (w t).isLt; dsimp only [Function.comp_apply, shiftUp, y]
      split_ifs <;> dsimp only [Fin.val_mk] at * <;> (ext; dsimp only [Fin.val_mk]; omega)
    have hfind : ∀ s : ℕ, 1 ≤ s → s < k → ∃ t : Fin m, (w t).1 = s := fun s hs1 hsk ↦ by
      obtain ⟨i, hi⟩ := hm.1 s hsk
      obtain ⟨u, hu⟩ := Fin.exists_succAbove_eq
        (show i ≠ pairOuter mode m from fun h ↦ by subst h; rw [hx1] at hi; simp at hi; omega)
      obtain ⟨t, ht⟩ := Fin.exists_succAbove_eq
        (show u ≠ Fin.last m from fun h ↦ by subst h; rw [← hu, hx2] at hi; simp at hi; omega)
      exact ⟨t, by dsimp only [w]; rw [ht, hu, hi]⟩
    refine ⟨y, ?_, (congrArg (pairInsert mode 0) hy_shift).trans hxeq.symm⟩
    simp only [Finset.mem_filter, mem_avoidingParkingFunctions]
    refine ⟨⟨isParkingFunction_iff.mpr fun j ↦ ?_, fun τ hτ ↦ ?_⟩, ?_⟩
    · by_cases hj : j.1 + 1 < k
      · have hsub : Finset.range (j.1 + 1) ⊆
            (Finset.univ.filter fun t : Fin m ↦ y t ≤ j).image (fun t ↦ (y t).1) := fun s hs ↦ by
          have hs' : s < j.1 + 1 := Finset.mem_range.mp hs
          obtain ⟨t, hwt⟩ := hfind (s + 1) (by omega) (by omega)
          have hwk : (w t).1 < k := by omega
          have hyt : (y t).1 = s := by simp only [y, hwk, ↓reduceDIte, Fin.val_mk]; omega
          exact Finset.mem_image.mpr
            ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.le_def.mpr (by omega)⟩, hyt⟩
        exact le_trans (Finset.card_range (j.1 + 1) ▸ Finset.card_le_card hsub)
          (Finset.card_image_le (f := fun t ↦ (y t).1))
      · have hpf' := isParkingFunction_iff.mp hpf ⟨j.1 + 2, by omega⟩
        have hcard_x := card_filter_pairInsert_le mode 0 (shiftUp ∘ y) ⟨j.1 + 2, by omega⟩
        rw [(congrArg (pairInsert mode 0) hy_shift).trans hxeq.symm, hy_shift] at hcard_x
        have hsub : (Finset.univ.filter fun t : Fin m ↦ w t ≤ ⟨j.1 + 2, by omega⟩) =
            Finset.univ.filter fun t : Fin m ↦ y t ≤ j := by
          ext t; have := hrest t; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            Fin.le_def, y]; split_ifs <;> dsimp only [Fin.val_mk] <;> omega
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (Fin.zero_le _) h, hsub] at hcard_x
        dsimp only at hpf'; omega
    · rw [← avoidsList_comp_strictMono_left hshift_mono, hy_shift]
      exact avoidsList_comp_strictMono (strictMono_pairRest mode m) (hav τ hτ)
    · by_contra hlt; obtain ⟨t, hwt⟩ := hfind (mexPref y + 1) (by omega) (by omega)
      have hw_lt : (w t).1 < k := by have := not_le.mp hlt; omega
      have hyt : (y t).1 = (w t).1 - 1 := by simp only [y, hw_lt, ↓reduceDIte, Fin.val_mk]
      exact ((mexPref_eq_iff y (mexPref y)).mp rfl).2 ⟨t, by omega⟩

private lemma pMex_eq_avoidingCount_sub_two_aux (mode : PairMode) {n : ℕ} (hn : 2 ≤ n) :
    pMex (mexTriple mode) n 1 = avoidingCount (n - 2) (mexTriple mode) := by
  have hsplit : pMex (mexTriple mode) n 1 =
      ((avoidingParkingFunctions n (mexTriple mode)).filter fun x ↦
        mexPref x = 1 ∧ (Finset.univ.filter fun i : Fin n ↦ (x i : ℕ) = 0).card = 2).card := by
    rw [pMex_def]; congr 1; ext x; simp only [Finset.mem_filter, mem_avoidingParkingFunctions,
      and_assoc]
    refine ⟨fun ⟨hpf, hav, hmex⟩ ↦ ⟨hpf, hav, hmex, ?_⟩, fun ⟨a, b, c, _⟩ ↦ ⟨a, b, c⟩⟩
    have hge2 := le_trans (isParkingFunction_iff.mp hpf ⟨1, hn⟩) <| Finset.card_le_card
      (t := Finset.univ.filter fun i : Fin n ↦ (x i : ℕ) = 0) fun i hi ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def] at hi ⊢
        have : (x i : ℕ) ≠ 1 := fun h ↦ ((mexPref_eq_iff x 1).mp hmex).2 ⟨i, h⟩; omega
    have hle2 := card_val_eq_le_two x (hav pat111 (by cases mode <;> simp [mexTriple])) 0
    dsimp at hge2; omega
  rw [hsplit, card_doubleZero_pMex mode hn le_rfl (by omega), Nat.sub_self, avoidingCount_def]
  congr 2; ext y; simp

theorem pMex_eq_avoidingCount_sub_two {S : Set (List ℕ)}
    (hS : S ∈ ({ {pat111, pat112, pat211}, {pat111, pat112, pat121},
      {pat111, pat211, pat121} } : Set (Set (List ℕ))))
    {n : ℕ} (hn : 2 ≤ n) : pMex S n 1 = avoidingCount (n - 2) S := by
  rcases hS with rfl | rfl | rfl
  · exact pMex_eq_avoidingCount_sub_two_aux .ends hn
  · exact pMex_eq_avoidingCount_sub_two_aux .tail hn
  · rw [← pMex_112_121_eq_211_121, ← avoidingCount_112_121_eq_211_121]
    exact pMex_eq_avoidingCount_sub_two_aux .tail hn

private lemma pMex_rec_aux (mode : PairMode) {n k : ℕ}
    (hn : 2 ≤ n) (hk1 : 1 < k) (hkn : k < n) :
    pMex (mexTriple mode) n k = n * pMex (mexTriple mode) (n - 1) (k - 1) +
      ∑ j ∈ Finset.Icc (k - 1) (n - 2), pMex (mexTriple mode) (n - 2) j := by
  rw [pMex_def, card_filter_one_or_two (by cases mode <;> simp [mexTriple])
      (fun x ↦ mexPref x = k) 0 (fun x _ hm ↦ ((mexPref_eq_iff x k).mp hm).1 0 (by omega)),
    card_singleZero_pMex mode hn hk1 hkn, card_doubleZero_pMex mode hn (by omega) hkn]
  congr 1; simp only [pMex_def]
  exact card_filter_eq_sum_fibers _ _ mexPref (Finset.Icc (k - 1) (n - 2))
    (fun y _ hy ↦ Finset.mem_Icc.mpr ⟨hy, mexPref_le y⟩) fun _ _ hy ↦ (Finset.mem_Icc.mp hy).1

theorem pMex_rec {S : Set (List ℕ)}
    (hS : S ∈ ({ {pat111, pat112, pat211}, {pat111, pat112, pat121},
      {pat111, pat211, pat121} } : Set (Set (List ℕ))))
    {n k : ℕ} (hn : 2 ≤ n) (hk1 : 1 < k) (hkn : k < n) :
    pMex S n k = n * pMex S (n - 1) (k - 1) +
      ∑ j ∈ Finset.Icc (k - 1) (n - 2), pMex S (n - 2) j := by
  rcases hS with rfl | rfl | rfl
  · exact pMex_rec_aux .ends hn hk1 hkn
  · exact pMex_rec_aux .tail hn hk1 hkn
  · simp only [← pMex_112_121_eq_211_121]; exact pMex_rec_aux .tail hn hk1 hkn

theorem pMex_112_211_eq_112_121 (n k : ℕ) :
    pMex {pat111, pat112, pat211} n k = pMex {pat111, pat112, pat121} n k := by
  have hall : ∀ m : ℕ, (∀ r : ℕ, pMex {pat111, pat112, pat211} m r =
        pMex {pat111, pat112, pat121} m r) ∧
      avoidingCount m {pat111, pat112, pat211} = avoidingCount m {pat111, pat112, pat121} := by
    intro m; induction m using Nat.strong_induction_on with | ind m ih =>
      have hc : ∀ r, pMex {pat111, pat112, pat211} m r = pMex {pat111, pat112, pat121} m r := by
        intro r; rcases m with _ | _ | m
        · rw [pMex_at_zero (by simp) r, pMex_at_zero (by simp) r]
        · rcases lt_trichotomy r 1 with hr0 | rfl | hr1
          · rw [show r = 0 by omega, pMex_zero_eq_zero _ le_rfl, pMex_zero_eq_zero _ le_rfl]
          · rw [pMex_one_one (by simp), pMex_one_one (by simp)]
          · rw [pMex_gt_eq_zero _ hr1, pMex_gt_eq_zero _ hr1]
        · set n := m + 2; rcases lt_trichotomy r 1 with hr0 | rfl | hr1
          · rw [show r = 0 by omega, pMex_zero_eq_zero _ (by omega), pMex_zero_eq_zero _ (by omega)]
          · rw [pMex_eq_avoidingCount_sub_two (by simp) (by omega),
              pMex_eq_avoidingCount_sub_two (by simp) (by omega), (ih (n - 2) (by omega)).2]
          · rcases lt_trichotomy r n with hrn | rfl | hrn
            · rw [pMex_rec (by simp) (by omega) hr1 hrn, pMex_rec (by simp) (by omega) hr1 hrn,
                (ih (n - 1) (by omega)).1 (r - 1)]
              exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ (ih (n - 2) (by omega)).1 j)
            · rw [pMex_self (by simp) (by omega), pMex_self (by simp) (by omega)]
            · rw [pMex_gt_eq_zero _ hrn, pMex_gt_eq_zero _ hrn]
      refine ⟨hc, ?_⟩; cases m with
      | zero => simp [avoidingCount_zero]
      | succ k =>
        rw [avoidingCount_eq_sum_pMex _ (by omega), avoidingCount_eq_sum_pMex _ (by omega)]
        exact Finset.sum_congr rfl fun r _ ↦ hc r
  exact (hall n).1 k

theorem avoidingCount_112_211_eq_112_121 (n : ℕ) :
    avoidingCount n {pat111, pat112, pat211} = avoidingCount n {pat111, pat112, pat121} := by
  cases n with
  | zero => simp [avoidingCount_zero]
  | succ m =>
    rw [avoidingCount_eq_sum_pMex _ (by omega), avoidingCount_eq_sum_pMex _ (by omega)]
    exact Finset.sum_congr rfl fun k _ ↦ pMex_112_211_eq_112_121 (m + 1) k

theorem avoidingCount_112_211_eq_211_121 (n : ℕ) :
    avoidingCount n {pat111, pat112, pat211} = avoidingCount n {pat111, pat211, pat121} :=
  (avoidingCount_112_211_eq_112_121 n).trans (avoidingCount_112_121_eq_211_121 n)

end Theorem112_121

/-! ### Theorem `\label{thm: 122-221}`: `{111, 122, 221}`, `{111, 212, 221}`, `{111, 212, 122}` -/

section Theorem122_221

private def maxTriple (mode : PairMode) : Set (List ℕ) :=
  match mode with | .ends => {pat111, pat122, pat221} | .tail => {pat111, pat212, pat221}

private lemma avoids_maxTriple_insertAt_lt (mode : PairMode) {m : ℕ} (p a : Fin (m + 1))
    (y : Fin m → Fin m) (hy : ∀ t, Fin.castSucc (y t) < a) :
    (∀ τ ∈ maxTriple mode, AvoidsList (insertAt p a (Fin.castSucc ∘ y)) τ) ↔
      ∀ τ ∈ maxTriple mode, AvoidsList y τ := by
  have hins : ∀ (τ : List ℕ), (∀ r : Fin τ.length, ∃ s, s ≠ r ∧ τ[r] ≤ τ[s]) →
      (AvoidsList (insertAt p a (Fin.castSucc ∘ y)) τ ↔ AvoidsList y τ) := fun τ hno ↦
    (avoidsList_insertAt_of_lt p a _ hy hno).trans
      (avoidsList_comp_strictMono_left Fin.strictMono_castSucc τ)
  cases mode <;> simp only [maxTriple, Set.mem_insert_iff, Set.mem_singleton_iff,
    forall_eq_or_imp, forall_eq] <;>
    rw [hins _ (by decide), hins _ (by decide), hins _ (by decide)]

private lemma avoids_maxTriple_pairInsert (mode : PairMode) {m : ℕ} (a : Fin (m + 2))
    (f : Fin m → Fin (m + 2)) (hf : StrictMono f) {y : Fin m → Fin m}
    (hlt : ∀ t, f (y t) < a) (hy : ∀ τ ∈ maxTriple mode, AvoidsList y τ) :
    ∀ τ ∈ maxTriple mode, AvoidsList (pairInsert mode a (f ∘ y)) τ := by
  have hcast : ∀ τ : List ℕ, AvoidsList (f ∘ y) τ ↔ AvoidsList y τ :=
    fun τ ↦ avoidsList_comp_strictMono_left hf τ
  have hdual : ∀ {σ₁ σ₂ : List ℕ} (hlen : σ₁.length = σ₂.length),
      (∀ r s : Fin σ₁.length, σ₁[r] < σ₁[s] ↔ σ₂[(s.cast hlen).1] < σ₂[(r.cast hlen).1]) →
      (AvoidsList (OrderDual.toDual ∘ f ∘ y) σ₁ →
        AvoidsList (OrderDual.toDual ∘ pairInsert mode a (f ∘ y)) σ₁) →
      AvoidsList y σ₂ → AvoidsList (pairInsert mode a (f ∘ y)) σ₂ :=
    fun hlen hflip himp hyσ ↦ (avoidsList_toDual_iff hlen hflip).mp <|
      himp ((avoidsList_toDual_iff hlen hflip).mpr ((hcast _).mpr hyσ))
  have hltD : ∀ t, OrderDual.toDual a < OrderDual.toDual ((f ∘ y) t) :=
    fun t ↦ OrderDual.toDual_lt_toDual.mpr (hlt t)
  cases mode <;> simp only [maxTriple, Set.mem_insert_iff, Set.mem_singleton_iff,
    forall_eq_or_imp, forall_eq] at hy ⊢
  · exact ⟨avoids_pat111_pairInsert .ends a f hf.injective y (fun t ↦ ne_of_lt (hlt t)) hy.1,
      hdual (σ₁ := pat211) rfl (by decide) (avoids_pat211_pairInsert_ends _ _ hltD) hy.2.1,
      hdual (σ₁ := pat112) rfl (by decide) (avoids_pat112_pairInsert .ends _ _ hltD) hy.2.2⟩
  · exact ⟨avoids_pat111_pairInsert .tail a f hf.injective y (fun t ↦ ne_of_lt (hlt t)) hy.1,
      hdual (σ₁ := pat121) rfl (by decide) (avoids_pat121_pairInsert_tail _ _ hltD) hy.2.1,
      hdual (σ₁ := pat112) rfl (by decide) (avoids_pat112_pairInsert .tail _ _ hltD) hy.2.2⟩

private lemma isPF_insertAt_max {m : ℕ} (p a : Fin (m + 1)) {y : Fin m → Fin m}
    (hy : IsParkingFunction y) (hlt : ∀ t, Fin.castSucc (y t) < a) :
    IsParkingFunction (insertAt p a (Fin.castSucc ∘ y)) := by
  rw [isParkingFunction_iff]; intro j; rw [card_filter_insertAt_le]
  by_cases hja : a ≤ j
  · have hall : (Finset.univ.filter fun t : Fin m ↦ (Fin.castSucc ∘ y) t ≤ j) = Finset.univ :=
      Finset.filter_eq_self.mpr fun t _ ↦ le_of_lt (lt_of_lt_of_le (hlt t) hja)
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hja h, hall, Finset.card_univ, Fintype.card_fin]
    have := j.isLt; omega
  · have hjm : j.1 < m := lt_of_lt_of_le (not_le.mp hja) (Nat.le_of_lt_succ a.isLt)
    have hsub : (Finset.univ.filter fun t : Fin m ↦ (Fin.castSucc ∘ y) t ≤ j) =
        Finset.univ.filter fun t : Fin m ↦ y t ≤ ⟨j.1, hjm⟩ := by ext t; simp [Fin.le_def]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hja, hsub]
    have hy' := isParkingFunction_iff.mp hy ⟨j.1, hjm⟩; dsimp at hy'; omega

private lemma isPF_of_insertAt_max {m : ℕ} (p a : Fin (m + 1)) {x : Fin (m + 1) → Fin (m + 1)}
    (hx : IsParkingFunction x) (hxp : x p = a) (hlt : ∀ t : Fin m, x (p.succAbove t) < a) :
    IsParkingFunction fun t : Fin m ↦
      (⟨(x (p.succAbove t)).1,
        lt_of_lt_of_le (Fin.lt_def.mp (hlt t)) (Nat.le_of_lt_succ a.isLt)⟩ : Fin m) := by
  let y : Fin m → Fin m := fun t ↦
    ⟨(x (p.succAbove t)).1, lt_of_lt_of_le (Fin.lt_def.mp (hlt t)) (Nat.le_of_lt_succ a.isLt)⟩
  change IsParkingFunction y; rw [isParkingFunction_iff]; intro j
  by_cases hja : a.1 ≤ j.1
  · rw [Finset.filter_eq_self.mpr fun t _ ↦ Fin.le_def.mpr
      (by have := Fin.lt_def.mp (hlt t); dsimp [y]; omega), Finset.card_univ, Fintype.card_fin]
    have := j.isLt; omega
  · have hcast : Fin.castSucc ∘ y = x ∘ p.succAbove := funext fun t ↦ Fin.ext rfl
    have hcard := card_filter_insertAt_le p a (Fin.castSucc ∘ y) j.castSucc
    have hsub : (Finset.univ.filter fun t : Fin m ↦ (Fin.castSucc ∘ y) t ≤ j.castSucc) =
        Finset.univ.filter fun t : Fin m ↦ y t ≤ j := by ext t; simp [Fin.le_def, y]
    have hx' := isParkingFunction_iff.mp hx j.castSucc
    have hpx : insertAt p a (Fin.castSucc ∘ y) = x :=
      (eq_insertAt_iff.mpr ⟨hxp, hcast.symm⟩).symm
    rw [hpx, ite_eq_right_iff.mpr fun h ↦ absurd (Fin.le_def.mp h) hja, zero_add, hsub] at hcard
    dsimp only [Fin.val_castSucc] at hx'; omega

theorem avoidingCount_zero_maxTriple {S : Set (List ℕ)}
    (hS : S ∈ ({ {pat111, pat122, pat221}, {pat111, pat212, pat221},
      {pat111, pat212, pat122} } : Set (Set (List ℕ)))) : avoidingCount 0 S = 1 :=
  avoidingCount_zero S fun τ hτ ↦ by
    rcases hS with rfl | rfl | rfl <;> rcases hτ with rfl | rfl | rfl <;> decide

theorem pMax_zero_zero {S : Set (List ℕ)}
    (hS : S ∈ ({ {pat111, pat122, pat221}, {pat111, pat212, pat221},
      {pat111, pat212, pat122} } : Set (Set (List ℕ)))) : pMax S 0 0 = 1 := by
  have hfilt : (avoidingParkingFunctions 0 S).filter (fun x ↦ maxEntry x = 0) =
      avoidingParkingFunctions 0 S := Finset.filter_eq_self.mpr fun x _ ↦ maxEntry_zero x
  rw [pMax_def, hfilt, ← avoidingCount_def, avoidingCount_zero_maxTriple hS]

private lemma pMax_at_zero {S : Set (List ℕ)}
    (hS : S ∈ ({ {pat111, pat122, pat221}, {pat111, pat212, pat221},
      {pat111, pat212, pat122} } : Set (Set (List ℕ)))) (k : ℕ) :
    pMax S 0 k = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk; simp [pMax_zero_zero hS]
  · simp only [hk, ↓reduceIte]; rw [pMax_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _ hmax; exact hk (hmax ▸ maxEntry_zero x)

theorem avoidingCount_eq_sum_pMax (S : Set (List ℕ)) {n : ℕ} (hn : 1 ≤ n) :
    avoidingCount n S = ∑ k ∈ Finset.Icc 1 n, pMax S n k := by
  rw [avoidingCount_def]; simp only [pMax_def]
  refine Finset.card_eq_sum_card_fiberwise fun x _ ↦ ?_
  rw [Finset.mem_coe, Finset.mem_Icc]; exact ⟨maxEntry_pos hn x, maxEntry_le x⟩

theorem pMax_212_221_eq_212_122 (n k : ℕ) :
    pMax {pat111, pat212, pat221} n k = pMax {pat111, pat212, pat122} n k := by
  simp only [pMax_def]
  rw [← reverse_triple pat212 pat221 pat212 pat122 rfl rfl, card_avoiding_maxEntry_reverse]

theorem avoidingCount_212_221_eq_212_122 (n : ℕ) :
    avoidingCount n {pat111, pat212, pat221} = avoidingCount n {pat111, pat212, pat122} := by
  rw [← reverse_triple pat212 pat221 pat212 pat122 rfl rfl, avoidingCount_reverse_set]

theorem pMax_eq_zero_of_outside {S : Set (List ℕ)}
    (hS : S ∈ ({ {pat111, pat122, pat221}, {pat111, pat212, pat221},
      {pat111, pat212, pat122} } : Set (Set (List ℕ))))
    {n k : ℕ} (hk : k < (n + 1) / 2 ∨ n < k) : pMax S n k = 0 := by
  rw [pMax_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x hx hmax; rw [mem_avoidingParkingFunctions] at hx
  rcases hk with hlow | hhi
  · have hm := (maxEntry_eq_iff (by omega) x k).mp hmax
    have h111 := hx.2 pat111 (by rcases hS with rfl | rfl | rfl <;> exact Or.inl rfl)
    have hsum : n = ∑ j ∈ Finset.range k,
        (Finset.univ.filter fun i : Fin n ↦ (x i : ℕ) = j).card := by
      rw [← Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin n)))
        (t := Finset.range k) (f := fun i ↦ (x i : ℕ)), Finset.card_univ, Fintype.card_fin]
      intro i _; exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by have := hm.2 i; dsimp; omega))
    have hle := Finset.sum_le_sum (s := Finset.range k)
      fun j (_ : j ∈ Finset.range k) ↦ card_val_eq_le_two x h111 j
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at hle; omega
  · have := maxEntry_le x; omega

private lemma no_max_pat (τ : List ℕ)
    (hτ : τ ∈ ({pat111, pat122, pat221, pat212} : Set (List ℕ))) :
    ∀ r : Fin τ.length, ∃ s, s ≠ r ∧ τ[r] ≤ τ[s] := by
  rcases hτ with rfl | rfl | rfl | rfl <;> decide

private lemma card_singleMax_gen (S : Set (List ℕ))
    (hno : ∀ τ ∈ S, ∀ r : Fin τ.length, ∃ s, s ≠ r ∧ τ[r] ≤ τ[s])
    {m k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m + 1) :
    ((avoidingParkingFunctions (m + 1) S).filter fun x ↦ maxEntry x = k ∧
        (Finset.univ.filter fun i : Fin (m + 1) ↦ (x i : ℕ) = k - 1).card = 1).card =
      (m + 1) * ((avoidingParkingFunctions m S).filter fun y ↦ maxEntry y < k).card := by
  suffices h : (Finset.univ ×ˢ (avoidingParkingFunctions m S).filter fun y ↦ maxEntry y < k :
        Finset (Fin (m + 1) × (Fin m → Fin m))).card =
      ((avoidingParkingFunctions (m + 1) S).filter fun x ↦ maxEntry x = k ∧
        (Finset.univ.filter fun i : Fin (m + 1) ↦ (x i : ℕ) = k - 1).card = 1).card by
    simpa [Finset.card_product] using h.symm
  let a : Fin (m + 1) := ⟨k - 1, by omega⟩
  let φ : Fin (m + 1) × (Fin m → Fin m) → (Fin (m + 1) → Fin (m + 1)) :=
    fun ⟨p, y⟩ ↦ insertAt p a (Fin.castSucc ∘ y)
  have hlt_of : ∀ y : Fin m → Fin m, maxEntry y < k → ∀ t : Fin m, Fin.castSucc (y t) < a :=
    fun y hy t ↦ Fin.lt_def.mpr (by
      have := ((maxEntry_eq_iff (by have := t.isLt; omega) y (maxEntry y)).mp rfl).2 t
      dsimp [a]; omega)
  refine Finset.card_bij (fun p _ ↦ φ p) ?_ ?_ ?_
  · rintro ⟨p, y⟩ ha; simp only [Finset.mem_product, Finset.mem_univ, true_and,
      Finset.mem_filter, mem_avoidingParkingFunctions] at ha ⊢
    have hlt_y := hlt_of y ha.2
    refine ⟨⟨isPF_insertAt_max p a ha.1.1 hlt_y, fun τ hτ ↦
        (avoidsList_insertAt_of_lt p a _ hlt_y (hno τ hτ)).mpr
          ((avoidsList_comp_strictMono_left Fin.strictMono_castSucc τ).mpr
            (ha.1.2 τ hτ))⟩, ?_, ?_⟩
    · refine (maxEntry_eq_iff (Nat.succ_pos m) _ k).mpr ⟨⟨p, by simp [φ, a]; omega⟩, fun i ↦ ?_⟩
      by_cases hi : i = p
      · subst hi; simp [φ, a]; omega
      · obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq hi
        have := Fin.lt_def.mp (hlt_y t); dsimp only [φ]
        rw [insertAt_apply_succAbove, Function.comp_apply]; dsimp only [a] at *; omega
    · dsimp only [φ]; rw [card_filter_insertAt _ _ _ (fun v : Fin (m + 1) ↦ (v : ℕ) = k - 1),
        Finset.filter_eq_empty_iff.mpr fun t _ ↦ by
          have := Fin.lt_def.mp (hlt_y t); simp [a] at *; omega, Finset.card_empty]; simp [a]
  · rintro ⟨p₁, y₁⟩ ha₁ ⟨p₂, y₂⟩ _ heq
    simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter] at ha₁
    have hp : p₁ = p₂ := by_contra fun hne ↦ by
      obtain ⟨t, ht⟩ := Fin.exists_succAbove_eq (Ne.symm hne)
      have h1 := congrFun heq (p₁.succAbove t); dsimp only [φ] at h1
      rw [insertAt_apply_succAbove, Function.comp_apply, ht, insertAt_apply_same] at h1
      exact (ne_of_lt (hlt_of y₁ ha₁.2 t)) h1
    subst hp; exact Prod.ext rfl (funext fun t ↦ Fin.castSucc_injective _
      (congrFun (insertAt_right_injective p₁ a heq) t))
  · intro x hx; simp only [Finset.mem_filter, mem_avoidingParkingFunctions] at hx
    rcases hx with ⟨⟨hpf, hav⟩, hmax, hcard⟩; obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hcard
    have hxp : x p = a := Fin.ext
      (Finset.mem_filter.mp ((Finset.ext_iff.mp hp p).mpr (Finset.mem_singleton_self p))).2
    have hm := (maxEntry_eq_iff (Nat.succ_pos m) x k).mp hmax
    have hlt_rest : ∀ t : Fin m, x (p.succAbove t) < a := fun t ↦ by
      have hle := hm.2 (p.succAbove t)
      have hne : (x (p.succAbove t) : ℕ) ≠ k - 1 := fun heq ↦ Fin.succAbove_ne p t
        (Finset.mem_singleton.mp (hp ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩))
      exact Fin.lt_def.mpr (by dsimp [a]; omega)
    let y : Fin m → Fin m := fun t ↦ ⟨(x (p.succAbove t)).1,
      lt_of_lt_of_le (Fin.lt_def.mp (hlt_rest t)) (Nat.le_of_lt_succ a.isLt)⟩
    have hcast : Fin.castSucc ∘ y = x ∘ p.succAbove := funext fun t ↦ Fin.ext rfl
    refine ⟨⟨p, y⟩, ?_, by dsimp only [φ]; exact (eq_insertAt_iff.mpr ⟨hxp, hcast.symm⟩).symm⟩
    simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter,
      mem_avoidingParkingFunctions]
    refine ⟨⟨isPF_of_insertAt_max p a hpf hxp hlt_rest, fun τ hτ ↦ ?_⟩, ?_⟩
    · rw [← avoidsList_comp_strictMono_left Fin.strictMono_castSucc, hcast]
      exact avoidsList_comp_strictMono (Fin.strictMono_succAbove p) (hav τ hτ)
    · rcases Nat.eq_zero_or_pos m with rfl | hm0
      · rw [maxEntry_zero]; omega
      · obtain ⟨⟨t, ht⟩, _⟩ := (maxEntry_eq_iff hm0 y (maxEntry y)).mp rfl
        have hlt := Fin.lt_def.mp (hlt_rest t); have ha' : a.1 = k - 1 := rfl
        rw [show (y t).1 = (x (p.succAbove t)).1 from rfl] at ht; omega

theorem pMax_diag {S : Set (List ℕ)}
    (hS : S ∈ ({ {pat111, pat122, pat221}, {pat111, pat212, pat221},
      {pat111, pat212, pat122} } : Set (Set (List ℕ))))
    {n : ℕ} (hn : 1 ≤ n) : pMax S n n = n * avoidingCount (n - 1) S := by
  have hno : ∀ τ ∈ S, ∀ r : Fin τ.length, ∃ s, s ≠ r ∧ τ[r] ≤ τ[s] := fun τ hτ ↦
    no_max_pat τ (by rcases hS with rfl | rfl | rfl <;> rcases hτ with rfl | rfl | rfl <;> simp)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [Nat.add_sub_cancel, pMax_def, avoidingCount_def]
  have hfilt1 : (avoidingParkingFunctions (m + 1) S).filter (fun x ↦ maxEntry x = m + 1) =
      (avoidingParkingFunctions (m + 1) S).filter fun x ↦ maxEntry x = m + 1 ∧
        (Finset.univ.filter fun i : Fin (m + 1) ↦ (x i : ℕ) = m).card = 1 := by
    ext x; simp only [Finset.mem_filter, mem_avoidingParkingFunctions]
    refine ⟨fun ⟨hx, hmax⟩ ↦ ⟨hx, hmax, ?_⟩, fun ⟨hx, hmax, _⟩ ↦ ⟨hx, hmax⟩⟩
    obtain ⟨⟨p, hp⟩, _⟩ := (maxEntry_eq_iff (Nat.succ_pos m) x (m + 1)).mp hmax
    have hlt_rest : ∀ t : Fin m, (x (p.succAbove t) : ℕ) < m := fun t ↦ by_contra fun hge ↦ by
      have hmt := t.isLt
      have hxt : (x (p.succAbove t) : ℕ) = m := by have := (x (p.succAbove t)).isLt; omega
      have hpf' := isParkingFunction_iff.mp hx.1 ⟨m - 1, by omega⟩
      have hle := Finset.card_le_card
        (s := Finset.univ.filter fun i : Fin (m + 1) ↦ x i ≤ ⟨m - 1, by omega⟩)
        (t := ({p, p.succAbove t}ᶜ : Finset (Fin (m + 1)))) fun i hi ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def,
            Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton] at hi ⊢
          rintro (rfl | rfl) <;> omega
      rw [Finset.card_compl, Finset.card_pair (Fin.succAbove_ne p t).symm,
        Fintype.card_fin] at hle
      dsimp only at hpf'; omega
    have hset : (Finset.univ.filter fun i : Fin (m + 1) ↦ (x i : ℕ) = m) = {p} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun hi ↦ by_contra fun hne ↦ by
        obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq hne; have := hlt_rest t; omega,
        fun hi ↦ by subst hi; omega⟩
    rw [hset, Finset.card_singleton]
  have hfilt2 : ((avoidingParkingFunctions m S).filter fun y ↦ maxEntry y < m + 1) =
      avoidingParkingFunctions m S :=
    Finset.filter_eq_self.mpr fun y _ ↦ lt_of_le_of_lt (maxEntry_le y) (Nat.lt_succ_self m)
  rw [hfilt1, ← hfilt2]; exact card_singleMax_gen S hno (Nat.succ_pos m) le_rfl

private lemma card_singleMax_pMax (mode : PairMode) {m k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m + 1) :
    ((avoidingParkingFunctions (m + 1) (maxTriple mode)).filter fun x ↦ maxEntry x = k ∧
        (Finset.univ.filter fun i : Fin (m + 1) ↦ (x i : ℕ) = k - 1).card = 1).card =
      (m + 1) * ((avoidingParkingFunctions m (maxTriple mode)).filter
        fun y ↦ maxEntry y < k).card :=
  card_singleMax_gen (maxTriple mode)
    (fun τ hτ ↦ no_max_pat τ (by cases mode <;> rcases hτ with rfl | rfl | rfl <;> simp))
    hk1 hkm

private lemma card_doubleMax_pMax (mode : PairMode) {m k : ℕ} (hk1 : 1 ≤ k) (hkm : k < m + 2) :
    ((avoidingParkingFunctions (m + 2) (maxTriple mode)).filter fun x ↦ maxEntry x = k ∧
        (Finset.univ.filter fun i : Fin (m + 2) ↦ (x i : ℕ) = k - 1).card = 2).card =
      ((avoidingParkingFunctions m (maxTriple mode)).filter fun y ↦ maxEntry y < k).card := by
  let a : Fin (m + 2) := ⟨k - 1, by omega⟩
  let f : Fin m → Fin (m + 2) := Fin.castLE (by omega)
  have hf_mono : StrictMono f := fun _ _ h ↦ h
  let φ : (Fin m → Fin m) → (Fin (m + 2) → Fin (m + 2)) := fun y ↦ pairInsert mode a (f ∘ y)
  have hlt_of : ∀ y : Fin m → Fin m, maxEntry y < k → ∀ t : Fin m, f (y t) < a := fun y hy t ↦
    Fin.lt_def.mpr (by
      have := ((maxEntry_eq_iff (by have := t.isLt; omega) y (maxEntry y)).mp rfl).2 t
      dsimp [f, a]; omega)
  refine (Finset.card_bij (fun y _ ↦ φ y) ?_ ?_ ?_).symm
  · intro y hy; simp only [Finset.mem_filter, mem_avoidingParkingFunctions] at hy ⊢
    rcases hy with ⟨⟨hpf, hav⟩, hmax_lt⟩; have hlt_y := hlt_of y hmax_lt
    refine ⟨⟨isParkingFunction_iff.mpr fun j ↦ ?_,
        avoids_maxTriple_pairInsert mode a f hf_mono hlt_y hav⟩, ?_, ?_⟩
    · dsimp only [φ]; rw [card_filter_pairInsert_le]
      by_cases haj : a ≤ j
      · have hall : (Finset.univ.filter fun t : Fin m ↦ (f ∘ y) t ≤ j) = Finset.univ :=
          Finset.filter_eq_self.mpr fun t _ ↦ le_of_lt (lt_of_lt_of_le (hlt_y t) haj)
        rw [ite_eq_left_iff.mpr fun h ↦ absurd haj h, hall, Finset.card_univ, Fintype.card_fin]
        have := j.isLt; omega
      · have hltj : j.1 < k - 1 := Fin.lt_def.mp (not_le.mp haj)
        have hsub : (Finset.univ.filter fun t : Fin m ↦ (f ∘ y) t ≤ j) =
            Finset.univ.filter fun t : Fin m ↦ y t ≤ ⟨j.1, by omega⟩ := by
          ext t; simp [Fin.le_def, f]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h haj, hsub]
        have hy' := isParkingFunction_iff.mp hpf ⟨j.1, by omega⟩; dsimp at hy'; omega
    · refine (maxEntry_eq_iff (Nat.succ_pos _) _ k).mpr ⟨⟨pairOuter mode m, ?_⟩, fun i ↦ ?_⟩
      · simp [φ, pairInsert_apply_outer, a]; omega
      · have hle := Fin.le_def.mp (pairInsert_le_of_lt mode a (f ∘ y) hlt_y i)
        have hav' : a.1 = k - 1 := rfl; dsimp only [φ]; rw [hav'] at hle; omega
    · dsimp only [φ]; rw [card_filter_pairInsert _ _ _ (fun v : Fin (m + 2) ↦ (v : ℕ) = k - 1),
        Finset.filter_eq_empty_iff.mpr fun t _ ↦ by
          have := Fin.lt_def.mp (hlt_y t); dsimp only [Function.comp_apply, a] at *; omega,
        Finset.card_empty]; simp [a]
  · exact fun _ _ _ _ heq ↦ funext fun t ↦
      hf_mono.injective (congrFun (pairInsert_injective mode a heq) t)
  · intro x hx; simp only [Finset.mem_filter, mem_avoidingParkingFunctions] at hx
    rcases hx with ⟨⟨hpf, hav⟩, hmax, hcard⟩
    have hm := (maxEntry_eq_iff (Nat.succ_pos _) x k).mp hmax
    have hcarda : (Finset.univ.filter fun i : Fin (m + 2) ↦ x i = a).card = 2 := by
      simpa only [Fin.ext_iff] using hcard
    obtain ⟨hx1, hx2, hlt⟩ := extract_pair_of_le mode
      (fun i ↦ Fin.le_def.mpr (by have := hm.2 i; dsimp [a]; omega)) hcarda
      (hav pat221 (by cases mode <;> exact Or.inr (Or.inr rfl)))
      ⟨fun hm' ↦ hav pat122 (hm' ▸ Or.inr (Or.inl rfl)),
       fun hm' ↦ hav pat212 (hm' ▸ Or.inr (Or.inl rfl))⟩
    have hxeq := eq_pairInsert_of mode a x hx1 hx2
    let w : Fin m → Fin (m + 2) :=
      fun t ↦ x ((pairOuter mode m).succAbove ((Fin.last m).succAbove t))
    let y : Fin m → Fin m := fun t ↦
      ⟨(w t).1, by have := Fin.lt_def.mp (hlt t); dsimp only [w, a] at *; omega⟩
    have hy_cast : f ∘ y = w := funext fun t ↦ Fin.ext rfl
    refine ⟨y, ?_, (congrArg (pairInsert mode a) hy_cast).trans hxeq.symm⟩
    simp only [Finset.mem_filter, mem_avoidingParkingFunctions]
    refine ⟨⟨isParkingFunction_iff.mpr fun j ↦ ?_, fun τ hτ ↦ ?_⟩, ?_⟩
    · by_cases hj : k - 1 ≤ j.1
      · have hall : (Finset.univ.filter fun t : Fin m ↦ y t ≤ j) = Finset.univ :=
          Finset.filter_eq_self.mpr fun t _ ↦ Fin.le_def.mpr
            (by have := Fin.lt_def.mp (hlt t); dsimp only [y, w, a] at *; omega)
        rw [hall, Finset.card_univ, Fintype.card_fin]; have := j.isLt; omega
      · let j' : Fin (m + 2) := ⟨j.1, by have := j.isLt; omega⟩
        have hpf' := isParkingFunction_iff.mp hpf j'
        have hcard_x := card_filter_pairInsert_le mode a (f ∘ y) j'
        rw [(congrArg (pairInsert mode a) hy_cast).trans hxeq.symm, hy_cast] at hcard_x
        have hsub : (Finset.univ.filter fun t : Fin m ↦ w t ≤ j') =
            Finset.univ.filter fun t : Fin m ↦ y t ≤ j := by ext t; simp [Fin.le_def, y, w, j']
        rw [ite_eq_right_iff.mpr fun h ↦ absurd (Fin.le_def.mp h) (by dsimp [a, j']; omega),
          zero_add, hsub] at hcard_x
        have hjv : j'.1 = j.1 := rfl; rw [hjv] at hpf'; omega
    · rw [← avoidsList_comp_strictMono_left hf_mono, hy_cast]
      exact avoidsList_comp_strictMono (strictMono_pairRest mode m) (hav τ hτ)
    · rcases Nat.eq_zero_or_pos m with rfl | hm0
      · rw [maxEntry_zero]; omega
      · obtain ⟨⟨t, ht⟩, _⟩ := (maxEntry_eq_iff hm0 y (maxEntry y)).mp rfl
        have hlt' := Fin.lt_def.mp (hlt t); have ha' : a.1 = k - 1 := rfl
        change (w t).1 + 1 = maxEntry y at ht; have hwt : (w t).1 < a.1 := hlt'; omega

private lemma card_maxEntry_lt_eq_sum (S : Set (List ℕ)) (m k : ℕ) :
    ((avoidingParkingFunctions m S).filter fun y ↦ maxEntry y < k).card =
      ∑ j ∈ Finset.range k, pMax S m j := by
  simp only [pMax_def]
  exact card_filter_eq_sum_fibers _ _ maxEntry (Finset.range k)
    (fun _ _ hy ↦ Finset.mem_range.mpr hy) fun _ _ hy ↦ Finset.mem_range.mp hy

private lemma pMax_sum_rec (mode : PairMode) {n k : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k) (hkn : k < n) :
    pMax (maxTriple mode) n k =
      n * (∑ j ∈ Finset.range k, pMax (maxTriple mode) (n - 1) j) +
        ∑ j ∈ Finset.range k, pMax (maxTriple mode) (n - 2) j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, pMax_def,
    card_filter_one_or_two (by cases mode <;> simp [maxTriple]) (fun x ↦ maxEntry x = k) (k - 1)
      (fun x _ hm ↦ let ⟨i0, hi0⟩ := ((maxEntry_eq_iff (by omega) x k).mp hm).1; ⟨i0, by omega⟩),
    card_singleMax_pMax mode hk1 (by omega), card_doubleMax_pMax mode hk1 hkn,
    card_maxEntry_lt_eq_sum, card_maxEntry_lt_eq_sum]

private lemma pMax_rec_aux (mode : PairMode) {n k : ℕ} (hk : (n + 1) / 2 ≤ k) (hkn : k < n) :
    pMax (maxTriple mode) n k =
      pMax (maxTriple mode) n (k - 1) + n * pMax (maxTriple mode) (n - 1) (k - 1) +
        pMax (maxTriple mode) (n - 2) (k - 1) := by
  have hn : 2 ≤ n := by omega
  have hS : maxTriple mode ∈ ({ {pat111, pat122, pat221}, {pat111, pat212, pat221},
      {pat111, pat212, pat122} } : Set (Set (List ℕ))) := by cases mode <;> simp [maxTriple]
  by_cases hkeq1 : k = 1
  · subst hkeq1
    rw [pMax_sum_rec mode hn le_rfl hkn, pMax_eq_zero_of_outside hS (Or.inl (by omega))]; simp
  · have h1 := pMax_sum_rec mode hn (by omega : 1 ≤ k) hkn
    have h2 := pMax_sum_rec mode hn (by omega : 1 ≤ k - 1) (by omega)
    have hsum : ∀ f : ℕ → ℕ,
        ∑ j ∈ Finset.range k, f j = (∑ j ∈ Finset.range (k - 1), f j) + f (k - 1) := fun f ↦ by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, Finset.sum_range_succ]
    rw [hsum, hsum, Nat.mul_add] at h1; omega

theorem pMax_rec {S : Set (List ℕ)}
    (hS : S ∈ ({ {pat111, pat122, pat221}, {pat111, pat212, pat221},
      {pat111, pat212, pat122} } : Set (Set (List ℕ))))
    {n k : ℕ} (hk : (n + 1) / 2 ≤ k) (hkn : k < n) :
    pMax S n k = pMax S n (k - 1) + n * pMax S (n - 1) (k - 1) + pMax S (n - 2) (k - 1) := by
  rcases hS with rfl | rfl | rfl
  · exact pMax_rec_aux .ends hk hkn
  · exact pMax_rec_aux .tail hk hkn
  · simp only [← pMax_212_221_eq_212_122]; exact pMax_rec_aux .tail hk hkn

theorem pMax_122_221_eq_212_221 (n k : ℕ) :
    pMax {pat111, pat122, pat221} n k = pMax {pat111, pat212, pat221} n k := by
  have hall : ∀ m : ℕ, (∀ r : ℕ, pMax {pat111, pat122, pat221} m r =
        pMax {pat111, pat212, pat221} m r) ∧
      avoidingCount m {pat111, pat122, pat221} = avoidingCount m {pat111, pat212, pat221} := by
    intro m; induction m using Nat.strong_induction_on with | ind m ih =>
      have hcounts : ∀ r : ℕ, pMax {pat111, pat122, pat221} m r =
          pMax {pat111, pat212, pat221} m r := fun r ↦ by
        induction r using Nat.strong_induction_on with | ind r ihr =>
          rcases m with _ | m'
          · rw [pMax_at_zero (by simp) r, pMax_at_zero (by simp) r]
          · set n := m' + 1
            by_cases hout : r < (n + 1) / 2 ∨ n < r
            · rw [pMax_eq_zero_of_outside (by simp) hout, pMax_eq_zero_of_outside (by simp) hout]
            · push Not at hout; rcases eq_or_lt_of_le hout.2 with rfl | hlt
              · rw [pMax_diag (by simp) (by omega), pMax_diag (by simp) (by omega),
                  (ih (n - 1) (by omega)).2]
              · rw [pMax_rec (by simp) hout.1 hlt, pMax_rec (by simp) hout.1 hlt,
                  ihr (r - 1) (by omega), (ih (n - 1) (by omega)).1 (r - 1),
                  (ih (n - 2) (by omega)).1 (r - 1)]
      refine ⟨hcounts, ?_⟩; cases m with
      | zero =>
        rw [avoidingCount_zero_maxTriple (by simp), avoidingCount_zero_maxTriple (by simp)]
      | succ k' =>
        rw [avoidingCount_eq_sum_pMax _ (by omega), avoidingCount_eq_sum_pMax _ (by omega)]
        exact Finset.sum_congr rfl fun r _ ↦ hcounts r
  exact (hall n).1 k

theorem avoidingCount_122_221_eq_212_221 (n : ℕ) :
    avoidingCount n {pat111, pat122, pat221} = avoidingCount n {pat111, pat212, pat221} := by
  cases n with
  | zero => rw [avoidingCount_zero_maxTriple (by simp), avoidingCount_zero_maxTriple (by simp)]
  | succ m =>
    rw [avoidingCount_eq_sum_pMax _ (by omega), avoidingCount_eq_sum_pMax _ (by omega)]
    exact Finset.sum_congr rfl fun k _ ↦ pMax_122_221_eq_212_221 (m + 1) k

theorem avoidingCount_122_221_eq_212_122 (n : ℕ) :
    avoidingCount n {pat111, pat122, pat221} = avoidingCount n {pat111, pat212, pat122} :=
  (avoidingCount_122_221_eq_212_221 n).trans (avoidingCount_212_221_eq_212_122 n)

end Theorem122_221

/-! ### Theorem `\label{thm: 211-122}`: `{111, 211, 122}` and `{111, 112, 221}` -/

section Theorem211_122

theorem avoidingCount_211_122_eq_112_221 (n : ℕ) :
    avoidingCount n {pat111, pat211, pat122} = avoidingCount n {pat111, pat112, pat221} := by
  rw [← reverse_triple pat211 pat122 pat112 pat221 rfl rfl, avoidingCount_reverse_set]

private lemma card_inj_211_122 (n : ℕ) :
    ((avoidingParkingFunctions n {pat111, pat211, pat122}).filter Function.Injective).card =
      n.factorial :=
  card_inj_avoiding _ (by rintro τ (rfl | rfl | rfl); exacts
    [⟨0, 1, by decide, rfl⟩, ⟨1, 2, by decide, rfl⟩, ⟨1, 2, by decide, rfl⟩]) n

private lemma card_noninj_211_122 (m : ℕ) :
    ((avoidingParkingFunctions (m + 1) {pat111, pat211, pat122}).filter
        fun x ↦ ¬ Function.Injective x).card =
      (Finset.univ.filter fun p : Fin (m + 1) × Fin (m + 1) ↦ p.1 < p.2).card * m.factorial := by
  let P : Finset (Fin (m + 1) × Fin (m + 1)) := Finset.univ.filter fun p ↦ p.1 < p.2
  suffices h : (P ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin m)))).card =
      ((avoidingParkingFunctions (m + 1) {pat111, pat211, pat122}).filter
        fun x ↦ ¬ Function.Injective x).card by
    simpa [Finset.card_product, Fintype.card_perm, Fintype.card_fin] using h.symm
  let φ : (Fin (m + 1) × Fin (m + 1)) × Equiv.Perm (Fin m) → (Fin (m + 1) → Fin (m + 1)) :=
    fun ⟨⟨a, v⟩, σ⟩ ↦ insertAt 0 a (v.succAbove ∘ σ)
  refine Finset.card_bij (fun p _ ↦ φ p) ?_ ?_ ?_
  · rintro ⟨⟨a, v⟩, σ⟩ hp; simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
      true_and, P] at hp; simp only [Finset.mem_filter, mem_avoidingParkingFunctions]
    refine ⟨⟨isParkingFunction_iff.mpr fun j ↦ ?_, fun τ hτ ↦ ?_⟩, fun hinj ↦ ?_⟩
    · dsimp only [φ]; rw [card_filter_insertAt_le, Finset.card_filter]
      simp only [Function.comp_apply]
      rw [Fintype.sum_equiv σ _ (fun t ↦ if v.succAbove t ≤ j then 1 else 0) (fun _ ↦ rfl)]
      have hsum := Fin.sum_univ_succAbove (fun u : Fin (m + 1) ↦ if u ≤ j then 1 else 0) v
      have htot : (∑ u : Fin (m + 1), if u ≤ j then 1 else 0) = j.1 + 1 := by
        rw [← Finset.card_filter, ← Finset.card_image_of_injective _ Fin.val_injective,
          show (Finset.univ.filter fun u : Fin (m + 1) ↦ u ≤ j).image Fin.val =
            Finset.range (j.1 + 1) from Finset.ext fun k ↦ by
              simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_range, Fin.le_def]
              exact ⟨fun ⟨u, hu, h⟩ ↦ by omega,
                fun hk ↦ ⟨⟨k, by have := j.isLt; omega⟩, by dsimp; omega, rfl⟩⟩,
          Finset.card_range]
      by_cases hvj : v ≤ j
      · have haj : a ≤ j := le_of_lt (lt_of_lt_of_le hp.1 hvj)
        simp only [haj, ↓reduceIte, hvj] at hsum ⊢; omega
      · simp only [hvj, ↓reduceIte, zero_add] at hsum; split_ifs <;> omega
    · rw [avoidsList_iff]; rintro ⟨e, he, hiso⟩
      obtain ⟨h1, h2, hτeq⟩ : ∃ h1 : 1 < τ.length, ∃ h2 : 2 < τ.length, τ[1]'h1 = τ[2]'h2 := by
        rcases hτ with rfl | rfl | rfl <;> exact ⟨by decide, by decide, rfl⟩
      have h01 := he (Fin.lt_def.mpr Nat.zero_lt_one : (⟨0, by omega⟩ : Fin τ.length) < ⟨1, h1⟩)
      have h12 := he (Fin.lt_def.mpr Nat.one_lt_two : (⟨1, h1⟩ : Fin τ.length) < ⟨2, h2⟩)
      obtain ⟨t1, ht1⟩ :=
        Fin.exists_succAbove_eq (Fin.ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) h01))
      obtain ⟨t2, ht2⟩ :=
        Fin.exists_succAbove_eq (Fin.ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) (lt_trans h01 h12)))
      have heq := iso_eq_of hiso (r := ⟨1, h1⟩) (s := ⟨2, h2⟩) hτeq
      simp only [φ, ← ht1, ← ht2, insertAt_apply_succAbove, Function.comp_apply] at heq
      exact h12.ne (ht1.symm.trans ((congrArg (Fin.succAbove 0)
        (σ.injective (Fin.succAbove_right_injective heq))).trans ht2))
    · obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq (ne_of_lt hp.1)
      exact (Fin.succAbove_ne 0 (σ.symm k)).symm <| hinj <| by
        dsimp only [φ]; rw [insertAt_apply_same, insertAt_apply_succAbove, Function.comp_apply,
          Equiv.apply_symm_apply, hk]
  · rintro ⟨⟨a₁, v₁⟩, σ₁⟩ _ ⟨⟨a₂, v₂⟩, σ₂⟩ _ heq
    have ha : a₁ = a₂ := by simpa [φ] using congrFun heq 0
    subst ha; have hr := insertAt_right_injective 0 a₁ heq
    have hv : v₁ = v₂ := by_contra fun hne ↦ by
      obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hne
      have hmem := congrFun hr (σ₂.symm k)
      simp only [Function.comp_apply, Equiv.apply_symm_apply, hk] at hmem
      exact Fin.succAbove_ne v₁ _ hmem
    subst hv; exact congrArg _ (Equiv.ext fun t ↦ Fin.succAbove_right_injective (congrFun hr t))
  · intro x hx; simp only [Finset.mem_filter, mem_avoidingParkingFunctions] at hx
    rcases hx with ⟨⟨hpf, hav⟩, hninj⟩
    have htail_inj : Function.Injective (x ∘ (0 : Fin (m + 1)).succAbove) := by
      have hmain : ∀ u v : Fin m, u < v → x u.succ = x v.succ → False := fun u v huv hsucc ↦ by
        rcases lt_trichotomy (x 0) (x u.succ) with h | h | h
        · exact contains_three (Fin.succ_pos u) (Fin.succ_lt_succ_iff.mpr huv) (fun r s ↦ by
            fin_cases r <;> fin_cases s <;> simp [← hsucc, h, not_lt_of_gt h])
            (hav pat122 (by simp))
        · exact contains_three (Fin.succ_pos u) (Fin.succ_lt_succ_iff.mpr huv) (fun r s ↦ by
            fin_cases r <;> fin_cases s <;> simp [← hsucc, h]) (hav pat111 (by simp))
        · exact contains_three (Fin.succ_pos u) (Fin.succ_lt_succ_iff.mpr huv) (fun r s ↦ by
            fin_cases r <;> fin_cases s <;> simp [← hsucc, h, not_lt_of_gt h])
            (hav pat211 (by simp))
      intro t₁ t₂ heq; rcases lt_trichotomy t₁ t₂ with h | rfl | h
      exacts [absurd (by simpa using heq) (hmain t₁ t₂ h), rfl,
        absurd (by simpa using heq.symm) (hmain t₂ t₁ h)]
    obtain ⟨i₁, i₂, hi_eq, hi_ne⟩ := Function.not_injective_iff.mp hninj
    have hpair : ∀ a b : Fin (m + 1), a < b → x a = x b →
        ∃ t : Fin m, x 0 = x ((0 : Fin (m + 1)).succAbove t) := fun a b hab heq ↦ by
      obtain ⟨t₂, rfl⟩ :=
        Fin.exists_succAbove_eq (Fin.ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) hab))
      by_cases ha0 : a = 0
      · exact ⟨t₂, ha0 ▸ heq⟩
      · obtain ⟨t₁, rfl⟩ := Fin.exists_succAbove_eq ha0
        exact False.elim (hab.ne (congrArg _ (htail_inj heq)))
    obtain ⟨t₀, hx0⟩ := (lt_trichotomy i₁ i₂).elim (fun h ↦ hpair i₁ i₂ h hi_eq) fun h ↦
      h.elim (fun heq ↦ absurd heq hi_ne) (fun h ↦ hpair i₂ i₁ h hi_eq.symm)
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp (by
      simp only [Finset.card_compl, Finset.card_image_of_injective _ htail_inj, Finset.card_univ,
        Fintype.card_fin]; omega :
        ((Finset.univ.image (x ∘ (0 : Fin (m + 1)).succAbove))ᶜ : Finset (Fin (m + 1))).card = 1)
    have hnev : ∀ t : Fin m, x ((0 : Fin (m + 1)).succAbove t) ≠ v := fun t htv ↦
      (Finset.mem_compl.mp (hv ▸ Finset.mem_singleton_self v))
        (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, htv⟩)
    choose f hf_eq_pt using fun t ↦ Fin.exists_succAbove_eq (hnev t)
    have hf_eq : v.succAbove ∘ f = x ∘ (0 : Fin (m + 1)).succAbove := funext hf_eq_pt
    have hf_inj : Function.Injective f := fun t₁ t₂ h ↦
      htail_inj (by rw [← hf_eq]; exact congrArg v.succAbove h)
    let σ := Equiv.ofBijective f ⟨hf_inj, Finite.injective_iff_surjective.mp hf_inj⟩
    have hav_lt : x 0 < v := by_contra fun hge ↦ by
      have hlt : v < x 0 := lt_of_le_of_ne (not_lt.mp hge) (by rw [hx0]; exact (hnev t₀).symm)
      have hne0 : ∀ i ∈ Finset.univ.filter fun i : Fin (m + 1) ↦ x i ≤ v, i ≠ 0 :=
        fun i hi h0 ↦ not_le_of_gt hlt (h0 ▸ (Finset.mem_filter.mp hi).2)
      have hle := Finset.card_le_card
        (s := (Finset.univ.filter fun i : Fin (m + 1) ↦ x i ≤ v).image fun i ↦ (x i).1)
        (t := Finset.range v.1) fun k hk ↦ by
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
          obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq (hne0 i hi)
          exact Finset.mem_range.mpr
            (Fin.lt_def.mp (lt_of_le_of_ne (Finset.mem_filter.mp hi).2 (hnev t)))
      rw [Finset.card_image_of_injOn (fun i₁ hi₁ i₂ hi₂ heq ↦ by
          obtain ⟨t₁, rfl⟩ := Fin.exists_succAbove_eq (hne0 i₁ (Finset.mem_coe.mp hi₁))
          obtain ⟨t₂, rfl⟩ := Fin.exists_succAbove_eq (hne0 i₂ (Finset.mem_coe.mp hi₂))
          exact congrArg _ (htail_inj (Fin.ext heq))), Finset.card_range] at hle
      have := isParkingFunction_iff.mp hpf v; omega
    refine ⟨⟨(x 0, v), σ⟩, Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hav_lt⟩, Finset.mem_univ _⟩,
      by dsimp only [φ]; exact (eq_insertAt_iff.mpr ⟨rfl, hf_eq.symm⟩).symm⟩

theorem two_mul_avoidingCount_211_122 {n : ℕ} (hn : 1 ≤ n) :
    2 * avoidingCount n {pat111, pat211, pat122} = (n + 1).factorial := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  let P : Finset (Fin (m + 1) × Fin (m + 1)) := Finset.univ.filter fun p ↦ p.1 < p.2
  have hpairs : 2 * P.card = (m + 1) * m := by
    let Q := Finset.univ.filter fun p : Fin (m + 1) × Fin (m + 1) ↦ p.2 < p.1
    let D := Finset.univ.filter fun p : Fin (m + 1) × Fin (m + 1) ↦ p.1 = p.2
    have hswap : Q.card = P.card := Finset.card_bij (fun p _ ↦ p.swap)
      (fun p hp ↦ by simpa [P, Q] using hp) (fun _ _ _ _ ↦ Prod.swap_inj.mp)
      (fun q hq ↦ ⟨q.swap, by simpa [P, Q] using hq, Prod.swap_swap q⟩)
    have hdiag : D.card = m + 1 := (Finset.card_bij (fun (i : Fin (m + 1)) _ ↦ (i, i))
      (fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
      (fun _ _ _ _ h ↦ (Prod.ext_iff.mp h).1)
      (fun p hp ↦ ⟨p.1, Finset.mem_univ _,
        Prod.ext rfl (Finset.mem_filter.mp hp).2⟩)).symm.trans (by simp)
    have hsplit : (Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))).card =
        P.card + Q.card + D.card := by
      rw [show (Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))) = P ∪ Q ∪ D from by
          ext ⟨a, b⟩; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
            true_and, P, Q, D]; rcases lt_trichotomy a b with h | h | h <;> simp [h],
        Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun ⟨a, b⟩ h1 h2 ↦ by
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, P, Q, D]
            at h1 h2
          rcases h1 with h1 | h1 <;> [exact ne_of_lt h1 h2; exact ne_of_gt h1 h2]),
        Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ ↦ lt_asymm)]
    rw [hswap, hdiag, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Nat.mul_succ]
      at hsplit; omega
  rw [avoidingCount_def, ← Finset.card_filter_add_card_filter_not
      (s := avoidingParkingFunctions (m + 1) {pat111, pat211, pat122}) (p := Function.Injective),
    card_inj_211_122, card_noninj_211_122, Nat.mul_add, ← Nat.mul_assoc, hpairs,
    Nat.mul_right_comm (m + 1) m m.factorial, ← Nat.factorial_succ,
    show m + 1 + 1 = m + 2 by omega, Nat.factorial_succ (m + 1), Nat.factorial_succ m]; ring

theorem avoidingCount_211_122_eq_factorial_div_two {n : ℕ} (hn : 1 ≤ n) :
    avoidingCount n {pat111, pat211, pat122} = (n + 1).factorial / 2 := by
  have h := two_mul_avoidingCount_211_122 hn; omega

theorem avoidingCount_211_122_eq_rat {n : ℕ} (hn : 1 ≤ n) :
    (avoidingCount n {pat111, pat211, pat122} : ℚ) = ((n + 1).factorial : ℚ) / 2 := by
  have h : (2 : ℚ) * (avoidingCount n {pat111, pat211, pat122} : ℚ) =
      ((n + 1).factorial : ℚ) := by exact_mod_cast two_mul_avoidingCount_211_122 hn
  rw [← h]; ring

end Theorem211_122

end Papers.arxiv_2610_02489
