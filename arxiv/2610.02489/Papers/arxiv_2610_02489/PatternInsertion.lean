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

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases

/-!
# Insertion and Value-Swap Infrastructure

Shared single-entry insertion (`insertAt`), pair insertion (`twoInsert`, `TwoMode`, `outerPos`),
value-shift (`skipTwo`), and adjacent value-swap (`card_swapVal_up_eq`) lemmas for Section 4
(`\label{sec: 111-single}`) of Kassie Archer and Robert P. Laudone, *Pattern restricted parking
functions with limited preferences* (`arXiv:2610.02489`), proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2610.02489».insertAt`, `Papers.«arxiv-2610.02489».TwoMode`,
  `Papers.«arxiv-2610.02489».outerPos`, `Papers.«arxiv-2610.02489».twoInsert`,
  `Papers.«arxiv-2610.02489».skipTwo`
- `Papers.«arxiv-2610.02489».card_bij_insertAt`,
  `Papers.«arxiv-2610.02489».card_bij_twoInsert`, `Papers.«arxiv-2610.02489».card_swapVal_up_eq`
- `Papers.«arxiv-2610.02489».extract_two_pos_max`,
  `Papers.«arxiv-2610.02489».extract_two_pos_min`,
  `Papers.«arxiv-2610.02489».avoids_max_twoInsert`,
  `Papers.«arxiv-2610.02489».avoids_min_twoInsert`

## Source correspondence & errata

* `Pattern-restricted-parking-functions.tex`:
  Section 4 (`\label{sec: 111-single}`), Theorems `\label{thm: 212}` and `\label{thm: 121}`.
* Source discrepancies: none in this module.
-/

public section

namespace Papers.arxiv_2610_02489

open Combinatorics

/-! ### Generic avoidance and multiplicity helpers -/

/-- Reversing the pair `{pat111, σ}` yields `{pat111, σ.reverse}`. -/
theorem reverse_pair (σ τ : List ℕ) (h : σ.reverse = τ) :
    List.reverse '' ({pat111, σ} : Set (List ℕ)) = {pat111, τ} := by
  ext ρ; simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨by rintro ⟨s, rfl | rfl, rfl⟩ <;> simp [h],
    by rintro (rfl | rfl); exacts [⟨pat111, Or.inl rfl, rfl⟩, ⟨σ, Or.inr rfl, h⟩]⟩

/-- Avoiding `pat111` means every preference slot is chosen at most twice. -/
theorem avoids_pat111_iff {n : ℕ} (x : Fin n → Fin n) :
    AvoidsList x pat111 ↔ ∀ j : Fin n, (Finset.univ.filter fun i : Fin n ↦ x i = j).card ≤ 2 := by
  simpa [patOnes_two] using
    (hasLimitedPreferences_iff_avoidsList_replicate 2 x).symm.trans hasLimitedPreferences_iff

private lemma avoidsList_of_lt_length {n : ℕ} {α β : Type*} [LT α] [LT β]
    (x : Fin n → α) (σ : List β) (hn : n < σ.length) : AvoidsList x σ := by
  rw [avoidsList_iff]; rintro ⟨e, he, _⟩
  have := Fintype.card_le_of_injective e he.injective; simp at this; omega

/-- When `n ≤ 2` and `σ` has length `3`, every parking function avoids `{pat111, σ}`. -/
theorem avoidingParkingFunctions_two_patterns_small {n : ℕ} (hn : n ≤ 2) (σ : List ℕ)
    (hσ : σ.length = 3) : avoidingParkingFunctions n {pat111, σ} = parkingFunctions n := by
  ext x; simp only [mem_avoidingParkingFunctions, mem_parkingFunctions, and_iff_left_iff_imp]
  intro _ τ hτ; exact (Set.mem_insert_iff.mp hτ).elim
    (fun h ↦ h ▸ avoidsList_of_lt_length x pat111 (by simp; omega))
    fun h ↦ (Set.mem_singleton_iff.mp h) ▸ avoidsList_of_lt_length x σ (by omega)

/-- Coercion to `ℕ` of a conditional `Fin.mk` value. -/
theorem val_ite_mk {n : ℕ} (P : Prop) [Decidable P] (a : ℕ) (ha : a < n) (v : Fin n) :
    ((if P then ⟨a, ha⟩ else v : Fin n) : ℕ) = if P then a else v.1 := by split_ifs <;> rfl

/-- Split a finset of functions whose fiber over `v` has cardinality `1` or `2`. -/
theorem card_split_one_two {n : ℕ} (F : Finset (Fin n → Fin n)) (v : Fin n)
    (h12 : ∀ x ∈ F, 1 ≤ (Finset.univ.filter fun i : Fin n ↦ x i = v).card ∧
      (Finset.univ.filter fun i : Fin n ↦ x i = v).card ≤ 2) :
    F.card = (F.filter fun x ↦ (Finset.univ.filter fun i : Fin n ↦ x i = v).card = 1).card +
      (F.filter fun x ↦ (Finset.univ.filter fun i : Fin n ↦ x i = v).card = 2).card := by
  rw [← Finset.card_filter_add_card_filter_not (s := F)
    (p := fun x ↦ (Finset.univ.filter fun i : Fin n ↦ x i = v).card = 1)]
  refine congrArg (_ + ·) (congrArg Finset.card (Finset.ext fun x ↦ ?_))
  simp only [Finset.mem_filter]; exact ⟨fun ⟨hx, h⟩ ↦ ⟨hx, by have := h12 x hx; omega⟩,
    fun ⟨hx, h⟩ ↦ ⟨hx, by omega⟩⟩

/-! ### Single-entry insertion -/

/-- Insert value `a` at position `p` into a word `y : Fin m → α`. -/
def insertAt {m : ℕ} {α : Type*} (p : Fin (m + 1)) (a : α) (y : Fin m → α) :
    Fin (m + 1) → α := Fin.insertNth (α := fun _ ↦ α) p a y

/-- Definitional unfolding lemma for `insertAt`. -/
theorem insertAt_def {m : ℕ} {α : Type*} (p : Fin (m + 1)) (a : α) (y : Fin m → α) :
    insertAt p a y = Fin.insertNth (α := fun _ ↦ α) p a y := by rfl

/-- Evaluating `insertAt p a y` at the inserted position `p` yields `a`. -/
@[simp] theorem insertAt_apply_same {m : ℕ} {α : Type*} (p : Fin (m + 1)) (a : α)
    (y : Fin m → α) : insertAt p a y p = a :=
  Fin.insertNth_apply_same (α := fun _ ↦ α) p a y

/-- Evaluating `insertAt p a y` at `p.succAbove t` yields `y t`. -/
@[simp] theorem insertAt_apply_succAbove {m : ℕ} {α : Type*} (p : Fin (m + 1)) (a : α)
    (y : Fin m → α) (t : Fin m) : insertAt p a y (p.succAbove t) = y t :=
  Fin.insertNth_apply_succAbove (α := fun _ ↦ α) p a y t

private lemma insertAt_comp_succAbove {m : ℕ} {α : Type*} (p : Fin (m + 1)) (a : α)
    (y : Fin m → α) : insertAt p a y ∘ p.succAbove = y :=
  funext (insertAt_apply_succAbove p a y)

private lemma eq_insertAt_iff {m : ℕ} {α : Type*} {p : Fin (m + 1)} {a : α} {y : Fin m → α}
    {x : Fin (m + 1) → α} : x = insertAt p a y ↔ x p = a ∧ x ∘ p.succAbove = y := by
  refine ⟨by rintro rfl; exact ⟨insertAt_apply_same p a y, insertAt_comp_succAbove p a y⟩,
    fun ⟨hp, hc⟩ ↦ funext fun i ↦ ?_⟩
  rcases eq_or_ne i p with rfl | hi; · simpa using hp
  obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq hi; simpa using congrFun hc t

private lemma insertAt_right_injective {m : ℕ} {α : Type*} (p : Fin (m + 1)) (a : α) :
    Function.Injective (insertAt p a : (Fin m → α) → Fin (m + 1) → α) := fun _ _ h ↦
  funext fun t ↦ by simpa using congrFun h (p.succAbove t)

/-- Number of entries of `insertAt p a y` satisfying `P`. -/
theorem card_filter_insertAt {m : ℕ} {α : Type*} (p : Fin (m + 1)) (a : α)
    (y : Fin m → α) (P : α → Prop) [DecidablePred P] :
    (Finset.univ.filter fun i : Fin (m + 1) ↦ P (insertAt p a y i)).card =
      (if P a then 1 else 0) + (Finset.univ.filter fun t : Fin m ↦ P (y t)).card := by
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succAbove _ p]; simp

private lemma exists_lift_insertAt {m : ℕ} {α : Type*} (p : Fin (m + 1)) (a : α)
    (y : Fin m → α) {k : ℕ} {e : Fin k → Fin (m + 1)} (he : StrictMono e)
    (hne : ∀ r, e r ≠ p) : ∃ f : Fin k → Fin m, StrictMono f ∧ insertAt p a y ∘ e = y ∘ f := by
  choose f hf using fun r ↦ Fin.exists_succAbove_eq (hne r)
  exact ⟨f, fun r s hrs ↦ (Fin.strictMono_succAbove p).lt_iff_lt.mp (hf r ▸ hf s ▸ he hrs),
    funext fun r ↦ by simp [← hf r]⟩

private lemma iso_lt_of {α : Type*} [LT α] {σ : List ℕ} {w : Fin σ.length → α}
    (h : IsOrderIsomorphic w (fun i ↦ σ[i])) {r s : Fin σ.length} (hrs : σ[r] < σ[s]) :
    w r < w s := ((isOrderIsomorphic_def _ _).mp h r s).mpr hrs

private lemma iso_eq_of {α : Type*} [LinearOrder α] {σ : List ℕ} {w : Fin σ.length → α}
    (h : IsOrderIsomorphic w (fun i ↦ σ[i])) {r s : Fin σ.length} (hrs : σ[r] = σ[s]) :
    w r = w s := le_antisymm
  (not_lt.mp fun hlt ↦ by have := ((isOrderIsomorphic_def _ _).mp h s r).mp hlt; omega)
  (not_lt.mp fun hlt ↦ by have := ((isOrderIsomorphic_def _ _).mp h r s).mp hlt; omega)

private lemma avoidsList_insertAt_of_ext {m : ℕ} {α : Type*} [LinearOrder α]
    (p : Fin (m + 1)) (a : α) (y : Fin m → α) {σ : List ℕ}
    (hno : ∀ e : Fin σ.length → Fin (m + 1), StrictMono e →
      IsOrderIsomorphic (insertAt p a y ∘ e) (fun i ↦ σ[i]) → ∀ r, e r ≠ p) :
    AvoidsList (insertAt p a y) σ ↔ AvoidsList y σ := by
  refine ⟨fun h ↦ by simpa only [insertAt_comp_succAbove] using
      avoidsList_comp_strictMono (Fin.strictMono_succAbove p) h, fun hy_av ↦ ?_⟩
  rw [avoidsList_iff] at hy_av ⊢; rintro ⟨e, he, hiso⟩
  obtain ⟨f, hf, hcomp⟩ := exists_lift_insertAt p a y he (hno e he hiso)
  exact hy_av ⟨f, hf, hcomp ▸ hiso⟩

/-! ### Pair insertion (`TwoMode`, `outerPos`, `twoInsert`) -/

/-- Placement mode for inserting a pair of equal entries: adjacent, first/inner, or inner/last. -/
inductive TwoMode | adj | first | last

/-- Outer insertion position in `Fin (m + 2)` corresponding to `mode` and inner position `p`. -/
def outerPos (mode : TwoMode) {m : ℕ} (p : Fin (m + 1)) : Fin (m + 2) :=
  match mode with | .adj => p.castSucc | .first => 0 | .last => Fin.last (m + 1)

/-- Definitional unfolding lemma for `outerPos`. -/
theorem outerPos_def (mode : TwoMode) {m : ℕ} (p : Fin (m + 1)) :
    outerPos mode p =
      match mode with | .adj => p.castSucc | .first => 0 | .last => Fin.last (m + 1) := by rfl

/-- Adjacent mode places the outer copy at `p.castSucc`. -/
@[simp] theorem outerPos_adj {m : ℕ} (p : Fin (m + 1)) : outerPos .adj p = p.castSucc := by rfl

/-- First-position mode places the outer copy at `0`. -/
@[simp] theorem outerPos_first {m : ℕ} (p : Fin (m + 1)) : outerPos .first p = 0 := by rfl

/-- Last-position mode places the outer copy at `Fin.last (m + 1)`. -/
@[simp] theorem outerPos_last {m : ℕ} (p : Fin (m + 1)) :
    outerPos .last p = Fin.last (m + 1) := by rfl

private lemma succAbove_last {m : ℕ} (q : Fin (m + 1)) :
    (Fin.last (m + 1)).succAbove q = q.castSucc :=
  Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_last q)

/-- Insert two copies of `a` into `y : Fin m → α` according to `mode` and `p`. -/
def twoInsert {α : Type*} (mode : TwoMode) {m : ℕ}
    (p : Fin (m + 1)) (a : α) (y : Fin m → α) : Fin (m + 2) → α :=
  insertAt (outerPos mode p) a (insertAt p a y)

/-- Definitional unfolding lemma for `twoInsert`. -/
theorem twoInsert_def {α : Type*} (mode : TwoMode) {m : ℕ}
    (p : Fin (m + 1)) (a : α) (y : Fin m → α) :
    twoInsert mode p a y = insertAt (outerPos mode p) a (insertAt p a y) := by rfl

/-- Evaluating `twoInsert mode p a y` at the outer position yields `a`. -/
@[simp] theorem twoInsert_apply_outer {α : Type*} (mode : TwoMode) {m : ℕ} (p : Fin (m + 1))
    (a : α) (y : Fin m → α) : twoInsert mode p a y (outerPos mode p) = a :=
  insertAt_apply_same _ _ _

/-- Evaluating `twoInsert mode p a y` at the inner position yields `a`. -/
@[simp] theorem twoInsert_apply_inner {α : Type*} (mode : TwoMode) {m : ℕ} (p : Fin (m + 1))
    (a : α) (y : Fin m → α) :
    twoInsert mode p a y ((outerPos mode p).succAbove p) = a := by rw [twoInsert_def]; simp

/-- Evaluating `twoInsert mode p a y` on a remaining position yields `y t`. -/
@[simp] theorem twoInsert_apply_rest {α : Type*} (mode : TwoMode) {m : ℕ} (p : Fin (m + 1))
    (a : α) (y : Fin m → α) (t : Fin m) :
    twoInsert mode p a y ((outerPos mode p).succAbove (p.succAbove t)) = y t := by
  rw [twoInsert_def]; simp

/-- Three-way partition of indices in `Fin (m + 2)` relative to `twoInsert mode p`. -/
theorem twoInsert_cases (mode : TwoMode) {m : ℕ} (p : Fin (m + 1)) (i : Fin (m + 2)) :
    i = outerPos mode p ∨ i = (outerPos mode p).succAbove p ∨
      ∃ t : Fin m, i = (outerPos mode p).succAbove (p.succAbove t) := by
  rcases eq_or_ne i (outerPos mode p) with rfl | h1; · exact Or.inl rfl
  obtain ⟨u, rfl⟩ := Fin.exists_succAbove_eq h1; rcases eq_or_ne u p with rfl | h2
  exacts [Or.inr (Or.inl rfl),
    let ⟨t, ht⟩ := Fin.exists_succAbove_eq h2; Or.inr (Or.inr ⟨t, ht ▸ rfl⟩)]

/-- Any index `i` where `x i ≠ a` must lie in the complement of the two inserted positions. -/
theorem exists_twoInsert_rest_of_ne {m : ℕ} {α : Type*} (mode : TwoMode) (p : Fin (m + 1))
    {a : α} {x : Fin (m + 2) → α} (h1 : x (outerPos mode p) = a)
    (h2 : x ((outerPos mode p).succAbove p) = a) {i : Fin (m + 2)} (hne : x i ≠ a) :
    ∃ t : Fin m, (outerPos mode p).succAbove (p.succAbove t) = i := by
  rcases twoInsert_cases mode p i with rfl | rfl | ⟨t, rfl⟩
  exacts [absurd h1 hne, absurd h2 hne, ⟨t, rfl⟩]

/-- Number of entries of `twoInsert mode p a y` satisfying `P`. -/
theorem card_filter_twoInsert {α : Type*} (mode : TwoMode) {m : ℕ}
    (p : Fin (m + 1)) (a : α) (y : Fin m → α) (P : α → Prop) [DecidablePred P] :
    (Finset.univ.filter fun i : Fin (m + 2) ↦ P (twoInsert mode p a y i)).card =
      (if P a then 2 else 0) + (Finset.univ.filter fun t : Fin m ↦ P (y t)).card := by
  rw [twoInsert_def, card_filter_insertAt, card_filter_insertAt]; split_ifs <;> omega

/-- Number of entries of `twoInsert mode p a y` that are `≤ b`. -/
theorem card_filter_twoInsert_le {α : Type*} [LE α] [DecidableLE α] (mode : TwoMode)
    {m : ℕ} (p : Fin (m + 1)) (a : α) (y : Fin m → α) (b : α) :
    (Finset.univ.filter fun i : Fin (m + 2) ↦ twoInsert mode p a y i ≤ b).card =
      (if a ≤ b then 2 else 0) + (Finset.univ.filter fun t : Fin m ↦ y t ≤ b).card :=
  card_filter_twoInsert mode p a y (· ≤ b)

private lemma twoInsert_forall {α : Type*} (mode : TwoMode) {m : ℕ}
    (p : Fin (m + 1)) (a : α) (y : Fin m → α) {P : α → Prop}
    (ha : P a) (hy : ∀ t, P (y t)) (i : Fin (m + 2)) : P (twoInsert mode p a y i) := by
  rcases twoInsert_cases mode p i with rfl | rfl | ⟨t, rfl⟩
  exacts [by simpa using ha, by simpa using ha, by simpa using hy t]

private lemma twoInsert_eq_val_iff {α : Type*} (mode : TwoMode) {m : ℕ}
    (p : Fin (m + 1)) (a : α) (y : Fin m → α) (hy : ∀ t, y t ≠ a) (i : Fin (m + 2)) :
    twoInsert mode p a y i = a ↔ i = outerPos mode p ∨ i = (outerPos mode p).succAbove p := by
  refine ⟨fun hi ↦ ?_, by rintro (rfl | rfl); exacts
    [twoInsert_apply_outer _ _ _ _, twoInsert_apply_inner _ _ _ _]⟩
  rcases twoInsert_cases mode p i with rfl | rfl | ⟨t, rfl⟩
  exacts [Or.inl rfl, Or.inr rfl, False.elim (hy t (twoInsert_apply_rest mode p a y t ▸ hi))]

private lemma twoInsert_inj {α : Type*} (mode : TwoMode) {m : ℕ}
    {p p' : Fin (m + 1)} {a : α} {y y' : Fin m → α} (hy : ∀ t, y t ≠ a) (hy' : ∀ t, y' t ≠ a)
    (h : twoInsert mode p a y = twoInsert mode p' a y') : p = p' ∧ y = y' := by
  have hmem : ∀ i, (i = outerPos mode p ∨ i = (outerPos mode p).succAbove p) ↔
      (i = outerPos mode p' ∨ i = (outerPos mode p').succAbove p') := fun i ↦ by
    rw [← twoInsert_eq_val_iff mode p a y hy i, ← twoInsert_eq_val_iff mode p' a y' hy' i, h]
  have hp : p = p' := by
    cases mode <;> apply Fin.ext
    · have h1 := (hmem p.castSucc).mp (Or.inl rfl)
      have h2 := (hmem p'.castSucc).mpr (Or.inl rfl)
      simp only [outerPos_adj, Fin.succAbove_castSucc_self, Fin.ext_iff, Fin.val_castSucc,
        Fin.val_succ] at h1 h2; omega
    · have h1 := (hmem ((0 : Fin (m + 2)).succAbove p)).mp (Or.inr rfl)
      simp only [outerPos_first, Fin.succAbove_zero, Fin.ext_iff, Fin.val_succ,
        Fin.val_zero] at h1
      omega
    · have h1 := (hmem ((Fin.last (m + 1)).succAbove p)).mp (Or.inr rfl)
      simp only [outerPos_last, succAbove_last, Fin.ext_iff, Fin.val_castSucc,
        Fin.val_last] at h1
      have := p.isLt; omega
  subst hp
  rw [twoInsert_def, twoInsert_def] at h
  exact ⟨rfl, insertAt_right_injective p a (insertAt_right_injective (outerPos mode p) a h)⟩

/-- Reconstruct `x` as `twoInsert mode p a` applied to its restriction away from the pair. -/
theorem eq_twoInsert_of {α : Type*} (mode : TwoMode) {m : ℕ}
    (p : Fin (m + 1)) (a : α) (x : Fin (m + 2) → α)
    (h1 : x (outerPos mode p) = a) (h2 : x ((outerPos mode p).succAbove p) = a) :
    x = twoInsert mode p a (x ∘ (outerPos mode p).succAbove ∘ p.succAbove) := by
  rw [twoInsert_def, eq_insertAt_iff]; exact ⟨h1, eq_insertAt_iff.mpr ⟨h2, rfl⟩⟩

private lemma avoids_twoInsert_of_ne {m : ℕ} {α : Type*} [LinearOrder α]
    (mode : TwoMode) (p : Fin (m + 1)) (a : α) (y : Fin m → α) {σ : List ℕ}
    (hy_av : AvoidsList y σ)
    (hne : ∀ e : Fin σ.length → Fin (m + 2), StrictMono e →
      IsOrderIsomorphic (twoInsert mode p a y ∘ e) (fun i ↦ σ[i]) →
      ∀ r : Fin σ.length, twoInsert mode p a y (e r) ≠ a) :
    AvoidsList (twoInsert mode p a y) σ := by
  rw [twoInsert_def]
  refine (avoidsList_insertAt_of_ext (outerPos mode p) a (insertAt p a y)
    fun e he hiso r h ↦ hne e he (twoInsert_def mode p a y ▸ hiso) r
      (h ▸ twoInsert_apply_outer mode p a y)).mpr ?_
  refine (avoidsList_insertAt_of_ext p a y fun e' he' hiso' r h ↦ ?_).mpr hy_av
  have hc : twoInsert mode p a y ∘ ((outerPos mode p).succAbove ∘ e') = insertAt p a y ∘ e' :=
    funext fun s ↦ by rw [twoInsert_def]; simp
  exact hne _ ((Fin.strictMono_succAbove _).comp he') (hc ▸ hiso') r
    (by rw [twoInsert_def]; simp [h])

private lemma avoids_pat111_of_card_eq {n m c : ℕ} (z : Fin n → Fin n) (a : Fin n)
    (f : Fin m → Fin n) (hf : Function.Injective f) (y : Fin m → Fin m)
    (hy : ∀ t, f (y t) ≠ a) (hc2 : c ≤ 2)
    (hcard : ∀ j, (Finset.univ.filter fun i : Fin n ↦ z i = j).card =
      (if a = j then c else 0) + (Finset.univ.filter fun t : Fin m ↦ (f ∘ y) t = j).card) :
    AvoidsList y pat111 → AvoidsList z pat111 := by
  intro hy111; rw [avoids_pat111_iff] at hy111 ⊢; intro j; rw [hcard j]
  rcases eq_or_ne j a with rfl | hj
  · have h0 : (Finset.univ.filter fun t : Fin m ↦ (f ∘ y) t = j) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun t _ ↦ hy t
    rw [h0, Finset.card_empty]; simp [hc2]
  · simp only [hj.symm, ↓reduceIte, zero_add]
    by_cases hmem : ∃ v : Fin m, f v = j
    · obtain ⟨v, rfl⟩ := hmem
      have hsub : (Finset.univ.filter fun t : Fin m ↦ (f ∘ y) t = f v) =
          Finset.univ.filter fun t : Fin m ↦ y t = v := by ext t; simp [hf.eq_iff]
      rw [hsub]; exact hy111 v
    · have h0 : (Finset.univ.filter fun t : Fin m ↦ (f ∘ y) t = j) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun t _ ht ↦ hmem ⟨y t, ht⟩
      rw [h0, Finset.card_empty]; simp

private lemma adj_triple_contra {m : ℕ} {p : Fin (m + 1)} {u v w : Fin (m + 2)}
    (huv : u < v) (hvw : v < w) (hu : u = p.castSucc ∨ u = p.succ)
    (hw : w = p.castSucc ∨ w = p.succ) : False := by
  have h01 := Fin.lt_def.mp huv; have h12 := Fin.lt_def.mp hvw
  rcases hu with rfl | rfl <;> rcases hw with rfl | rfl <;>
    simp [Fin.val_castSucc, Fin.val_succ] at h01 h12 <;> omega

private lemma avoids_twoInsert_adj_aba {m : ℕ} {α : Type*} [LinearOrder α] (p : Fin (m + 1))
    (a : α) (y : Fin m → α) {σ : List ℕ} (hlen : σ.length = 3)
    (heq : σ[0]'(by omega) = σ[2]'(by omega)) (hy_av : AvoidsList y σ)
    (hord : ((∀ t, y t < a) ∧ σ[1]'(by omega) < σ[0]'(by omega)) ∨
      ((∀ t, a < y t) ∧ σ[0]'(by omega) < σ[1]'(by omega))) :
    AvoidsList (twoInsert .adj p a y) σ := by
  have hy_ne : ∀ t, y t ≠ a :=
    hord.elim (fun h t ↦ ne_of_lt (h.1 t)) fun h t ↦ ne_of_gt (h.1 t)
  refine avoids_twoInsert_of_ne .adj p a y hy_av fun e he hiso r ha ↦ ?_
  have hne : ∀ i, twoInsert .adj p a y i = a ↔ i = p.castSucc ∨ i = p.succ := fun i ↦ by
    simpa [outerPos_adj, Fin.succAbove_castSucc_self] using
      twoInsert_eq_val_iff .adj p a y hy_ne i
  let r0 : Fin σ.length := ⟨0, by omega⟩; let r1 : Fin σ.length := ⟨1, by omega⟩
  let r2 : Fin σ.length := ⟨2, by omega⟩
  have hr01 : r0 < r1 := Fin.lt_def.mpr (by simp [r0, r1])
  have hr12 : r1 < r2 := Fin.lt_def.mpr (by simp [r1, r2])
  have h02 := iso_eq_of hiso (r := r0) (s := r2) heq
  have he0 : twoInsert .adj p a y (e r0) ≠ a := fun h0 ↦ adj_triple_contra
    (he hr01) (he hr12) ((hne _).mp h0) ((hne _).mp (h02.symm.trans h0))
  rcases show r = r0 ∨ r = r1 ∨ r = r2 by
      rcases show r.1 = 0 ∨ r.1 = 1 ∨ r.1 = 2 by omega with h | h | h <;>
        [exact Or.inl (Fin.ext h); exact Or.inr (Or.inl (Fin.ext h));
          exact Or.inr (Or.inr (Fin.ext h))] with rfl | rfl | rfl
  · exact he0 ha
  · rcases hord with ⟨hy, h10⟩ | ⟨hy, h01⟩
    · exact not_lt.mpr (twoInsert_forall (P := (· ≤ a)) .adj p a y le_rfl
        (fun t ↦ le_of_lt (hy t)) (e r0)) (lt_of_eq_of_lt ha.symm (iso_lt_of hiso h10))
    · exact not_lt.mpr (twoInsert_forall (P := (a ≤ ·)) .adj p a y le_rfl
        (fun t ↦ le_of_lt (hy t)) (e r0)) (lt_of_lt_of_eq (iso_lt_of hiso h01) ha)
  · exact he0 (h02.trans ha)

/-- Pair-inserting a strict maximum preserves avoidance of `pat212` (adjacent) or `pat122`
(first and inner). -/
theorem avoids_max_twoInsert {m : ℕ} {α : Type*} [LinearOrder α] {σ : List ℕ}
    (hσ : σ = pat212 ∨ σ = pat122) (p : Fin (m + 1)) (a : α) (y : Fin m → α)
    (hy : ∀ t, y t < a) (hy_av : AvoidsList y σ) :
    AvoidsList (twoInsert (if σ = pat212 then .adj else .first) p a y) σ := by
  rcases hσ with rfl | rfl
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    exact avoids_twoInsert_adj_aba p a y rfl rfl hy_av (Or.inl ⟨hy, by decide⟩)
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)]
    refine avoids_twoInsert_of_ne .first p a y hy_av fun e he hiso r ha ↦ ?_
    have hne : ∀ i, twoInsert .first p a y i = a ↔ i = 0 ∨ i = p.succ := fun i ↦ by
      simpa [outerPos_first, Fin.succAbove_zero] using
        twoInsert_eq_val_iff .first p a y (fun t ↦ ne_of_lt (hy t)) i
    have h12 := iso_eq_of hiso (r := 1) (s := 2) (by decide)
    have hnz : ∀ {r : Fin 3}, 0 < r → e r ≠ 0 :=
      fun hr ↦ Fin.ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) (he hr))
    have he1 : twoInsert .first p a y (e 1) ≠ a := fun h1 ↦ (he (by decide : (1 : Fin 3) < 2)).ne
      ((((hne _).mp h1).resolve_left (hnz (by decide))).trans
        (((hne _).mp (h12.symm.trans h1)).resolve_left (hnz (by decide))).symm)
    fin_cases r; exacts [not_lt.mpr (twoInsert_forall (P := (· ≤ a)) .first p a y le_rfl
      (fun t ↦ le_of_lt (hy t)) (e 1)) (lt_of_eq_of_lt ha.symm
        (iso_lt_of hiso (r := 0) (s := 1) (by decide))), he1 ha, he1 (h12.trans ha)]

/-- Pair-inserting a strict minimum preserves avoidance of `pat121` (adjacent) or `pat112`
(inner and last). -/
theorem avoids_min_twoInsert {m : ℕ} {α : Type*} [LinearOrder α] {σ : List ℕ}
    (hσ : σ = pat121 ∨ σ = pat112) (p : Fin (m + 1)) (a : α) (y : Fin m → α)
    (hy : ∀ t, a < y t) (hy_av : AvoidsList y σ) :
    AvoidsList (twoInsert (if σ = pat121 then .adj else .last) p a y) σ := by
  rcases hσ with rfl | rfl
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    exact avoids_twoInsert_adj_aba p a y rfl rfl hy_av (Or.inr ⟨hy, by decide⟩)
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)]
    refine avoids_twoInsert_of_ne .last p a y hy_av fun e he hiso r ha ↦ ?_
    have hge := twoInsert_forall (P := (a ≤ ·)) .last p a y le_rfl (fun t ↦ le_of_lt (hy t))
    have hne : ∀ i, twoInsert .last p a y i = a ↔ i = Fin.last (m + 1) ∨ i = p.castSucc :=
      fun i ↦ by simpa [outerPos_last, succAbove_last] using
        twoInsert_eq_val_iff .last p a y (fun t ↦ ne_of_gt (hy t)) i
    have h01 := iso_eq_of hiso (r := 0) (s := 1) (by decide)
    have hnl : ∀ {r : Fin 3}, r < 2 → e r ≠ Fin.last (m + 1) :=
      fun hr ↦ Fin.ne_of_lt (lt_of_lt_of_le (he hr) (Fin.le_last _))
    have he0 : twoInsert .last p a y (e 0) ≠ a := fun h0 ↦ (he (by decide : (0 : Fin 3) < 1)).ne
      ((((hne _).mp h0).resolve_left (hnl (by decide))).trans
        (((hne _).mp (h01.symm.trans h0)).resolve_left (hnl (by decide))).symm)
    fin_cases r; exacts [he0 ha, he0 (h01.trans ha),
      not_lt.mpr (hge (e 1)) (lt_of_lt_of_eq (iso_lt_of hiso (r := 1) (s := 2) (by decide)) ha)]

private lemma strictMono3 {n : ℕ} {a b c : Fin n} (hab : a < b) (hbc : b < c) :
    StrictMono ![a, b, c] := fun r s hrs ↦ by
  fin_cases r <;> fin_cases s
  all_goals first | exact absurd hrs (by decide) | exact hab | exact lt_trans hab hbc | exact hbc

private lemma not_avoids_triple {n : ℕ} {x : Fin n → Fin n} (u v w : Fin n)
    (huv : u < v) (hvw : v < w) {σ : List ℕ} (hlen : σ.length = 3)
    (h : ∀ r s : Fin 3, x (![u, v, w] r) < x (![u, v, w] s) ↔
      σ[r.1]'(by omega) < σ[s.1]'(by omega)) : ¬ AvoidsList x σ := fun hav ↦ by
  rw [avoidsList_iff] at hav
  refine hav ⟨![u, v, w] ∘ Fin.cast hlen, (strictMono3 huv hvw).comp (fun _ _ lt ↦ lt), ?_⟩
  intro r s; simpa [Function.comp_apply] using h (r.cast hlen) (s.cast hlen)

private lemma exists_two_pos_of_card_filter_eq_two {n : ℕ} (x : Fin n → Fin n) (a : Fin n)
    (hc : (Finset.univ.filter fun i : Fin n ↦ x i = a).card = 2) :
    ∃ i₁ i₂ : Fin n, i₁ < i₂ ∧ ∀ i, x i = a ↔ i = i₁ ∨ i = i₂ := by
  obtain ⟨u, v, huv, hS⟩ := Finset.card_eq_two.mp hc
  have hmem : ∀ i : Fin n, x i = a ↔ i = u ∨ i = v := fun i ↦ by
    simpa [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] using
      Finset.ext_iff.mp hS i
  rcases lt_or_gt_of_ne huv with h | h
  exacts [⟨u, v, h, hmem⟩, ⟨v, u, h, fun i ↦ (hmem i).trans or_comm⟩]

private lemma adj_of_avoids_aba {m : ℕ} {x : Fin (m + 2) → Fin (m + 2)} {a : Fin (m + 2)}
    {σ : List ℕ} (hav : AvoidsList x σ) {i₁ i₂ : Fin (m + 2)} (hi₁₂ : i₁ < i₂)
    (hx1 : x i₁ = a) (hx2 : x i₂ = a)
    (hmid : ∀ i, i₁ < i → i < i₂ → (x i < a ∧ σ = pat212) ∨ (a < x i ∧ σ = pat121)) :
    i₂.1 = i₁.1 + 1 := by
  by_contra hne; have hlt : i₁.1 + 1 < i₂.1 := by have := Fin.lt_def.mp hi₁₂; omega
  let mid : Fin (m + 2) := ⟨i₁.1 + 1, by omega⟩
  have h1m : i₁ < mid := Fin.lt_def.mpr (by dsimp [mid]; omega)
  have hm2 : mid < i₂ := Fin.lt_def.mpr (by dsimp [mid]; omega)
  rcases hmid mid h1m hm2 with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;>
    exact absurd hav (not_avoids_triple i₁ mid i₂ h1m hm2 rfl fun r s ↦ by
      have hnot := not_lt_of_gt h; fin_cases r <;> fin_cases s <;> dsimp only <;>
        simp [hx1, hx2, h, hnot])

/-- Locate the two positions attaining the maximum `a` in a `pat212`- or `pat122`-avoiding
word. -/
theorem extract_two_pos_max {m : ℕ} {x : Fin (m + 2) → Fin (m + 2)} {a : Fin (m + 2)}
    {σ : List ℕ} (hσ : σ = pat212 ∨ σ = pat122) (hav : AvoidsList x σ)
    (hle : ∀ i, x i ≤ a) (hc : (Finset.univ.filter fun i : Fin (m + 2) ↦ x i = a).card = 2) :
    let mode := if σ = pat212 then TwoMode.adj else TwoMode.first
    ∃ p : Fin (m + 1), x (outerPos mode p) = a ∧ x ((outerPos mode p).succAbove p) = a ∧
      ∀ t : Fin m, x ((outerPos mode p).succAbove (p.succAbove t)) < a := by
  intro mode; obtain ⟨i₁, i₂, hi₁₂, hmem⟩ := exists_two_pos_of_card_filter_eq_two x a hc
  have hlt : ∀ i, i ≠ i₁ → i ≠ i₂ → x i < a := fun i _ _ ↦
    lt_of_le_of_ne (hle i) fun h ↦ by rcases (hmem i).mp h with rfl | rfl <;> contradiction
  have hx1 := (hmem i₁).mpr (Or.inl rfl); have hx2 := (hmem i₂).mpr (Or.inr rfl)
  obtain ⟨p, hp1, hp2⟩ : ∃ p : Fin (m + 1),
      outerPos mode p = i₁ ∧ (outerPos mode p).succAbove p = i₂ := by
    rcases hσ with rfl | rfl
    · have hadj := adj_of_avoids_aba hav hi₁₂ hx1 hx2 fun i h1 h2 ↦ Or.inl
        ⟨hlt i (Fin.ne_of_gt h1) (Fin.ne_of_lt h2), rfl⟩
      let p : Fin (m + 1) := ⟨i₁.1, by omega⟩
      have hm : mode = .adj := rfl
      have hs : (outerPos .adj p).succAbove p = p.succ := Fin.succAbove_castSucc_self p
      refine ⟨p, by rw [hm]; exact Fin.ext rfl, Fin.ext (by rw [hm, hs]; simp [p, hadj])⟩
    · have hi1 : i₁ = 0 := by_contra fun hne ↦ by
        have h0 := Fin.pos_of_ne_zero hne
        have hl := hlt 0 (Ne.symm hne) (Fin.ne_of_lt (h0.trans hi₁₂)); have hn := not_lt_of_gt hl
        exact absurd hav (not_avoids_triple 0 i₁ i₂ h0 hi₁₂ rfl fun r s ↦ by
          fin_cases r <;> fin_cases s <;> dsimp only <;> simp [hx1, hx2, hl, hn])
      have hm : mode = .first := ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)
      exact ⟨i₂.pred (Fin.ne_of_gt (hi1 ▸ hi₁₂)), by rw [hm, outerPos_first]; exact hi1.symm,
        by simp [hm, outerPos_first]⟩
  exact ⟨p, hp1 ▸ hx1, hp2 ▸ hx2, fun t ↦ hlt _ (hp1 ▸ Fin.succAbove_ne _ _)
    (hp2 ▸ (Fin.strictMono_succAbove _).injective.ne (Fin.succAbove_ne p t))⟩

/-- Locate the two positions equal to `0` in a `pat121`- or `pat112`-avoiding word. -/
theorem extract_two_pos_min {m : ℕ} {x : Fin (m + 2) → Fin (m + 2)}
    {σ : List ℕ} (hσ : σ = pat121 ∨ σ = pat112) (hav : AvoidsList x σ)
    (hc : (Finset.univ.filter fun i : Fin (m + 2) ↦ x i = 0).card = 2) :
    let mode := if σ = pat121 then TwoMode.adj else TwoMode.last
    ∃ p : Fin (m + 1), x (outerPos mode p) = 0 ∧ x ((outerPos mode p).succAbove p) = 0 ∧
      ∀ t : Fin m, (0 : Fin (m + 2)) < x ((outerPos mode p).succAbove (p.succAbove t)) := by
  intro mode; obtain ⟨i₁, i₂, hi₁₂, hmem⟩ := exists_two_pos_of_card_filter_eq_two x 0 hc
  have hgt : ∀ i, i ≠ i₁ → i ≠ i₂ → (0 : Fin (m + 2)) < x i := fun i _ _ ↦
    Fin.pos_of_ne_zero fun h ↦ by rcases (hmem i).mp h with rfl | rfl <;> contradiction
  have hx1 := (hmem i₁).mpr (Or.inl rfl); have hx2 := (hmem i₂).mpr (Or.inr rfl)
  obtain ⟨p, hpair⟩ : ∃ p : Fin (m + 1),
      (outerPos mode p = i₁ ∧ (outerPos mode p).succAbove p = i₂) ∨
      (outerPos mode p = i₂ ∧ (outerPos mode p).succAbove p = i₁) := by
    rcases hσ with rfl | rfl
    · have hadj := adj_of_avoids_aba hav hi₁₂ hx1 hx2 fun i h1 h2 ↦ Or.inr
        ⟨hgt i (Fin.ne_of_gt h1) (Fin.ne_of_lt h2), rfl⟩
      let p : Fin (m + 1) := ⟨i₁.1, by omega⟩
      have hm : mode = .adj := rfl
      have hs : (outerPos .adj p).succAbove p = p.succ := Fin.succAbove_castSucc_self p
      exact ⟨p, Or.inl ⟨by rw [hm]; exact Fin.ext rfl,
        Fin.ext (by rw [hm, hs]; simp [p, hadj])⟩⟩
    · have hi2 : i₂ = Fin.last (m + 1) := by_contra fun hne ↦ by
        have hlt := lt_of_le_of_ne (Fin.le_last i₂) hne
        have hl := hgt _ (Fin.ne_of_gt (hi₁₂.trans hlt)) (Fin.ne_of_gt hlt)
        have hn := not_lt_of_gt hl
        exact absurd hav (not_avoids_triple i₁ i₂ (Fin.last (m + 1)) hi₁₂ hlt rfl fun r s ↦ by
          fin_cases r <;> fin_cases s <;> dsimp only <;> simp [hx1, hx2, hl, hn])
      have hm : mode = .last := ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)
      let p : Fin (m + 1) := i₁.castPred (Fin.ne_of_lt (hi2 ▸ hi₁₂))
      exact ⟨p, Or.inr ⟨by rw [hm, outerPos_last]; exact hi2.symm,
        by simp [hm, outerPos_last, succAbove_last, p]⟩⟩
  rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨p, h1 ▸ hx1, h2 ▸ hx2, fun t ↦ hgt _ (h1 ▸ Fin.succAbove_ne _ _)
      (h2 ▸ (Fin.strictMono_succAbove _).injective.ne (Fin.succAbove_ne p t))⟩
  · exact ⟨p, h1 ▸ hx2, h2 ▸ hx1, fun t ↦ hgt _
      (h2 ▸ (Fin.strictMono_succAbove _).injective.ne (Fin.succAbove_ne p t))
      (h1 ▸ Fin.succAbove_ne _ _)⟩

/-! ### Parking-function preservation and general insertion bijections -/

/-- If `x` hits `0, …, r` with `0` twice, at least `r + 2` entries are `≤ r`. -/
theorem card_le_of_mex_and_doubleZero {n r : ℕ} {x : Fin n → Fin n} (hr : r < n)
    (hm : ∀ j < r + 1, ∃ i : Fin n, (x i : ℕ) = j)
    (hc0 : (Finset.univ.filter fun i : Fin n ↦ x i = ⟨0, by omega⟩).card = 2) :
    r + 2 ≤ (Finset.univ.filter fun i : Fin n ↦ x i ≤ ⟨r, hr⟩).card := by
  induction r with
  | zero =>
    convert hc0.ge using 2; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, Fin.ext_iff]; omega
  | succ r ih =>
    obtain ⟨i0, hi0⟩ := hm (r + 1) (by omega)
    have hnot : i0 ∉ Finset.univ.filter fun i : Fin n ↦ x i ≤ ⟨r, by omega⟩ := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.not_le, Fin.lt_def]; omega
    have hle := Finset.card_le_card (show insert i0
        (Finset.univ.filter fun i : Fin n ↦ x i ≤ ⟨r, by omega⟩) ⊆
        Finset.univ.filter fun i : Fin n ↦ x i ≤ ⟨r + 1, hr⟩ from fun i hi ↦ by
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
        at hi ⊢; rcases hi with rfl | hi <;> omega)
    rw [Finset.card_insert_of_notMem hnot] at hle
    have := ih (by omega) fun j hj ↦ hm j (by omega); omega

/-- Forward parking-function preservation when inserting `c` copies of `a` into `y`. -/
theorem isPF_of_insert_le {m n : ℕ} (hm : m ≤ n) (c : ℕ) (a : Fin n)
    (g : Fin n → Fin n) (y : Fin m → Fin m) (ha : a.1 ≤ m)
    (hc : ∀ j : Fin n, (Finset.univ.filter fun i : Fin n ↦ g i ≤ j).card =
      (if a ≤ j then c else 0) + (Finset.univ.filter fun t : Fin m ↦ (y t).castLE hm ≤ j).card)
    (hcn : c + m = n) (hpf : IsParkingFunction y) : IsParkingFunction g := by
  rw [isParkingFunction_iff]; intro j; rw [hc j]
  by_cases hj : j.1 < m
  · have hsub : (Finset.univ.filter fun t : Fin m ↦ (y t).castLE hm ≤ j) =
        Finset.univ.filter fun t : Fin m ↦ y t ≤ ⟨j.1, hj⟩ := Finset.ext fun t ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, Fin.val_castLE]
    have hpf' := isParkingFunction_iff.mp hpf ⟨j.1, hj⟩
    rw [hsub]; dsimp at hpf'; split_ifs <;> omega
  · have hall : (Finset.univ.filter fun t : Fin m ↦ (y t).castLE hm ≤ j) = Finset.univ :=
      Finset.filter_eq_self.mpr fun t _ ↦ Fin.le_def.mpr (by have := (y t).isLt; simp; omega)
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Fin.le_def.mpr (by omega) : a ≤ j) h),
      hall, Finset.card_univ, Fintype.card_fin]; have := j.isLt; omega

/-- Backward parking-function preservation when `y` lies strictly below `a`. -/
theorem isPF_of_insert_lt_bwd {m n : ℕ} (hm : m ≤ n) (c : ℕ) (a : Fin n)
    (x : Fin n → Fin n) (y : Fin m → Fin m)
    (hc : ∀ j : Fin n, (Finset.univ.filter fun i : Fin n ↦ x i ≤ j).card =
      (if a ≤ j then c else 0) + (Finset.univ.filter fun t : Fin m ↦ (y t).castLE hm ≤ j).card)
    (hlt : ∀ t : Fin m, (y t).1 < a.1) (hpf : IsParkingFunction x) : IsParkingFunction y := by
  rw [isParkingFunction_iff]; intro j
  by_cases hj : j.1 < a.1
  · have hpf' := isParkingFunction_iff.mp hpf (j.castLE hm); have hc' := hc (j.castLE hm)
    have hsub : (Finset.univ.filter fun t : Fin m ↦ (y t).castLE hm ≤ j.castLE hm) =
        Finset.univ.filter fun t : Fin m ↦ y t ≤ j := Finset.ext fun t ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, Fin.val_castLE]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by simp [Fin.lt_def, hj])), zero_add, hsub] at hc'
    simp only [Fin.val_castLE] at hpf'; omega
  · have hall : (Finset.univ.filter fun t : Fin m ↦ y t ≤ j) = Finset.univ :=
      Finset.filter_eq_self.mpr fun t _ ↦ Fin.le_def.mpr (le_trans (le_of_lt (hlt t)) (by omega))
    rw [hall, Finset.card_univ, Fintype.card_fin]; have := j.isLt; omega

/-- Inserting `a` into `Fin.castSucc ∘ y` preserves `IsParkingFunction`. -/
theorem isPF_insertAt_castSucc {m : ℕ} (p a : Fin (m + 1)) {y : Fin m → Fin m}
    (hpf : IsParkingFunction y) : IsParkingFunction (insertAt p a (fun t ↦ (y t).castSucc)) :=
  isPF_of_insert_le (Nat.le_succ m) 1 a _ y (Nat.lt_succ_iff.mp a.isLt)
    (fun j ↦ card_filter_insertAt p a (fun t ↦ (y t).castSucc) (· ≤ j)) (by omega) hpf

/-- Removing a unique entry `a` above all remaining entries preserves `IsParkingFunction`. -/
theorem isPF_of_insertAt_castSucc {m : ℕ} (p a : Fin (m + 1))
    {x : Fin (m + 1) → Fin (m + 1)} (hpf : IsParkingFunction x) (hxp : x p = a)
    (hlt : ∀ t : Fin m, (x (p.succAbove t)).1 < a.1) :
    IsParkingFunction (fun t : Fin m ↦ ⟨(x (p.succAbove t)).1, by have := hlt t; omega⟩) :=
  isPF_of_insert_lt_bwd (Nat.le_succ m) 1 a x _ (fun j ↦ by
    have hc := card_filter_insertAt p a (fun t ↦
      (⟨(x (p.succAbove t)).1, by have := hlt t; omega⟩ : Fin m).castSucc) (· ≤ j)
    have hxeq : x = insertAt p a (fun t ↦
        (⟨(x (p.succAbove t)).1, by have := hlt t; omega⟩ : Fin m).castSucc) :=
      eq_insertAt_iff.mpr ⟨hxp, funext fun _ ↦ Fin.ext rfl⟩
    rwa [← hxeq] at hc) hlt hpf

/-- Inserting `0` into `Fin.succ ∘ y` preserves `IsParkingFunction`. -/
theorem isPF_insertAt_succ {m : ℕ} (p : Fin (m + 1)) {y : Fin m → Fin m}
    (hpf : IsParkingFunction y) : IsParkingFunction (insertAt p 0 (fun t ↦ (y t).succ)) := by
  rw [isParkingFunction_iff]; intro j; rw [card_filter_insertAt p 0 _ (· ≤ j)]
  cases j using Fin.cases with
  | zero => simp
  | succ j' =>
    have hsub : (Finset.univ.filter fun t : Fin m ↦ (y t).succ ≤ j'.succ) =
        Finset.univ.filter fun t : Fin m ↦ y t ≤ j' := by ext t; simp [Fin.succ_le_succ_iff]
    have hpf' := isParkingFunction_iff.mp hpf j'; rw [hsub]; simp only [Fin.zero_le, ↓reduceIte]
    dsimp at hpf' ⊢; omega

/-- Removing a unique `0` entry and decrementing all remaining entries preserves
`IsParkingFunction`. -/
theorem isPF_of_insertAt_succ {m : ℕ} (p : Fin (m + 1))
    {x : Fin (m + 1) → Fin (m + 1)} (hpf : IsParkingFunction x) (hxp : x p = 0)
    (hne : ∀ t : Fin m, x (p.succAbove t) ≠ 0) :
    IsParkingFunction (fun t : Fin m ↦ (x (p.succAbove t)).pred (hne t)) := by
  let y : Fin m → Fin m := fun t ↦ (x (p.succAbove t)).pred (hne t)
  rw [isParkingFunction_iff]; intro j; have hpf' := isParkingFunction_iff.mp hpf j.succ
  have hc := card_filter_insertAt p 0 (fun t ↦ (y t).succ) (fun v ↦ v ≤ j.succ)
  rw [← eq_insertAt_iff.mpr ⟨hxp, funext fun t ↦ by simp [y, Fin.succ_pred]⟩,
    ite_eq_left_iff.mpr (fun h ↦ absurd (Fin.zero_le j.succ) h)] at hc
  have hsub : (Finset.univ.filter fun t : Fin m ↦ (y t).succ ≤ j.succ) =
      Finset.univ.filter fun t : Fin m ↦ y t ≤ j := by ext t; simp [Fin.succ_le_succ_iff]
  rw [hsub] at hc; simp only [Fin.val_succ] at hpf'; dsimp only [y] at hc; omega

/-- Inserting a strict maximum `a` preserves avoidance of `pat212` or `pat122`. -/
theorem avoids_insertAt_castSucc {m : ℕ} {σ : List ℕ} (hσ : σ = pat212 ∨ σ = pat122)
    (p a : Fin (m + 1)) {y : Fin m → Fin m} (hlt : ∀ t, (y t).1 < a.1)
    (hy : AvoidsList y σ) : AvoidsList (insertAt p a (Fin.castSucc ∘ y)) σ := by
  have hno : ∀ r : Fin σ.length, ∃ s : Fin σ.length, s ≠ r ∧ σ[r] ≤ σ[s] := by
    rcases hσ with rfl | rfl <;> intro r <;> fin_cases r
    exacts [⟨2, by decide, by decide⟩, ⟨2, by decide, by decide⟩, ⟨0, by decide, by decide⟩,
      ⟨2, by decide, by decide⟩, ⟨2, by decide, by decide⟩, ⟨1, by decide, by decide⟩]
  refine (avoidsList_insertAt_of_ext p a _ fun e he hiso r hr ↦ ?_).mpr
    ((avoidsList_comp_strictMono_left (fun _ _ h ↦ Fin.castSucc_lt_castSucc_iff.mpr h) σ).mpr hy)
  obtain ⟨s, hsr, _⟩ := hno r
  obtain ⟨t, ht⟩ := Fin.exists_succAbove_eq (hr ▸ he.injective.ne hsr)
  have h1 : insertAt p a (Fin.castSucc ∘ y) (e s) < insertAt p a (Fin.castSucc ∘ y) (e r) := by
    rw [← ht, hr, insertAt_apply_succAbove, insertAt_apply_same]
    exact Fin.lt_def.mpr (by simpa using hlt t)
  have := ((isOrderIsomorphic_def _ _).mp hiso s r).mp h1; omega

/-- Inserting a unique `0` into `Fin.succ ∘ y` preserves avoidance of `pat121` or `pat112`. -/
theorem avoids_insertAt_succ {m : ℕ} {σ : List ℕ} (hσ : σ = pat121 ∨ σ = pat112)
    (p : Fin (m + 1)) {y : Fin m → Fin m} (hy : AvoidsList y σ) :
    AvoidsList (insertAt p 0 (Fin.succ ∘ y)) σ := by
  have hno : ∀ r : Fin σ.length, ∃ s : Fin σ.length, s ≠ r ∧ σ[s] ≤ σ[r] := by
    rcases hσ with rfl | rfl <;> intro r <;> fin_cases r
    exacts [⟨2, by decide, by decide⟩, ⟨0, by decide, by decide⟩, ⟨0, by decide, by decide⟩,
      ⟨1, by decide, by decide⟩, ⟨0, by decide, by decide⟩, ⟨0, by decide, by decide⟩]
  refine (avoidsList_insertAt_of_ext p 0 _ fun e he hiso r hr ↦ ?_).mpr
    ((avoidsList_comp_strictMono_left (fun _ _ h ↦ Fin.succ_lt_succ_iff.mpr h) σ).mpr hy)
  obtain ⟨s, hsr, _⟩ := hno r
  obtain ⟨t, ht⟩ := Fin.exists_succAbove_eq (hr ▸ he.injective.ne hsr)
  have h1 : insertAt p 0 (Fin.succ ∘ y) (e r) < insertAt p 0 (Fin.succ ∘ y) (e s) := by
    rw [← ht, hr, insertAt_apply_succAbove, insertAt_apply_same]; exact Fin.succ_pos _
  have := ((isOrderIsomorphic_def _ _).mp hiso r s).mp h1; omega

private lemma card_bij_avoiding {n m c : ℕ} {σ : List ℕ}
    (g : Fin (m + 1) → (Fin m → Fin n) → (Fin n → Fin n)) (a : Fin n) (f : Fin m → Fin n)
    (hf_mono : StrictMono f) (hc2 : c ≤ 2) (P : (Fin n → Fin n) → Prop) [DecidablePred P]
    (Q : (Fin m → Fin m) → Prop) [DecidablePred Q]
    (hcard : ∀ p w j, (Finset.univ.filter fun i : Fin n ↦ g p w i = j).card =
      (if a = j then c else 0) + (Finset.univ.filter fun t : Fin m ↦ w t = j).card)
    (hinj : ∀ p₁ w₁ p₂ w₂, (∀ t, w₁ t ≠ a) → (∀ t, w₂ t ≠ a) →
      g p₁ w₁ = g p₂ w₂ → p₁ = p₂ ∧ w₁ = w₂)
    (hemb : ∀ p w, ∃ emb : Fin m → Fin n, StrictMono emb ∧ g p w ∘ emb = w)
    (hy_ne : ∀ y : Fin m → Fin m, Q y → ∀ t : Fin m, f (y t) ≠ a)
    (hσ_fwd : ∀ p (y : Fin m → Fin m), AvoidsList y σ → Q y → AvoidsList (g p (f ∘ y)) σ)
    (hPQ_fwd : ∀ p (y : Fin m → Fin m), IsParkingFunction y → Q y →
      IsParkingFunction (g p (f ∘ y)) ∧ P (g p (f ∘ y)))
    (hPQ_bwd : ∀ x : Fin n → Fin n, x ∈ avoidingParkingFunctions n {pat111, σ} → P x →
      ∃ p : Fin (m + 1), ∃ y : Fin m → Fin m, g p (f ∘ y) = x ∧ IsParkingFunction y ∧ Q y) :
    ((avoidingParkingFunctions n {pat111, σ}).filter P).card =
      (m + 1) * ((avoidingParkingFunctions m {pat111, σ}).filter Q).card := by
  conv_rhs => rw [← Fintype.card_fin (m + 1), ← Finset.card_univ, ← Finset.card_product]
  refine (Finset.card_bij (fun (p : Fin (m + 1) × (Fin m → Fin m)) _ ↦ g p.1 (f ∘ p.2))
    ?_ ?_ ?_).symm
  · rintro ⟨p, y⟩ ha; simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter]
      at ha ⊢
    have hm := mem_avoidingParkingFunctions.mp ha.1; obtain ⟨hpf, hP⟩ := hPQ_fwd p y hm.1 ha.2
    exact ⟨mem_avoidingParkingFunctions.mpr ⟨hpf, fun τ hτ ↦ (Set.mem_insert_iff.mp hτ).elim
      (fun h ↦ h ▸ avoids_pat111_of_card_eq (g p (f ∘ y)) a f hf_mono.injective y
        (hy_ne y ha.2) hc2 (hcard p (f ∘ y)) (hm.2 pat111 (Set.mem_insert _ _)))
      fun h ↦ (Set.mem_singleton_iff.mp h) ▸
        hσ_fwd p y (hm.2 σ (Set.mem_insert_of_mem _ rfl)) ha.2⟩, hP⟩
  · rintro ⟨p₁, y₁⟩ ha₁ ⟨p₂, y₂⟩ ha₂ heq
    simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter] at ha₁ ha₂
    obtain ⟨hp, hy_eq⟩ := hinj p₁ (f ∘ y₁) p₂ (f ∘ y₂) (hy_ne y₁ ha₁.2) (hy_ne y₂ ha₂.2) heq
    exact Prod.ext hp (funext fun t ↦ hf_mono.injective (congrFun hy_eq t))
  · intro x hx; simp only [Finset.mem_filter] at hx
    obtain ⟨p, y, hgx, hpf_y, hQ_y⟩ := hPQ_bwd x hx.1 hx.2
    obtain ⟨emb, hemb_mono, hcomp⟩ := hemb p (f ∘ y)
    refine ⟨⟨p, y⟩, ?_, hgx⟩
    simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter,
      mem_avoidingParkingFunctions]
    exact ⟨⟨hpf_y, fun τ hτ ↦ (avoidsList_comp_strictMono_left hf_mono τ).mp <| hcomp ▸ hgx ▸
      avoidsList_comp_strictMono hemb_mono ((mem_avoidingParkingFunctions.mp hx.1).2 τ hτ)⟩, hQ_y⟩

/-- General `(m + 1)`-to-`1` insertion bijection for `insertAt`. -/
theorem card_bij_insertAt {m : ℕ} {σ : List ℕ} (a : Fin (m + 1)) (f : Fin m → Fin (m + 1))
    (hf_mono : StrictMono f) (P : (Fin (m + 1) → Fin (m + 1)) → Prop) [DecidablePred P]
    (Q : (Fin m → Fin m) → Prop) [DecidablePred Q]
    (hy_ne : ∀ y : Fin m → Fin m, Q y → ∀ t : Fin m, f (y t) ≠ a)
    (hσ_fwd : ∀ p (y : Fin m → Fin m), AvoidsList y σ → Q y → AvoidsList (insertAt p a (f ∘ y)) σ)
    (hPQ_fwd : ∀ p (y : Fin m → Fin m), IsParkingFunction y → Q y →
      IsParkingFunction (insertAt p a (f ∘ y)) ∧ P (insertAt p a (f ∘ y)))
    (hPQ_bwd : ∀ x : Fin (m + 1) → Fin (m + 1),
      x ∈ avoidingParkingFunctions (m + 1) {pat111, σ} → P x →
      ∃ p : Fin (m + 1), x p = a ∧
        ∃ y : Fin m → Fin m, f ∘ y = x ∘ p.succAbove ∧ IsParkingFunction y ∧ Q y) :
    ((avoidingParkingFunctions (m + 1) {pat111, σ}).filter P).card =
      (m + 1) * ((avoidingParkingFunctions m {pat111, σ}).filter Q).card :=
  card_bij_avoiding (fun p w ↦ insertAt p a w) a f hf_mono (by omega) P Q
    (fun p w j ↦ card_filter_insertAt p a w (· = j))
    (fun p₁ w₁ p₂ w₂ hw₁ _ heq ↦ by
      have hp : p₁ = p₂ := by_contra fun hne ↦ by
        obtain ⟨t, ht⟩ := Fin.exists_succAbove_eq (Ne.symm hne)
        have h1 : insertAt p₁ a w₁ p₂ = a := heq ▸ insertAt_apply_same p₂ a _
        rw [← ht, insertAt_apply_succAbove] at h1; exact hw₁ t h1
      subst hp; exact ⟨rfl, insertAt_right_injective p₁ a heq⟩)
    (fun p w ↦ ⟨p.succAbove, Fin.strictMono_succAbove p, insertAt_comp_succAbove p a w⟩)
    hy_ne hσ_fwd hPQ_fwd fun x hx hP ↦ by
      obtain ⟨p, hxp, y, hy_comp, hpf_y, hQ_y⟩ := hPQ_bwd x hx hP
      exact ⟨p, y, (eq_insertAt_iff.mpr ⟨hxp, hy_comp.symm⟩).symm, hpf_y, hQ_y⟩

/-- General `(m + 1)`-to-`1` pair-insertion bijection for `twoInsert`. -/
theorem card_bij_twoInsert {m : ℕ} {σ : List ℕ} (mode : TwoMode) (a : Fin (m + 2))
    (f : Fin m → Fin (m + 2)) (hf_mono : StrictMono f) (P : (Fin (m + 2) → Fin (m + 2)) → Prop)
    [DecidablePred P] (Q : (Fin m → Fin m) → Prop) [DecidablePred Q]
    (hy_ne : ∀ y : Fin m → Fin m, Q y → ∀ t : Fin m, f (y t) ≠ a)
    (hσ_fwd : ∀ p (y : Fin m → Fin m), AvoidsList y σ → Q y →
      AvoidsList (twoInsert mode p a (f ∘ y)) σ)
    (hPQ_fwd : ∀ p (y : Fin m → Fin m), IsParkingFunction y → Q y →
      IsParkingFunction (twoInsert mode p a (f ∘ y)) ∧ P (twoInsert mode p a (f ∘ y)))
    (hPQ_bwd : ∀ x : Fin (m + 2) → Fin (m + 2),
      x ∈ avoidingParkingFunctions (m + 2) {pat111, σ} → P x →
      ∃ p : Fin (m + 1), x (outerPos mode p) = a ∧ x ((outerPos mode p).succAbove p) = a ∧
        ∃ y : Fin m → Fin m, f ∘ y = x ∘ ((outerPos mode p).succAbove ∘ p.succAbove) ∧
          IsParkingFunction y ∧ Q y) :
    ((avoidingParkingFunctions (m + 2) {pat111, σ}).filter P).card =
      (m + 1) * ((avoidingParkingFunctions m {pat111, σ}).filter Q).card :=
  card_bij_avoiding (fun p w ↦ twoInsert mode p a w) a f hf_mono le_rfl P Q
    (fun p w j ↦ card_filter_twoInsert mode p a w (· = j)) (fun _ _ _ _ ↦ twoInsert_inj mode)
    (fun p w ↦ ⟨(outerPos mode p).succAbove ∘ p.succAbove,
      (Fin.strictMono_succAbove _).comp (Fin.strictMono_succAbove p),
      funext (twoInsert_apply_rest mode p a w)⟩)
    hy_ne hσ_fwd hPQ_fwd fun x hx hP ↦ by
      obtain ⟨p, hx1, hx2, y, hy_comp, hpf_y, hQ_y⟩ := hPQ_bwd x hx hP
      exact ⟨p, y, (hy_comp ▸ eq_twoInsert_of mode p a x hx1 hx2).symm, hpf_y, hQ_y⟩

/-- Adjacent value-swap bijection exchanging occurrences of `a` with `b = a + 1`. -/
theorem card_swapVal_up_eq {n a b : ℕ} (S : Set (List ℕ)) (hb : b < n) (hab : a + 1 = b)
    (P Q : (Fin n → Fin n) → Prop) [DecidablePred P] [DecidablePred Q]
    (hP : ∀ x, x ∈ avoidingParkingFunctions n S → P x →
      (∀ i : Fin n, (x i : ℕ) ≠ b) ∧
      a + 1 ≤ (Finset.univ.filter fun i : Fin n ↦ (x i : ℕ) < a).card ∧
      Q (fun i ↦ if (x i : ℕ) = a then ⟨b, hb⟩ else x i))
    (hQ : ∀ y, y ∈ avoidingParkingFunctions n S → Q y →
      (∀ i : Fin n, (y i : ℕ) ≠ a) ∧
      P (fun i ↦ if (y i : ℕ) = b then ⟨a, by omega⟩ else y i)) :
    ((avoidingParkingFunctions n S).filter P).card =
      ((avoidingParkingFunctions n S).filter Q).card := by
  let up : (Fin n → Fin n) → Fin n → Fin n := fun x i ↦ if (x i : ℕ) = a then ⟨b, hb⟩ else x i
  let down : (Fin n → Fin n) → Fin n → Fin n :=
    fun y i ↦ if (y i : ℕ) = b then ⟨a, by omega⟩ else y i
  have iso : ∀ (u v : ℕ), u + 1 = v ∨ v + 1 = u → ∀ w : Fin n → Fin n, (∀ i, (w i : ℕ) ≠ v) →
      ∀ (hv : v < n), IsOrderIsomorphic (fun i ↦ if (w i : ℕ) = u then ⟨v, hv⟩ else w i) w := by
    intro u v huv w h hv i j; have := h i; have := h j
    simp only [Fin.lt_def, val_ite_mk]; rcases huv with rfl | rfl <;> split_ifs <;> omega
  refine Finset.card_nbij' up down (fun x hx ↦ ?_) (fun y hy ↦ ?_) (fun x hx ↦ ?_) (fun y hy ↦ ?_)
  · simp only [Finset.mem_coe, Finset.mem_filter] at hx ⊢
    obtain ⟨hno, hlt_cnt, hQx⟩ := hP x hx.1 hx.2
    have hx_mem := mem_avoidingParkingFunctions.mp hx.1
    have hpf : IsParkingFunction (up x) := isParkingFunction_iff.mpr fun j ↦ by
      by_cases hj : j.1 = a
      · refine le_trans (by omega) (le_trans hlt_cnt (Finset.card_le_card fun i hi ↦ ?_))
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, up, val_ite_mk]
          at hi ⊢; split_ifs <;> omega
      · refine le_trans (isParkingFunction_iff.mp hx_mem.1 j) (Finset.card_le_card fun i hi ↦ ?_)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, up, val_ite_mk]
          at hi ⊢; split_ifs <;> omega
    exact ⟨mem_avoidingParkingFunctions.mpr ⟨hpf, fun τ hτ ↦
      (avoidsList_congr_of_isOrderIsomorphic (iso a b (Or.inl hab) x hno hb) τ).mpr
        (hx_mem.2 τ hτ)⟩, hQx⟩
  · simp only [Finset.mem_coe, Finset.mem_filter] at hy ⊢
    obtain ⟨hno, hPy⟩ := hQ y hy.1 hy.2; have hy_mem := mem_avoidingParkingFunctions.mp hy.1
    refine ⟨mem_avoidingParkingFunctions.mpr ⟨isParkingFunction_of_le hy_mem.1 fun i ↦ by
        simp only [down, Fin.le_def, val_ite_mk]; split_ifs <;> omega,
      fun τ hτ ↦ (avoidsList_congr_of_isOrderIsomorphic
        (iso b a (Or.inr hab) y hno (by omega)) τ).mpr (hy_mem.2 τ hτ)⟩, hPy⟩
  · simp only [Finset.mem_coe, Finset.mem_filter] at hx; have hno := (hP x hx.1 hx.2).1
    funext i; apply Fin.ext; dsimp only [up, down]
    by_cases h : (x i : ℕ) = a <;> simp [h, hno i]
  · simp only [Finset.mem_coe, Finset.mem_filter] at hy; have hno := (hQ y hy.1 hy.2).1
    funext i; apply Fin.ext; dsimp only [up, down]
    by_cases h : (y i : ℕ) = b <;> simp [h, hno i]

/-! ### Value-shift map skipping `0` and `r + 1` -/

/-- Order-preserving embedding `Fin m → Fin (m + 2)` skipping `0` and `r + 1`. -/
def skipTwo (r : ℕ) {m : ℕ} (v : Fin m) : Fin (m + 2) :=
  if v.1 < r then ⟨v.1 + 1, by omega⟩ else ⟨v.1 + 2, by omega⟩

/-- Definitional unfolding lemma for `skipTwo`. -/
theorem skipTwo_def (r : ℕ) {m : ℕ} (v : Fin m) :
    skipTwo r v = if v.1 < r then ⟨v.1 + 1, by omega⟩ else ⟨v.1 + 2, by omega⟩ := by rfl

/-- Natural-number value of `skipTwo r v`. -/
theorem val_skipTwo (r : ℕ) {m : ℕ} (v : Fin m) :
    (skipTwo r v : ℕ) = if v.1 < r then v.1 + 1 else v.1 + 2 := by
  rw [skipTwo_def]; split_ifs <;> rfl

/-- `skipTwo r` is strictly monotone on `Fin m`. -/
theorem strictMono_skipTwo (r m : ℕ) : StrictMono (skipTwo r (m := m)) := fun u v huv ↦ by
  have := Fin.lt_def.mp huv; simp only [Fin.lt_def, val_skipTwo]; split_ifs <;> omega

/-- Every image of `skipTwo r` is strictly positive. -/
theorem skipTwo_pos (r : ℕ) {m : ℕ} (v : Fin m) : (0 : Fin (m + 2)) < skipTwo r v := by
  simp only [Fin.lt_def, Fin.val_zero, val_skipTwo]; split_ifs <;> omega

/-- `skipTwo r` never takes the value `r + 1`. -/
theorem skipTwo_ne_succ (r : ℕ) {m : ℕ} (v : Fin m) : (skipTwo r v : ℕ) ≠ r + 1 := by
  simp only [val_skipTwo]; split_ifs <;> omega

/-- `twoInsert mode p 0 (skipTwo r ∘ y)` has exactly two zero entries. -/
theorem card_zero_twoInsert_skipTwo (mode : TwoMode) {m : ℕ} (p : Fin (m + 1)) (r : ℕ)
    (y : Fin m → Fin m) :
    (Finset.univ.filter fun i : Fin (m + 2) ↦
      twoInsert mode p 0 (skipTwo r ∘ y) i = 0).card = 2 := by
  have hc := card_filter_twoInsert mode p 0 (skipTwo r ∘ y) (· = 0)
  have h0 : (Finset.univ.filter fun t : Fin m ↦ (skipTwo r ∘ y) t = 0) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun t _ ↦ ne_of_gt (skipTwo_pos r (y t))
  rw [h0, Finset.card_empty] at hc; simpa using hc

/-- Pair-inserting two zeros into `skipTwo r ∘ y` preserves `IsParkingFunction`. -/
theorem isPF_twoInsert_skipTwo (mode : TwoMode) {m : ℕ} (p : Fin (m + 1)) (r : ℕ)
    {y : Fin m → Fin m} (hpf : IsParkingFunction y) :
    IsParkingFunction (twoInsert mode p 0 (skipTwo r ∘ y)) := by
  rw [isParkingFunction_iff]; intro j; rw [card_filter_twoInsert_le]
  simp only [Fin.zero_le, ↓reduceIte]; by_cases hj : j.1 ≤ 1; · omega
  have hle := isParkingFunction_iff.mp hpf ⟨j.1 - 2, by omega⟩; dsimp at hle
  have := Finset.card_le_card (show
      (Finset.univ.filter fun t : Fin m ↦ y t ≤ ⟨j.1 - 2, by omega⟩) ⊆
      Finset.univ.filter fun t : Fin m ↦ (skipTwo r ∘ y) t ≤ j from fun t ht ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
      Fin.le_def, val_skipTwo] at ht ⊢; split_ifs <;> omega)
  omega

/-- Recovering `IsParkingFunction y` after removing two zeros via `skipTwo r`. -/
theorem isPF_of_twoInsert_skipTwo (mode : TwoMode) {m : ℕ} (p : Fin (m + 1)) (r : ℕ)
    {x : Fin (m + 2) → Fin (m + 2)} {y : Fin m → Fin m} (hpf : IsParkingFunction x)
    (hc0 : (Finset.univ.filter fun i : Fin (m + 2) ↦ x i = 0).card = 2)
    (hm : ∀ s < r + 1, ∃ i : Fin (m + 2), (x i : ℕ) = s) (_hr : r ≤ m)
    (hxeq : x = twoInsert mode p 0 (skipTwo r ∘ y)) : IsParkingFunction y := by
  rw [isParkingFunction_iff]; intro j
  by_cases hj : j.1 < r
  · have hle_cnt := card_le_of_mex_and_doubleZero (r := j.1 + 1) (by omega)
      (fun s hs ↦ hm s (by omega)) hc0
    have hc := card_filter_twoInsert_le mode p 0 (skipTwo r ∘ y) ⟨j.1 + 1, by omega⟩
    rw [← hxeq] at hc; simp only [Fin.zero_le, ↓reduceIte] at hc
    have := Finset.card_le_card (show
        (Finset.univ.filter fun t : Fin m ↦ (skipTwo r ∘ y) t ≤ ⟨j.1 + 1, by omega⟩) ⊆
        Finset.univ.filter fun t : Fin m ↦ y t ≤ j from fun t ht ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
        Fin.le_def, val_skipTwo] at ht ⊢; split_ifs at ht <;> omega)
    omega
  · have hpf' := isParkingFunction_iff.mp hpf ⟨j.1 + 2, by omega⟩
    have hc := card_filter_twoInsert_le mode p 0 (skipTwo r ∘ y) ⟨j.1 + 2, by omega⟩
    have hsub : (Finset.univ.filter fun t : Fin m ↦ (skipTwo r ∘ y) t ≤ ⟨j.1 + 2, by omega⟩) =
        Finset.univ.filter fun t : Fin m ↦ y t ≤ j := by
      ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
        Fin.le_def, val_skipTwo]; split_ifs <;> omega
    rw [← hxeq] at hc; simp only [Fin.zero_le, ↓reduceIte, hsub] at hc; dsimp only at hpf'; omega

end Papers.arxiv_2610_02489
