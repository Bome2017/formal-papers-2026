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

public import Papers.arxiv_2610_02489.DyckMotzkin
public import Papers.arxiv_2610_02489.PatternInsertion

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases

/-!
# Admissible-Position Counting and Single-Entry Insertion

Shared admissible-position infrastructure (`IsAdmissiblePos`, `admissiblePosCount`, `pAdm`),
base cases, and single-entry maximum insertion (`card_singleMax_pAdm`) for Theorem
`\label{thm: 112-122}` in Section 5 (`\label{sec:111-double}`) of Kassie Archer and
Robert P. Laudone, *Pattern restricted parking functions with limited preferences*
(`arXiv:2610.02489`), proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2610.02489».IsAdmissiblePos`, `Papers.«arxiv-2610.02489».admissiblePosCount`,
  `Papers.«arxiv-2610.02489».pAdm`: admissible insertion positions and the refined count
  $p_{n,k,\ell}$.
- `Papers.«arxiv-2610.02489».avoidingCount_eq_sum_pAdm`,
  `Papers.«arxiv-2610.02489».pAdm_one_one_two`, `Papers.«arxiv-2610.02489».pAdm_two_one_two`,
  `Papers.«arxiv-2610.02489».pAdm_one_eq_zero`,
  `Papers.«arxiv-2610.02489».pAdm_eq_zero_of_outside`: base cases and sum decomposition.
- `Papers.«arxiv-2610.02489».card_singleMax_pAdm`: bijection for inserting a unique largest entry.

## Source correspondence

* `Pattern-restricted-parking-functions.tex`:
  Section 5 (`\label{sec:111-double}`), lines 337–362 (`\label{thm: 112-122}`).
-/

public section

namespace Papers.arxiv_2610_02489

open Combinatorics

/-! ### Shared avoidance and insertion helpers -/

section Helpers

/-- A word avoiding `111` takes any natural value `a` at most twice. -/
theorem card_val_eq_le_two {n : ℕ} (x : Fin n → Fin n) (h111 : AvoidsList x pat111)
    (a : ℕ) : (Finset.univ.filter fun i : Fin n ↦ (x i : ℕ) = a).card ≤ 2 := by
  by_cases ha : a < n
  · have hfeq : (Finset.univ.filter fun i : Fin n ↦ (x i : ℕ) = a) =
        Finset.univ.filter fun i : Fin n ↦ x i = ⟨a, ha⟩ := by ext i; simp [Fin.ext_iff]
    rw [hfeq]; exact (avoids_pat111_iff x).mp h111 ⟨a, ha⟩
  · have h0 : (Finset.univ.filter fun i : Fin n ↦ (x i : ℕ) = a) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun i _ ↦ by have := (x i).isLt; omega
    rw [h0, Finset.card_empty]; omega

private lemma avoidsList_of_lt_length {n : ℕ} {α β : Type*} [LT α] [LT β]
    (x : Fin n → α) (σ : List β) (hn : n < σ.length) : AvoidsList x σ := by
  rw [avoidsList_iff]; rintro ⟨e, he, _⟩
  have hle := Fintype.card_le_of_injective e he.injective
  simp only [Fintype.card_fin] at hle; omega

private lemma iso_lt_of {α : Type*} [LT α] {σ : List ℕ} {w : Fin σ.length → α}
    (h : IsOrderIsomorphic w (fun i ↦ σ[i])) {r s : Fin σ.length} (hrs : σ[r] < σ[s]) :
    w r < w s := ((isOrderIsomorphic_def _ _).mp h r s).mpr hrs

private lemma iso_eq_of {α : Type*} [LinearOrder α] {σ : List ℕ} {w : Fin σ.length → α}
    (h : IsOrderIsomorphic w (fun i ↦ σ[i])) {r s : Fin σ.length} (hrs : σ[r] = σ[s]) :
    w r = w s := le_antisymm
  (not_lt.mp fun hlt ↦ by have := ((isOrderIsomorphic_def _ _).mp h s r).mp hlt; omega)
  (not_lt.mp fun hlt ↦ by have := ((isOrderIsomorphic_def _ _).mp h r s).mp hlt; omega)

private lemma strictMono_three {n : ℕ} {i₀ i₁ i₂ : Fin n} (h01 : i₀ < i₁) (h12 : i₁ < i₂) :
    StrictMono ![i₀, i₁, i₂] := fun r s hrs ↦ by
  fin_cases r <;> fin_cases s <;>
    first | exact absurd hrs (by decide) | exact h01 | exact h12 | exact lt_trans h01 h12

private lemma avoids_pat111_triple_iff {n : ℕ} {α : Type*} [LinearOrder α] (x : Fin n → α) :
    AvoidsList x pat111 ↔
      ∀ i j k : Fin n, i < j → j < k → ¬ (x i = x j ∧ x j = x k) := by
  rw [avoidsList_iff]
  refine ⟨fun h i j k hij hjk ⟨h1, h2⟩ ↦ h ⟨![i, j, k], strictMono_three hij hjk, fun r s ↦ by
      fin_cases r <;> fin_cases s <;> simp [← h2, ← h1]⟩,
    fun h ⟨e, he, hiso⟩ ↦ h (e 0) (e 1) (e 2) (he (by decide)) (he (by decide))
      ⟨iso_eq_of hiso (r := 0) (s := 1) (by decide),
        iso_eq_of hiso (r := 1) (s := 2) (by decide)⟩⟩

private lemma avoids_pat3_iff {n : ℕ} {α : Type*} [LinearOrder α] (x : Fin n → α)
    (p₀ p₁ p₂ : ℕ) (u v w : Fin 3) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) (isPeak : Bool)
    (heqσ : [p₀, p₁, p₂][u.1] = [p₀, p₁, p₂][v.1])
    (hordσ : if isPeak then [p₀, p₁, p₂][u.1] < [p₀, p₁, p₂][w.1]
      else [p₀, p₁, p₂][w.1] < [p₀, p₁, p₂][u.1]) :
    AvoidsList x [p₀, p₁, p₂] ↔
      ∀ i j k : Fin n, i < j → j < k →
        x (![i, j, k] u) = x (![i, j, k] v) →
        if isPeak then x (![i, j, k] w) ≤ x (![i, j, k] u)
        else x (![i, j, k] u) ≤ x (![i, j, k] w) := by
  rw [avoidsList_iff]
  have hull : ∀ r : Fin 3, r = u ∨ r = v ∨ r = w := fun r ↦ by
    have h1 := Fin.val_ne_of_ne huv; have h2 := Fin.val_ne_of_ne huw
    have h3 := Fin.val_ne_of_ne hvw
    rcases (by omega : r.1 = u.1 ∨ r.1 = v.1 ∨ r.1 = w.1) with h | h | h
    exacts [Or.inl (Fin.ext h), Or.inr (Or.inl (Fin.ext h)), Or.inr (Or.inr (Fin.ext h))]
  constructor
  · intro h i j k hij hjk heqx; by_contra hbad
    apply h ⟨![i, j, k], strictMono_three hij hjk, fun r s ↦ ?_⟩
    simp only [Function.comp_apply, Fin.getElem_fin]
    cases isPeak <;> simp only [Bool.false_eq_true, ↓reduceIte] at hordσ hbad <;>
      have hlt := not_le.mp hbad <;>
      rcases hull r with hr | hr | hr <;> rcases hull s with hs | hs | hs <;> rw [hr, hs] <;>
      simp only [← heqx, ← heqσ, lt_self_iff_false, hlt, hordσ, not_lt_of_gt hlt,
        not_lt_of_gt hordσ]
  · rintro h ⟨e, he, hiso⟩
    have hev : ∀ t : Fin 3, ![e 0, e 1, e 2] t = e t := fun t ↦ by fin_cases t <;> rfl
    have heqx : x (![e 0, e 1, e 2] u) = x (![e 0, e 1, e 2] v) := by
      rw [hev u, hev v]; exact iso_eq_of hiso heqσ
    have hle := h (e 0) (e 1) (e 2) (he (Fin.lt_def.mpr Nat.zero_lt_one))
      (he (Fin.lt_def.mpr Nat.one_lt_two)) heqx
    rw [hev u, hev w] at hle
    cases isPeak <;> simp only [Bool.false_eq_true, ↓reduceIte] at hordσ hle <;>
      exact not_le_of_gt (iso_lt_of hiso hordσ) hle

/-- A word avoids `112` iff whenever `i < j < k` and `x i = x j`, we have `x k ≤ x i`. -/
theorem avoids_pat112_iff {n : ℕ} {α : Type*} [LinearOrder α] (x : Fin n → α) :
    AvoidsList x pat112 ↔ ∀ i j k : Fin n, i < j → j < k → x i = x j → x k ≤ x i := by
  simpa using avoids_pat3_iff x 1 1 2 0 1 2 (by decide) (by decide) (by decide) true rfl (by decide)

/-- A word avoids `121` iff whenever `i < j < k` and `x i = x k`, we have `x j ≤ x i`. -/
theorem avoids_pat121_iff {n : ℕ} {α : Type*} [LinearOrder α] (x : Fin n → α) :
    AvoidsList x pat121 ↔ ∀ i j k : Fin n, i < j → j < k → x i = x k → x j ≤ x i := by
  simpa using avoids_pat3_iff x 1 2 1 0 2 1 (by decide) (by decide) (by decide) true rfl (by decide)

/-- A word avoids `212` iff whenever `i < j < k` and `x i = x k`, we have `x i ≤ x j`. -/
theorem avoids_pat212_iff {n : ℕ} {α : Type*} [LinearOrder α] (x : Fin n → α) :
    AvoidsList x pat212 ↔ ∀ i j k : Fin n, i < j → j < k → x i = x k → x i ≤ x j := by
  simpa using
    avoids_pat3_iff x 2 1 2 0 2 1 (by decide) (by decide) (by decide) false rfl (by decide)

/-- A word avoids `122` iff whenever `i < j < k` and `x j = x k`, we have `x j ≤ x i`. -/
theorem avoids_pat122_iff {n : ℕ} {α : Type*} [LinearOrder α] (x : Fin n → α) :
    AvoidsList x pat122 ↔ ∀ i j k : Fin n, i < j → j < k → x j = x k → x j ≤ x i := by
  simpa using
    avoids_pat3_iff x 1 2 2 1 2 0 (by decide) (by decide) (by decide) false rfl (by decide)

private lemma eq_insertAt_iff {m : ℕ} {α : Type*} {p : Fin (m + 1)} {a : α} {y : Fin m → α}
    {x : Fin (m + 1) → α} : x = insertAt p a y ↔ x p = a ∧ x ∘ p.succAbove = y :=
  ⟨by rintro rfl; exact ⟨insertAt_apply_same p a y, funext (insertAt_apply_succAbove p a y)⟩,
   fun ⟨hp, hc⟩ ↦ funext fun i ↦ if hi : i = p then by subst hi; simp [hp] else
     let ⟨t, ht⟩ := Fin.exists_succAbove_eq hi
     by simpa [← ht, insertAt_apply_succAbove] using congrFun hc t⟩

private lemma insertAt_right_injective {m : ℕ} {α : Type*} (p : Fin (m + 1)) (a : α) :
    Function.Injective (insertAt p a : (Fin m → α) → Fin (m + 1) → α) := fun _ _ h ↦
  funext fun t ↦ by simpa [insertAt_apply_succAbove] using congrFun h (p.succAbove t)

/-- Number of indices in `Fin n` with value strictly less than `k ≤ n`. -/
theorem card_filter_lt {n k : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter fun p : Fin n ↦ p.1 < k).card = k := by
  trans (Finset.univ : Finset (Fin k)).card
  · exact (Finset.card_bij (fun (t : Fin k) _ ↦ (⟨t.1, by omega⟩ : Fin n))
      (fun t _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.isLt⟩)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun p hp ↦ ⟨⟨p.1, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)).symm
  · rw [Finset.card_univ, Fintype.card_fin]

private lemma filter_eq_lt_of_downward {N : ℕ} (P : Fin N → Prop) [DecidablePred P]
    (hd : ∀ i j : Fin N, i ≤ j → P j → P i) :
    Finset.univ.filter P =
      Finset.univ.filter fun i : Fin N ↦ i.1 < (Finset.univ.filter P).card := by
  let S := Finset.univ.filter P
  have hsub : S ⊆ Finset.univ.filter fun i : Fin N ↦ i.1 < S.card := fun q hq ↦ by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hle : (Finset.univ.filter fun i : Fin N ↦ i.1 < q.1 + 1) ⊆ S := fun i hi ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hd i q (Nat.lt_succ_iff.mp (Finset.mem_filter.mp hi).2) (Finset.mem_filter.mp hq).2⟩
    have hcard := Finset.card_le_card hle
    rw [card_filter_lt (by have := q.isLt; omega)] at hcard; exact hcard
  refine Finset.eq_of_subset_of_card_le hsub (le_of_eq ?_)
  rw [card_filter_lt (by simpa [Fintype.card_fin] using Finset.card_le_univ S)]

end Helpers

/-! ### Theorem `\label{thm: 112-122}`: admissible positions and base cases -/

section Theorem112_122

/-- Admissible insertion position `p : Fin (n + 1)` for a new largest element relative to `S`:
for `{pat111, pat121, pat122}`, prefix `< p` and suffix `≥ p` have disjoint values; otherwise,
no repeated entry occurs strictly before `p`. -/
def IsAdmissiblePos (S : Set (List ℕ)) {n : ℕ} (x : Fin n → Fin n)
    (p : Fin (n + 1)) : Prop :=
  (S = {pat111, pat121, pat122} → ∀ i j : Fin n, i.1 < p.1 → p.1 ≤ j.1 → x i ≠ x j) ∧
  (S ≠ {pat111, pat121, pat122} → ∀ i j : Fin n, i.1 < p.1 → j.1 < p.1 → x i = x j → i = j)

/-- Definitional expansion of `IsAdmissiblePos`. -/
theorem isAdmissiblePos_def (S : Set (List ℕ)) {n : ℕ} (x : Fin n → Fin n) (p : Fin (n + 1)) :
    IsAdmissiblePos S x p =
      ((S = {pat111, pat121, pat122} → ∀ i j : Fin n, i.1 < p.1 → p.1 ≤ j.1 → x i ≠ x j) ∧
       (S ≠ {pat111, pat121, pat122} →
          ∀ i j : Fin n, i.1 < p.1 → j.1 < p.1 → x i = x j → i = j)) := by rfl

/-- Number of admissible insertion positions `p : Fin (n + 1)` of `x` with respect to `S`. -/
noncomputable def admissiblePosCount (S : Set (List ℕ)) {n : ℕ} (x : Fin n → Fin n) : ℕ := by
  classical
  exact (Finset.univ.filter fun p : Fin (n + 1) ↦ IsAdmissiblePos S x p).card

/-- Definitional expansion of `admissiblePosCount`. -/
theorem admissiblePosCount_def (S : Set (List ℕ)) {n : ℕ} (x : Fin n → Fin n) :
    admissiblePosCount S x = by
      classical
      exact (Finset.univ.filter fun p : Fin (n + 1) ↦ IsAdmissiblePos S x p).card := by rfl

/-- Refined count $p_{n,k,\ell}$ of `S`-avoiding parking functions of length `n` with
`maxEntry x = k` and `admissiblePosCount S x = l`. -/
noncomputable def pAdm (S : Set (List ℕ)) (n k l : ℕ) : ℕ := by
  classical
  exact ((avoidingParkingFunctions n S).filter fun x ↦
    maxEntry x = k ∧ admissiblePosCount S x = l).card

/-- Definitional expansion of `pAdm`. -/
theorem pAdm_def (S : Set (List ℕ)) (n k l : ℕ) :
    pAdm S n k l = by
      classical
      exact ((avoidingParkingFunctions n S).filter fun x ↦
        maxEntry x = k ∧ admissiblePosCount S x = l).card := by rfl

/-- `admissiblePosCount S x` as a filtered cardinality for any `DecidablePred` instance. -/
theorem admissiblePosCount_eq_card (S : Set (List ℕ)) {n : ℕ} (x : Fin n → Fin n)
    [DecidablePred fun p : Fin (n + 1) ↦ IsAdmissiblePos S x p] :
    admissiblePosCount S x =
      (Finset.univ.filter fun p : Fin (n + 1) ↦ IsAdmissiblePos S x p).card := by
  classical
  rw [admissiblePosCount_def]; exact congrArg Finset.card (Finset.ext fun _ ↦ by simp)

/-- `pAdm S n k l` as a filtered cardinality for any `DecidablePred` instance. -/
theorem pAdm_eq_card (S : Set (List ℕ)) (n k l : ℕ)
    [DecidablePred fun x : Fin n → Fin n ↦ maxEntry x = k ∧ admissiblePosCount S x = l] :
    pAdm S n k l = ((avoidingParkingFunctions n S).filter fun x ↦
      maxEntry x = k ∧ admissiblePosCount S x = l).card := by
  classical
  rw [pAdm_def]; exact congrArg Finset.card (Finset.ext fun _ ↦ by simp)

/-- Pattern-triple mode for Section 5 admissible-position recurrences: adjacent double maximum
(`{111, 112, 212}`), endpoint/last-entry (`{111, 112, 122}`), or endpoint-disjoint
(`{111, 121, 122}`). -/
inductive AdmMode | adj | ends112 | ends121 deriving DecidableEq

/-- The three-pattern set associated with an `AdmMode`. -/
def admTriple : AdmMode → Set (List ℕ)
  | .adj => {pat111, pat112, pat212}
  | .ends112 => {pat111, pat112, pat122}
  | .ends121 => {pat111, pat121, pat122}

/-- Characterization of `admTriple .adj`. -/
@[simp] theorem admTriple_adj : admTriple .adj = {pat111, pat112, pat212} := by rfl

/-- Characterization of `admTriple .ends112`. -/
@[simp] theorem admTriple_ends112 : admTriple .ends112 = {pat111, pat112, pat122} := by rfl

/-- Characterization of `admTriple .ends121`. -/
@[simp] theorem admTriple_ends121 : admTriple .ends121 = {pat111, pat121, pat122} := by rfl

private lemma admTriple_ne_ends121 {mode : AdmMode} (hm : mode ≠ .ends121) :
    admTriple mode ≠ {pat111, pat121, pat122} := by
  intro h; have hmem : ([1, 1, 2] : List ℕ) ∈ admTriple mode := by
    cases mode <;> [exact Or.inr (Or.inl rfl); exact Or.inr (Or.inl rfl); exact absurd rfl hm]
  rw [h] at hmem; rcases hmem with h1 | h1 | h1 <;> cases h1

/-- Characterization of admissible insertion positions for `admTriple mode`. -/
theorem isAdmissiblePos_admTriple_iff (mode : AdmMode) {n : ℕ} (x : Fin n → Fin n)
    (p : Fin (n + 1)) :
    IsAdmissiblePos (admTriple mode) x p ↔
      match mode with
      | .ends121 => ∀ i j : Fin n, i.1 < p.1 → p.1 ≤ j.1 → x i ≠ x j
      | _ => ∀ i j : Fin n, i.1 < p.1 → j.1 < p.1 → x i = x j → i = j := by
  rw [isAdmissiblePos_def]
  cases mode
  · have hne := admTriple_ne_ends121 (mode := .adj) (by rintro ⟨⟩)
    exact ⟨fun h ↦ h.2 hne, fun h ↦ ⟨fun h' ↦ absurd h' hne, fun _ ↦ h⟩⟩
  · have hne := admTriple_ne_ends121 (mode := .ends112) (by rintro ⟨⟩)
    exact ⟨fun h ↦ h.2 hne, fun h ↦ ⟨fun h' ↦ absurd h' hne, fun _ ↦ h⟩⟩
  · exact ⟨fun h ↦ h.1 rfl, fun h ↦ ⟨fun _ ↦ h, fun h' ↦ absurd rfl h'⟩⟩

/-- Position `0` is always admissible for any pattern set `S`. -/
theorem isAdmissiblePos_zero (S : Set (List ℕ)) {n : ℕ} (x : Fin n → Fin n) :
    IsAdmissiblePos S x 0 :=
  isAdmissiblePos_def S x 0 ▸ ⟨fun _ _ _ hi ↦ by simp at hi, fun _ _ _ hi ↦ by simp at hi⟩

private lemma isAdmissiblePos_one_of_ne {S : Set (List ℕ)} (hS : S ≠ {pat111, pat121, pat122})
    {n : ℕ} (hn : 1 ≤ n) (x : Fin n → Fin n) : IsAdmissiblePos S x ⟨1, by omega⟩ :=
  isAdmissiblePos_def S x ⟨1, by omega⟩ ▸
    ⟨fun h ↦ absurd h hS, fun _ _ _ hi hj _ ↦ Fin.ext (by simp at hi hj; omega)⟩

private lemma isAdmissiblePos_last_of_eq {S : Set (List ℕ)} (hS : S = {pat111, pat121, pat122})
    {n : ℕ} (x : Fin n → Fin n) : IsAdmissiblePos S x (Fin.last n) :=
  isAdmissiblePos_def S x (Fin.last n) ▸
    ⟨fun _ _ j _ hj ↦ by have := j.isLt; simp at hj; omega, fun h ↦ absurd hS h⟩

/-- The unique length-`0` word has `admissiblePosCount S x = 1`. -/
theorem admissiblePosCount_zero (S : Set (List ℕ)) (x : Fin 0 → Fin 0) :
    admissiblePosCount S x = 1 := by
  classical
  rw [admissiblePosCount_eq_card]
  have hfilt : (Finset.univ.filter fun p : Fin 1 ↦ IsAdmissiblePos S x p) = {0} := by
    ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun _ ↦ Fin.eq_zero p, fun hp ↦ hp ▸ isAdmissiblePos_zero S x⟩
  rw [hfilt, Finset.card_singleton]

/-- Bounds `2 ≤ admissiblePosCount S x ≤ n + 1` for nonempty words (`1 ≤ n`). -/
theorem admissiblePosCount_bounds (S : Set (List ℕ)) {n : ℕ} (hn : 1 ≤ n) (x : Fin n → Fin n) :
    2 ≤ admissiblePosCount S x ∧ admissiblePosCount S x ≤ n + 1 := by
  classical
  rw [admissiblePosCount_eq_card]
  refine ⟨?_, by simpa [Fintype.card_fin] using Finset.card_le_univ (α := Fin (n + 1)) _⟩
  by_cases hS : S = {pat111, pat121, pat122}
  · simpa [Finset.card_pair (by simp [Fin.ext_iff]; omega : (0 : Fin (n + 1)) ≠ Fin.last n)]
      using Finset.card_le_card (s := {0, Fin.last n}) (Finset.insert_subset_iff.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, isAdmissiblePos_zero S x⟩,
          Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, isAdmissiblePos_last_of_eq hS x⟩)⟩)
  · simpa [Finset.card_pair (by simp [Fin.ext_iff] : (0 : Fin (n + 1)) ≠ ⟨1, by omega⟩)]
      using Finset.card_le_card (s := {0, (⟨1, by omega⟩ : Fin (n + 1))})
        (Finset.insert_subset_iff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          isAdmissiblePos_zero S x⟩, Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, isAdmissiblePos_one_of_ne hS hn x⟩)⟩)

/-- For `{111, 112, 212}` and `{111, 112, 122}`, `admissiblePosCount S x` equals the position
of the first repeated entry (or `n + 1` if all entries are distinct). -/
theorem admissiblePosCount_eq_min_firstRepeat {S : Set (List ℕ)}
    (hS : S = {pat111, pat112, pat212} ∨ S = {pat111, pat112, pat122})
    {n : ℕ} (x : Fin n → Fin n) :
    admissiblePosCount S x =
      if h : (Finset.univ.filter fun j : Fin n ↦ ∃ i < j, x i = x j).Nonempty then
        min (((Finset.univ.filter fun j : Fin n ↦ ∃ i < j, x i = x j).min' h).1 + 1) (n + 1)
      else n + 1 := by
  classical
  have hneS : S ≠ {pat111, pat121, pat122} := by
    rcases hS with rfl | rfl
    · exact admTriple_ne_ends121 (mode := .adj) (by rintro ⟨⟩)
    · exact admTriple_ne_ends121 (mode := .ends112) (by rintro ⟨⟩)
  rw [admissiblePosCount_eq_card]
  let R := Finset.univ.filter fun j : Fin n ↦ ∃ i < j, x i = x j
  have his : ∀ p : Fin (n + 1), IsAdmissiblePos S x p ↔
      ¬ ∃ i j : Fin n, i < j ∧ j.1 < p.1 ∧ x i = x j := fun p ↦ by
    rw [isAdmissiblePos_def]
    refine ⟨fun h ⟨i, j, hij, hjp, hxy⟩ ↦
        hij.ne (h.2 hneS i j (lt_trans (Fin.lt_def.mp hij) hjp) hjp hxy),
      fun h ↦ ⟨fun hs ↦ absurd hs hneS, fun _ i j hip hjp hxy ↦ ?_⟩⟩
    rcases lt_trichotomy i j with hij | rfl | hji
    exacts [False.elim (h ⟨i, j, hij, hjp, hxy⟩), rfl, False.elim (h ⟨j, i, hji, hip, hxy.symm⟩)]
  split_ifs with hR
  · let j₀ := R.min' hR
    have hj₀ : ∃ i < j₀, x i = x j₀ := (Finset.mem_filter.mp (Finset.min'_mem R hR)).2
    rw [min_eq_left (by omega), ← card_filter_lt (n := n + 1) (k := j₀.1 + 1) (by omega)]
    congr 1; ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, his]
    refine ⟨fun hp ↦ by_contra fun hgt ↦ ?_, fun hp ⟨i, j, hij, hjp, hxy⟩ ↦ ?_⟩
    · obtain ⟨i, hij, hxy⟩ := hj₀
      exact hp ⟨i, j₀, hij, not_le.mp (Nat.lt_succ_iff.not.mp hgt), hxy⟩
    · have hle := Fin.le_def.mp (Finset.min'_le R j (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, i, hij, hxy⟩))
      omega
  · have hall : (Finset.univ.filter fun p : Fin (n + 1) ↦ IsAdmissiblePos S x p) = Finset.univ :=
      Finset.filter_eq_self.mpr fun p _ ↦ (his p).mpr fun ⟨i, j, hij, _, hxy⟩ ↦
        hR ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, hij, hxy⟩⟩
    rw [hall, Finset.card_univ, Fintype.card_fin]

/-- Every pattern in one of the three admissible triples is nonempty. -/
theorem admTriple_ne_nil {S : Set (List ℕ)}
    (hS : S ∈ ({ {pat111, pat112, pat212}, {pat111, pat112, pat122},
      {pat111, pat121, pat122} } : Set (Set (List ℕ)))) : ∀ τ ∈ S, τ ≠ [] := by
  rintro τ hτ; rcases hS with rfl | rfl | rfl <;> rcases hτ with rfl | rfl | rfl <;> decide

/-- Value of `pAdm S 0 k l` for the three admissible pattern triples. -/
theorem pAdm_at_zero {S : Set (List ℕ)}
    (hS : S ∈ ({ {pat111, pat112, pat212}, {pat111, pat112, pat122},
      {pat111, pat121, pat122} } : Set (Set (List ℕ)))) (k l : ℕ) :
    pAdm S 0 k l = if k = 0 ∧ l = 1 then 1 else 0 := by
  classical
  rw [pAdm_eq_card]
  by_cases hkl : k = 0 ∧ l = 1
  · rcases hkl with ⟨rfl, rfl⟩
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨rfl, rfl⟩ h,
      (Finset.filter_eq_self.mpr fun x _ ↦ ⟨maxEntry_zero x, admissiblePosCount_zero S x⟩ :
        (avoidingParkingFunctions 0 S).filter
          (fun x ↦ maxEntry x = 0 ∧ admissiblePosCount S x = 1) = avoidingParkingFunctions 0 S),
      ← avoidingCount_def, avoidingCount_zero S (admTriple_ne_nil hS)]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkl, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    exact fun x _ ⟨hk, hl⟩ ↦ hkl ⟨hk ▸ maxEntry_zero x, hl ▸ admissiblePosCount_zero S x⟩

/-- `pAdm S n k l = 0` outside the box `1 ≤ k ≤ n` and `2 ≤ l ≤ n + 1` (for `1 ≤ n`). -/
theorem pAdm_eq_zero_of_outside (S : Set (List ℕ)) {n k l : ℕ} (hn : 1 ≤ n)
    (h : k < 1 ∨ n < k ∨ l < 2 ∨ n + 1 < l) : pAdm S n k l = 0 := by
  classical
  rw [pAdm_eq_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x _ ⟨hk, hl⟩
  have h1 := maxEntry_pos hn x; have h2 := maxEntry_le x
  have h3 := admissiblePosCount_bounds S hn x; omega

/-- Total count `avoidingCount n S` decomposed as the sum of `pAdm S n k l` over `k, l`. -/
theorem avoidingCount_eq_sum_pAdm (S : Set (List ℕ)) {n : ℕ} (hn : 1 ≤ n) :
    avoidingCount n S =
      ∑ k ∈ Finset.Icc 1 n, ∑ l ∈ Finset.Icc 2 (n + 1), pAdm S n k l := by
  classical
  rw [avoidingCount_def, Finset.card_eq_sum_card_fiberwise
    (t := (Finset.Icc 1 n) ×ˢ (Finset.Icc 2 (n + 1)))
    (f := fun x ↦ (maxEntry x, admissiblePosCount S x))
    fun x _ ↦ Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨maxEntry_pos hn x,
      maxEntry_le x⟩, Finset.mem_Icc.mpr (admissiblePosCount_bounds S hn x)⟩), Finset.sum_product]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by
    rw [pAdm_eq_card]; congr 1

/-- Base case `pAdm S 1 1 2 = 1` for the three admissible pattern triples. -/
theorem pAdm_one_one_two {S : Set (List ℕ)}
    (hS : S ∈ ({ {pat111, pat112, pat212}, {pat111, pat112, pat122},
      {pat111, pat121, pat122} } : Set (Set (List ℕ)))) :
    pAdm S 1 1 2 = 1 := by
  classical
  have hfilt : (avoidingParkingFunctions 1 S).filter
      (fun x ↦ maxEntry x = 1 ∧ admissiblePosCount S x = 2) = {![0]} := by
    ext x; simp only [Finset.mem_filter, mem_avoidingParkingFunctions, Finset.mem_singleton]
    refine ⟨fun _ ↦ funext fun i ↦ by fin_cases i; exact Fin.eq_zero _, fun h ↦ h ▸ ⟨⟨
      isParkingFunction_iff.mpr fun j ↦ by fin_cases j; decide, fun τ hτ ↦
        avoidsList_of_lt_length _ τ (by
          rcases hS with rfl | rfl | rfl <;> rcases hτ with rfl | rfl | rfl <;> simp)⟩,
      (maxEntry_eq_iff (by omega) _ 1).mpr ⟨⟨0, rfl⟩, fun i ↦ by fin_cases i; simp⟩,
      by have hb := admissiblePosCount_bounds S le_rfl (![0] : Fin 1 → Fin 1); omega⟩⟩
  rw [pAdm_eq_card, hfilt, Finset.card_singleton]

private lemma admissiblePosCount_zero_pair (S : Set (List ℕ)) :
    admissiblePosCount S (![0, 0] : Fin 2 → Fin 2) = 2 := by
  classical
  rw [admissiblePosCount_eq_card]
  by_cases hS121 : S = {pat111, pat121, pat122}
  · rw [(by ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, isAdmissiblePos_def]; fin_cases p <;> simp [hS121] :
      (Finset.univ.filter fun p : Fin 3 ↦ IsAdmissiblePos S (![0, 0] : Fin 2 → Fin 2) p) =
        {0, 2})]; decide
  · rw [(by ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, isAdmissiblePos_def]; fin_cases p <;> simp [hS121] :
      (Finset.univ.filter fun p : Fin 3 ↦ IsAdmissiblePos S (![0, 0] : Fin 2 → Fin 2) p) =
        {0, 1})]; decide

/-- Base case `pAdm S 2 1 2 = 1` for the three admissible pattern triples. -/
theorem pAdm_two_one_two {S : Set (List ℕ)}
    (hS : S ∈ ({ {pat111, pat112, pat212}, {pat111, pat112, pat122},
      {pat111, pat121, pat122} } : Set (Set (List ℕ)))) :
    pAdm S 2 1 2 = 1 := by
  classical
  have hfilt : (avoidingParkingFunctions 2 S).filter
      (fun x ↦ maxEntry x = 1 ∧ admissiblePosCount S x = 2) = {![0, 0]} := by
    ext x; simp only [Finset.mem_filter, mem_avoidingParkingFunctions, Finset.mem_singleton]
    refine ⟨fun ⟨_, hmax, _⟩ ↦ funext fun i ↦ ?_, fun h ↦ h ▸ ⟨⟨
      isParkingFunction_iff.mpr fun j ↦ by fin_cases j <;> decide, fun τ hτ ↦
        avoidsList_of_lt_length _ τ (by
          rcases hS with rfl | rfl | rfl <;> rcases hτ with rfl | rfl | rfl <;> simp)⟩,
      (maxEntry_eq_iff (by omega) _ 1).mpr ⟨⟨0, rfl⟩, fun i ↦ by fin_cases i <;> simp⟩,
      admissiblePosCount_zero_pair S⟩⟩
    have hm := ((maxEntry_eq_iff (by omega) x 1).mp hmax).2
    have h0 := hm 0; have h1 := hm 1; fin_cases i <;> exact Fin.ext (by dsimp; omega)
  rw [pAdm_eq_card, hfilt, Finset.card_singleton]

/-- Vanishing of `pAdm S n 1 l` outside `(n, l) = (1, 2)` and `(n, l) = (2, 2)`. -/
theorem pAdm_one_eq_zero {S : Set (List ℕ)}
    (hS : S ∈ ({ {pat111, pat112, pat212}, {pat111, pat112, pat122},
      {pat111, pat121, pat122} } : Set (Set (List ℕ))))
    {n l : ℕ} (hn : 1 ≤ n) (hne : ¬ (n = 1 ∧ l = 2 ∨ n = 2 ∧ l = 2)) :
    pAdm S n 1 l = 0 := by
  classical
  rw [pAdm_eq_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x hx ⟨hmax, hl⟩; rw [mem_avoidingParkingFunctions] at hx
  have hm := ((maxEntry_eq_iff hn x 1).mp hmax).2
  have hle2 := card_val_eq_le_two x
    (hx.2 pat111 (by rcases hS with rfl | rfl | rfl <;> exact Or.inl rfl)) 0
  rw [(Finset.filter_eq_self.mpr fun i _ ↦ by have := hm i; omega :
    (Finset.univ.filter fun i : Fin n ↦ (x i : ℕ) = 0) = Finset.univ),
    Finset.card_univ, Fintype.card_fin] at hle2
  rcases (by omega : n = 1 ∨ n = 2) with rfl | rfl
  · have hb := admissiblePosCount_bounds S hn x; exact hne (Or.inl ⟨rfl, by omega⟩)
  · have hx00 : x = ![0, 0] := funext fun i ↦ by
      have h0 := hm 0; have h1 := hm 1; fin_cases i <;> exact Fin.ext (by dsimp; omega)
    rw [hx00, admissiblePosCount_zero_pair] at hl; exact hne (Or.inr ⟨rfl, hl.symm⟩)

/-! #### Pattern characterizations and single-entry insertion -/

private lemma forall_admTriple_iff (mode : AdmMode) {P : List ℕ → Prop} :
    (∀ τ ∈ admTriple mode, P τ) ↔
      match mode with
      | .adj => P pat111 ∧ P pat112 ∧ P pat212
      | .ends112 => P pat111 ∧ P pat112 ∧ P pat122
      | .ends121 => P pat111 ∧ P pat121 ∧ P pat122 := by
  cases mode <;> simp only [admTriple, Set.mem_insert_iff, Set.mem_singleton_iff,
    forall_eq_or_imp, forall_eq]

/-- `(p.succAbove t).1 < p.1` holds iff `t.1 < p.1`. -/
theorem succAbove_val_lt_iff {m : ℕ} (p : Fin (m + 1)) (t : Fin m) :
    (p.succAbove t).1 < p.1 ↔ t.1 < p.1 := by
  by_cases h : t.1 < p.1
  · rw [Fin.succAbove_of_castSucc_lt p t (Fin.lt_def.mpr h)]; simp
  · rw [Fin.succAbove_of_le_castSucc p t (Fin.le_def.mpr (not_lt.mp h))]; simp; omega

private lemma succAbove_val_lt_succ_iff {m : ℕ} (p : Fin (m + 1)) (t : Fin m) :
    (p.succAbove t).1 < p.succ.1 ↔ t.1 < p.1 := by
  by_cases h : t.1 < p.1
  · rw [Fin.succAbove_of_castSucc_lt p t (Fin.lt_def.mpr h)]; simp; omega
  · rw [Fin.succAbove_of_le_castSucc p t (Fin.le_def.mpr (not_lt.mp h))]; simp

private lemma succAbove_val_lt_succAbove_iff {m : ℕ} (p r : Fin (m + 1)) (t : Fin m) :
    (p.succAbove t).1 < (p.succ.succAbove r).1 ↔ t.1 < r.1 := by
  by_cases hr : r.1 ≤ p.1 <;> by_cases ht : t.1 < p.1
  · rw [Fin.succAbove_of_castSucc_lt p.succ r (Fin.lt_def.mpr (by simp; omega)),
      Fin.succAbove_of_castSucc_lt p t (Fin.lt_def.mpr ht)]; simp
  · rw [Fin.succAbove_of_castSucc_lt p.succ r (Fin.lt_def.mpr (by simp; omega)),
      Fin.succAbove_of_le_castSucc p t (Fin.le_def.mpr (not_lt.mp ht))]; simp; omega
  · rw [Fin.succAbove_of_le_castSucc p.succ r (Fin.le_def.mpr (by simp; omega)),
      Fin.succAbove_of_castSucc_lt p t (Fin.lt_def.mpr ht)]; simp; omega
  · rw [Fin.succAbove_of_le_castSucc p.succ r (Fin.le_def.mpr (by simp; omega)),
      Fin.succAbove_of_le_castSucc p t (Fin.le_def.mpr (not_lt.mp ht))]; simp

/-- Inserting an upper-bound entry `a` into a parking function `y` preserves
`IsParkingFunction`. -/
theorem isPF_insertAt_le {m : ℕ} (p a : Fin (m + 1)) {y : Fin m → Fin m}
    (hy : IsParkingFunction y) (hle : ∀ t, Fin.castSucc (y t) ≤ a) :
    IsParkingFunction (insertAt p a (Fin.castSucc ∘ y)) := by
  rw [isParkingFunction_iff]; intro j; rw [card_filter_insertAt p a _ (· ≤ j)]
  by_cases hja : a ≤ j
  · have hall : (Finset.univ.filter fun t : Fin m ↦ (Fin.castSucc ∘ y) t ≤ j) = Finset.univ :=
      Finset.filter_eq_self.mpr fun t _ ↦ le_trans (hle t) hja
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hja h, hall, Finset.card_univ, Fintype.card_fin]
    have := j.isLt; omega
  · have hjm : j.1 < m := lt_of_lt_of_le (not_le.mp hja) (Nat.le_of_lt_succ a.isLt)
    have hsub : (Finset.univ.filter fun t : Fin m ↦ (Fin.castSucc ∘ y) t ≤ j) =
        Finset.univ.filter fun t : Fin m ↦ y t ≤ ⟨j.1, hjm⟩ := by ext t; simp [Fin.le_def]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hja, hsub]
    have hy' := isParkingFunction_iff.mp hy ⟨j.1, hjm⟩; dsimp at hy'; omega

/-- Removing a maximum entry `a = x p` from a parking function `x` yields a parking function. -/
theorem isPF_of_insertAt {m : ℕ} (p a : Fin (m + 1)) {x : Fin (m + 1) → Fin (m + 1)}
    (hx : IsParkingFunction x) (hxp : x p = a) (hle : ∀ t : Fin m, x (p.succAbove t) ≤ a)
    (hlt : ∀ t : Fin m, (x (p.succAbove t)).1 < m) :
    IsParkingFunction fun t : Fin m ↦ (⟨(x (p.succAbove t)).1, hlt t⟩ : Fin m) := by
  rw [isParkingFunction_iff]; intro j
  by_cases hja : a.1 ≤ j.1
  · have hall : (Finset.univ.filter fun t : Fin m ↦
        (⟨(x (p.succAbove t)).1, hlt t⟩ : Fin m) ≤ j) = Finset.univ :=
      Finset.filter_eq_self.mpr fun t _ ↦
        Fin.le_def.mpr (by dsimp; exact le_trans (Fin.le_def.mp (hle t)) hja)
    rw [hall, Finset.card_univ, Fintype.card_fin]; have := j.isLt; omega
  · have hltj : j.1 < a.1 := not_le.mp hja
    let y : Fin m → Fin m := fun t ↦ ⟨(x (p.succAbove t)).1, hlt t⟩
    have hxeq : x = insertAt p a (Fin.castSucc ∘ y) :=
      eq_insertAt_iff.mpr ⟨hxp, (funext fun t ↦ Fin.ext rfl).symm⟩
    have hcard := card_filter_insertAt p a (Fin.castSucc ∘ y) (· ≤ j.castSucc)
    rw [← hxeq] at hcard
    have hif : (if a ≤ j.castSucc then 1 else 0) = 0 :=
      ite_eq_right_iff.mpr fun h ↦ absurd (Fin.le_def.mp h) (by simpa using not_le.mpr hltj)
    have hsub : (Finset.univ.filter fun t : Fin m ↦ (Fin.castSucc ∘ y) t ≤ j.castSucc) =
        Finset.univ.filter fun t : Fin m ↦ y t ≤ j := by
      ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def,
        Function.comp_apply, Fin.val_castSucc]
    have hx' := isParkingFunction_iff.mp hx j.castSucc
    rw [hif, zero_add, hsub] at hcard
    change j.1 + 1 ≤ (Finset.univ.filter fun t : Fin m ↦ y t ≤ j).card
    dsimp only [Fin.val_castSucc] at hx'; omega

private lemma insertAt_ne_of_eq {m : ℕ} {α : Type*} [Preorder α] {p i j : Fin (m + 1)} {a : α}
    {y : Fin m → α} (hlt : ∀ t, y t < a) (hne : i ≠ j)
    (heq : insertAt p a y i = insertAt p a y j) : i ≠ p := by
  rintro rfl; obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq hne.symm
  simp only [insertAt_apply_same, insertAt_apply_succAbove] at heq
  exact (ne_of_lt (hlt t)) heq.symm

/-- Pattern avoidance equivalence for inserting one or two maximal entries `a` at positions `P`
into a word `y` via order-preserving embedding `pos`. -/
theorem avoids_admTriple_of_ins (mode : AdmMode) {m n : ℕ}
    (pos : Fin m → Fin n) (hpos : StrictMono pos) (P : Finset (Fin n)) (p₂ : Fin n)
    (x : Fin n → Fin n) (y : Fin m → Fin m) (castY : Fin m → Fin n) (a : Fin n)
    (hP_card : P.card ≤ 2) (hP_mem : ∀ i, i ∈ P ↔ ∀ t, i ≠ pos t)
    (hx_a : ∀ i ∈ P, x i = a) (hx_y : ∀ t, x (pos t) = castY t)
    (hc_lt : ∀ t₁ t₂, castY t₁ < castY t₂ ↔ y t₁ < y t₂)
    (hc_eq : ∀ t₁ t₂, castY t₁ = castY t₂ ↔ y t₁ = y t₂)
    (hlt_a : ∀ t, castY t < a) (q : Fin (m + 1)) (hp₂ : p₂ ∈ P) (hP_le : ∀ i ∈ P, i ≤ p₂)
    (hpos_lt : ∀ t, (pos t).1 < p₂.1 ↔ t.1 < q.1)
    (hadj : mode = .adj → ∀ i j k, i < j → j < k → i ∈ P → k ∈ P → False)
    (hends : mode ≠ .adj → ∀ i j k, i < j → j < k → j ∈ P → k ∈ P → False)
    (h121 : mode = .ends121 →
      (∀ i j k, i < j → j < k → i ∈ P → k ∈ P → j ∉ P) ∧ (∀ i j, i < j → j ∈ P → j = p₂)) :
    (∀ τ ∈ admTriple mode, AvoidsList x τ) ↔
      (∀ τ ∈ admTriple mode, AvoidsList y τ) ∧ IsAdmissiblePos (admTriple mode) y q := by
  have pos_of : ∀ {i}, i ∉ P → ∃ t, i = pos t := fun {i} hi ↦ by
    by_contra hno; push Not at hno; exact hi ((hP_mem i).mpr hno)
  have hsub : ∀ {τ : List ℕ}, AvoidsList x τ → AvoidsList y τ := fun {τ} h ↦
    (avoidsList_congr_of_isOrderIsomorphic hc_lt τ).mp
      (funext hx_y ▸ avoidsList_comp_strictMono hpos h)
  have hle : ∀ i, x i ≤ a := fun i ↦ if hi : i ∈ P then (hx_a i hi).le else
    let ⟨t, ht⟩ := pos_of hi; ht ▸ hx_y t ▸ (hlt_a t).le
  have eq_cases : ∀ {i j}, i < j → x i = x j → (i ∈ P ∧ j ∈ P) ∨
      ∃ t₁ t₂ : Fin m, t₁ < t₂ ∧ i = pos t₁ ∧ j = pos t₂ ∧ y t₁ = y t₂ := by
    intro i j hij heq
    by_cases hi : i ∈ P <;> by_cases hj : j ∈ P
    · exact Or.inl ⟨hi, hj⟩
    · obtain ⟨t, rfl⟩ := pos_of hj; rw [hx_a i hi, hx_y t] at heq
      exact absurd heq.symm (hlt_a t).ne
    · obtain ⟨t₁, rfl⟩ := pos_of hi; rw [hx_y t₁, hx_a j hj] at heq
      exact absurd heq (hlt_a t₁).ne
    · obtain ⟨t₁, rfl⟩ := pos_of hi; obtain ⟨t₂, rfl⟩ := pos_of hj
      rw [hx_y t₁, hx_y t₂, hc_eq] at heq
      exact Or.inr ⟨t₁, t₂, hpos.lt_iff_lt.mp hij, rfl, rfl, heq⟩
  have not_mem3 : ∀ {i j k}, i < j → j < k → i ∈ P → j ∈ P → k ∉ P :=
    fun {i j k} hij hjk hi hj hk ↦ by
      have hcard : (insert i (insert j ({k} : Finset (Fin n)))).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hij.ne, (lt_trans hij hjk).ne]),
          Finset.card_insert_of_notMem (by simp [hjk.ne]), Finset.card_singleton]
      have := Finset.card_le_card (Finset.insert_subset_iff.mpr
        ⟨hi, Finset.insert_subset_iff.mpr ⟨hj, Finset.singleton_subset_iff.mpr hk⟩⟩); omega
  have hav111 : AvoidsList y pat111 → AvoidsList x pat111 := by
    rw [avoids_pat111_triple_iff, avoids_pat111_triple_iff]; intro hy1 i j k hij hjk ⟨h1, h2⟩
    rcases eq_cases hij h1 with ⟨hi, hj⟩ | ⟨t₁, t₂, h12, rfl, rfl, e12⟩
    · by_cases hk : k ∈ P
      · exact not_mem3 hij hjk hi hj hk
      · obtain ⟨t, rfl⟩ := pos_of hk; rw [hx_a j hj, hx_y t] at h2; exact (hlt_a t).ne h2.symm
    · rcases eq_cases hjk h2 with ⟨hj, _⟩ | ⟨t₂', t₃, h23, hjt, rfl, e23⟩
      · exact (hP_mem _).mp hj t₂ rfl
      · exact hy1 t₁ t₂ t₃ h12 (hpos.lt_iff_lt.mp hjk) ⟨e12, hpos.injective hjt ▸ e23⟩
  have hav112 : AvoidsList y pat112 → (∀ t₁ t₂ : Fin m, t₁.1 < q.1 → t₂.1 < q.1 →
      y t₁ = y t₂ → t₁ = t₂) → AvoidsList x pat112 := by
    rw [avoids_pat112_iff, avoids_pat112_iff]; intro hy1 hadm i j k hij hjk heq
    rcases eq_cases hij heq with ⟨hi, hj⟩ | ⟨t₁, t₂, h12, rfl, rfl, e12⟩
    · obtain ⟨t₃, rfl⟩ := pos_of (not_mem3 hij hjk hi hj)
      rw [hx_a i hi, hx_y t₃]; exact (hlt_a t₃).le
    · by_cases hk : k ∈ P
      · have ht2 := (hpos_lt t₂).mp (lt_of_lt_of_le (Fin.lt_def.mp hjk) (hP_le k hk))
        exact absurd (hadm t₁ t₂ (lt_trans h12 ht2) ht2 e12) h12.ne
      · obtain ⟨t₃, rfl⟩ := pos_of hk; rw [hx_y t₁, hx_y t₃]; exact not_lt.mp fun h ↦
          not_le_of_gt ((hc_lt t₁ t₃).mp h) (hy1 t₁ t₂ t₃ h12 (hpos.lt_iff_lt.mp hjk) e12)
  have hav212 : mode = .adj → AvoidsList y pat212 → AvoidsList x pat212 := by
    intro hm; rw [avoids_pat212_iff, avoids_pat212_iff]; intro hy1 i j k hij hjk heq
    rcases eq_cases (lt_trans hij hjk) heq with ⟨hi, hk⟩ | ⟨t₁, t₃, _, rfl, rfl, e13⟩
    · exact False.elim (hadj hm i j k hij hjk hi hk)
    · by_cases hj : j ∈ P
      · rw [hx_a j hj]; exact hle _
      · obtain ⟨t₂, rfl⟩ := pos_of hj; rw [hx_y t₁, hx_y t₂]; exact not_lt.mp fun h ↦
          not_le_of_gt ((hc_lt t₂ t₁).mp h) (hy1 t₁ t₂ t₃ (hpos.lt_iff_lt.mp hij)
            (hpos.lt_iff_lt.mp hjk) e13)
  have hav122 : mode ≠ .adj → AvoidsList y pat122 → AvoidsList x pat122 := by
    intro hm; rw [avoids_pat122_iff, avoids_pat122_iff]; intro hy1 i j k hij hjk heq
    rcases eq_cases hjk heq with ⟨hj, hk⟩ | ⟨t₂, t₃, h23, rfl, rfl, e23⟩
    · exact False.elim (hends hm i j k hij hjk hj hk)
    · by_cases hi : i ∈ P
      · rw [hx_a i hi]; exact hle _
      · obtain ⟨t₁, rfl⟩ := pos_of hi; rw [hx_y t₂, hx_y t₁]; exact not_lt.mp fun h ↦
          not_le_of_gt ((hc_lt t₁ t₂).mp h) (hy1 t₁ t₂ t₃ (hpos.lt_iff_lt.mp hij) h23 e23)
  have hav121 : mode = .ends121 → AvoidsList y pat121 → (∀ t₁ t₂ : Fin m, t₁.1 < q.1 →
      q.1 ≤ t₂.1 → y t₁ ≠ y t₂) → AvoidsList x pat121 := by
    intro hm; rw [avoids_pat121_iff, avoids_pat121_iff]; intro hy1 hadm i j k hij hjk heq
    rcases eq_cases (lt_trans hij hjk) heq with ⟨hi, hk⟩ | ⟨t₁, t₃, _, rfl, rfl, e13⟩
    · obtain ⟨t₂, rfl⟩ := pos_of ((h121 hm).1 i j k hij hjk hi hk)
      rw [hx_a i hi, hx_y t₂]; exact (hlt_a t₂).le
    · by_cases hj : j ∈ P
      · obtain rfl := (h121 hm).2 (pos t₁) j hij hj
        exact absurd e13 (hadm t₁ t₃ ((hpos_lt t₁).mp (Fin.lt_def.mp hij))
          (not_lt.mp fun h ↦ not_lt_of_gt hjk (Fin.lt_def.mpr ((hpos_lt t₃).mpr h))))
      · obtain ⟨t₂, rfl⟩ := pos_of hj; rw [hx_y t₂, hx_y t₁]; exact not_lt.mp fun h ↦
          not_le_of_gt ((hc_lt t₁ t₂).mp h) (hy1 t₁ t₂ t₃ (hpos.lt_iff_lt.mp hij)
            (hpos.lt_iff_lt.mp hjk) e13)
  have hadm112 : AvoidsList x pat112 →
      ∀ t₁ t₂ : Fin m, t₁.1 < q.1 → t₂.1 < q.1 → y t₁ = y t₂ → t₁ = t₂ := by
    intro h2 t₁ t₂ ht1 ht2 heq; by_contra hne
    wlog hlt : t₁ < t₂ generalizing t₁ t₂
    · exact this t₂ t₁ ht2 ht1 heq.symm (Ne.symm hne)
        (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
    have hle' := (avoids_pat112_iff x).mp h2 (pos t₁) (pos t₂) p₂ (hpos hlt)
      (Fin.lt_def.mpr ((hpos_lt t₂).mpr ht2)) (by rw [hx_y, hx_y, hc_eq]; exact heq)
    rw [hx_a p₂ hp₂, hx_y t₁] at hle'; exact not_le_of_gt (hlt_a t₁) hle'
  rw [forall_admTriple_iff, forall_admTriple_iff, isAdmissiblePos_admTriple_iff]
  cases mode with
  | adj => exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨hsub h1, hsub h2, hsub h3⟩, hadm112 h2⟩,
      fun ⟨⟨h1, h2, h3⟩, hadm⟩ ↦ ⟨hav111 h1, hav112 h2 hadm, hav212 rfl h3⟩⟩
  | ends112 => exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨hsub h1, hsub h2, hsub h3⟩, hadm112 h2⟩,
      fun ⟨⟨h1, h2, h3⟩, hadm⟩ ↦ ⟨hav111 h1, hav112 h2 hadm, hav122 (by rintro ⟨⟩) h3⟩⟩
  | ends121 =>
    refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨hsub h1, hsub h2, hsub h3⟩, fun t₁ t₂ ht1 ht2 heq ↦ ?_⟩,
      fun ⟨⟨h1, h2, h3⟩, hadm⟩ ↦ ⟨hav111 h1, hav121 rfl h2 hadm, hav122 (by rintro ⟨⟩) h3⟩⟩
    have hgt : p₂ < pos t₂ := lt_of_le_of_ne (not_lt.mp fun h ↦
      not_le_of_gt ((hpos_lt t₂).mp (Fin.lt_def.mp h)) ht2) ((hP_mem p₂).mp hp₂ t₂)
    have hle' := (avoids_pat121_iff x).mp h2 (pos t₁) p₂ (pos t₂)
      (Fin.lt_def.mpr ((hpos_lt t₁).mpr ht1)) hgt (by rw [hx_y, hx_y, hc_eq]; exact heq)
    rw [hx_a p₂ hp₂, hx_y t₁] at hle'; exact not_le_of_gt (hlt_a t₁) hle'

private lemma avoids_admTriple_insertAt (mode : AdmMode) {m : ℕ} (p a : Fin (m + 1))
    (y : Fin m → Fin m) (hy : ∀ t, Fin.castSucc (y t) < a) :
    (∀ τ ∈ admTriple mode, AvoidsList (insertAt p a (Fin.castSucc ∘ y)) τ) ↔
      (∀ τ ∈ admTriple mode, AvoidsList y τ) ∧ IsAdmissiblePos (admTriple mode) y p :=
  avoids_admTriple_of_ins mode p.succAbove (Fin.strictMono_succAbove p) {p} p
    (insertAt p a (Fin.castSucc ∘ y)) y (Fin.castSucc ∘ y) a (by simp)
    (fun i ↦ by simp only [Finset.mem_singleton]; exact ⟨fun h t ht ↦ Fin.succAbove_ne p t
      (h ▸ ht.symm), fun h ↦ by_contra fun hne ↦ let ⟨t, ht⟩ := Fin.exists_succAbove_eq hne
        h t ht.symm⟩)
    (fun i hi ↦ by rw [Finset.mem_singleton.mp hi, insertAt_apply_same])
    (fun t ↦ insertAt_apply_succAbove p a _ t) (fun _ _ ↦ Fin.castSucc_lt_castSucc_iff)
    (fun _ _ ↦ Fin.castSucc_inj) hy p (Finset.mem_singleton_self p)
    (fun _ h ↦ (Finset.mem_singleton.mp h).le) (succAbove_val_lt_iff p)
    (fun _ _ _ _ hij hjk hi hk ↦ (lt_trans hij hjk).ne
      ((Finset.mem_singleton.mp hi).trans (Finset.mem_singleton.mp hk).symm))
    (fun _ _ _ _ _ hjk hj hk ↦ hjk.ne
      ((Finset.mem_singleton.mp hj).trans (Finset.mem_singleton.mp hk).symm))
    (fun _ ↦ ⟨fun _ _ _ hij hjk hi hk ↦ absurd ((Finset.mem_singleton.mp hi).trans
        (Finset.mem_singleton.mp hk).symm) (lt_trans hij hjk).ne,
      fun _ _ _ hj ↦ Finset.mem_singleton.mp hj⟩)

/-- Characterization of admissible insertion positions when `mode ≠ .ends121`. -/
theorem isAdmissiblePos_admTriple_ne_iff {mode : AdmMode} (hm : mode ≠ .ends121)
    {n : ℕ} (x : Fin n → Fin n) (p : Fin (n + 1)) :
    IsAdmissiblePos (admTriple mode) x p ↔
      ∀ i j : Fin n, i.1 < p.1 → j.1 < p.1 → x i = x j → i = j := by
  rw [isAdmissiblePos_admTriple_iff]
  cases mode <;> [exact Iff.rfl; exact Iff.rfl; exact absurd rfl hm]

/-- When `mode ≠ .ends121`, admissible positions are an initial segment `{q | q.1 < count}`. -/
theorem isAdmissiblePos_lt_count_iff (mode : AdmMode) (hm : mode ≠ .ends121)
    {m : ℕ} (y : Fin m → Fin m) (q : Fin (m + 1)) :
    IsAdmissiblePos (admTriple mode) y q ↔ q.1 < admissiblePosCount (admTriple mode) y := by
  classical
  have hdown : ∀ i j : Fin (m + 1), i ≤ j → IsAdmissiblePos (admTriple mode) y j →
      IsAdmissiblePos (admTriple mode) y i := fun i j hij hj ↦ by
    rw [isAdmissiblePos_admTriple_ne_iff hm] at hj ⊢
    exact fun a b ha hb ↦ hj a b (lt_of_lt_of_le ha hij) (lt_of_lt_of_le hb hij)
  rw [admissiblePosCount_eq_card]
  have heq := filter_eq_lt_of_downward
    (fun r : Fin (m + 1) ↦ IsAdmissiblePos (admTriple mode) y r) hdown
  simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using Finset.ext_iff.mp heq q

private lemma isAdmissiblePos_insertAt_iff_of_lt (mode : AdmMode) {m : ℕ} (p a : Fin (m + 1))
    (y : Fin m → Fin m) (hy : ∀ t, Fin.castSucc (y t) < a) (q : Fin (m + 2)) (b : Fin (m + 1))
    (hqb : ∀ t : Fin m, (p.succAbove t).1 < q.1 ↔ t.1 < b.1) :
    IsAdmissiblePos (admTriple mode) (insertAt p a (Fin.castSucc ∘ y)) q ↔
      IsAdmissiblePos (admTriple mode) y b := by
  rw [isAdmissiblePos_admTriple_iff, isAdmissiblePos_admTriple_iff]
  cases mode with
  | ends121 =>
    refine ⟨fun h t₁ t₂ ht1 ht2 heq ↦ h (p.succAbove t₁) (p.succAbove t₂) ((hqb t₁).mpr ht1)
      (not_lt.mp fun h' ↦ not_le_of_gt ((hqb t₂).mp h') ht2) (by simp [heq]),
      fun h i j hi hj heq ↦ ?_⟩
    have hne : i ≠ j := (Fin.lt_def.mpr (lt_of_lt_of_le hi hj)).ne
    obtain ⟨t₁, rfl⟩ := Fin.exists_succAbove_eq (insertAt_ne_of_eq hy hne heq)
    obtain ⟨t₂, rfl⟩ := Fin.exists_succAbove_eq (insertAt_ne_of_eq hy hne.symm heq.symm)
    simp only [insertAt_apply_succAbove, Function.comp_apply, Fin.castSucc_inj] at heq
    exact h t₁ t₂ ((hqb t₁).mp hi) (not_lt.mp fun h' ↦ not_le_of_gt ((hqb t₂).mpr h') hj) heq
  | _ =>
    refine ⟨fun h t₁ t₂ ht1 ht2 heq ↦ Fin.succAbove_right_injective (h (p.succAbove t₁)
      (p.succAbove t₂) ((hqb t₁).mpr ht1) ((hqb t₂).mpr ht2) (by simp [heq])),
      fun h i j hi hj heq ↦ by_contra fun hne ↦ ?_⟩
    obtain ⟨t₁, rfl⟩ := Fin.exists_succAbove_eq (insertAt_ne_of_eq hy hne heq)
    obtain ⟨t₂, rfl⟩ := Fin.exists_succAbove_eq (insertAt_ne_of_eq hy (Ne.symm hne) heq.symm)
    simp only [insertAt_apply_succAbove, Function.comp_apply, Fin.castSucc_inj] at heq
    exact hne (congrArg p.succAbove (h t₁ t₂ ((hqb t₁).mp hi) ((hqb t₂).mp hj) heq))

private lemma admissiblePosCount_insertAt (mode : AdmMode) {m : ℕ} (p a : Fin (m + 1))
    (y : Fin m → Fin m) (hy : ∀ t, Fin.castSucc (y t) < a)
    (hadm : IsAdmissiblePos (admTriple mode) y p) :
    admissiblePosCount (admTriple mode) (insertAt p a (Fin.castSucc ∘ y)) =
      admissiblePosCount (admTriple mode) y + 1 := by
  classical
  let x := insertAt p a (Fin.castSucc ∘ y)
  rw [admissiblePosCount_eq_card, admissiblePosCount_eq_card]
  let AdmY := Finset.univ.filter fun r : Fin (m + 1) ↦ IsAdmissiblePos (admTriple mode) y r
  let AdmX := Finset.univ.filter fun q : Fin (m + 2) ↦ IsAdmissiblePos (admTriple mode) x q
  have hpsucc : p.succ ∈ AdmX := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    (isAdmissiblePos_insertAt_iff_of_lt mode p a y hy p.succ p
      (succAbove_val_lt_succ_iff p)).mpr hadm⟩
  have hiff : ∀ r : Fin (m + 1), p.succ.succAbove r ∈ AdmX ↔ r ∈ AdmY := fun r ↦ by
    simpa [AdmX, AdmY] using isAdmissiblePos_insertAt_iff_of_lt mode p a y hy
      (p.succ.succAbove r) r (succAbove_val_lt_succAbove_iff p r)
  have hset : AdmX = insert p.succ (AdmY.image p.succ.succAbove) := by
    ext q; simp only [Finset.mem_insert, Finset.mem_image]
    by_cases hqp : q = p.succ
    · subst hqp; simp [hpsucc]
    · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hqp
      simp only [eq_false (Fin.succAbove_ne p.succ r), false_or]
      exact ⟨fun hq ↦ ⟨r, (hiff r).mp hq, rfl⟩,
        fun ⟨r', hr', heq⟩ ↦ Fin.succAbove_right_injective heq ▸ (hiff r').mpr hr'⟩
  change AdmX.card = AdmY.card + 1
  rw [hset, Finset.card_insert_of_notMem (fun hm ↦ by
      rcases Finset.mem_image.mp hm with ⟨r, _, h⟩; exact Fin.succAbove_ne p.succ r h),
    Finset.card_image_of_injective _ Fin.succAbove_right_injective]

/-- Characterization of `maxEntry y < k` in terms of entrywise strict upper bounds (`1 ≤ k`). -/
theorem maxEntry_lt_iff_forall {m k : ℕ} (hk : 1 ≤ k) (y : Fin m → Fin m) :
    maxEntry y < k ↔ ∀ t : Fin m, (y t : ℕ) + 1 < k := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [maxEntry_zero]; omega
  · obtain ⟨⟨t₀, ht0⟩, hle⟩ := (maxEntry_eq_iff hm y (maxEntry y)).mp rfl
    exact ⟨fun h t ↦ lt_of_le_of_lt (hle t) h, fun h ↦ ht0 ▸ h t₀⟩

/-- Sum of `pAdm (admTriple mode) m r j` for `r < k` counts avoiding parking functions with
`maxEntry y < k` and `admissiblePosCount = j`. -/
theorem card_filter_maxEntry_lt_adm (mode : AdmMode) (m k j : ℕ) :
    ((avoidingParkingFunctions m (admTriple mode)).filter fun y ↦
        maxEntry y < k ∧ admissiblePosCount (admTriple mode) y = j).card =
      ∑ r ∈ Finset.range k, pAdm (admTriple mode) m r j := by
  classical
  let S_y := (avoidingParkingFunctions m (admTriple mode)).filter fun y ↦
    maxEntry y < k ∧ admissiblePosCount (admTriple mode) y = j
  rw [Finset.card_eq_sum_card_fiberwise (f := maxEntry) (s := S_y) (t := Finset.range k)
    fun y hy ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hy).2.1]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [pAdm_eq_card]; congr 1; ext y; simp only [S_y, Finset.mem_filter, Finset.mem_range] at hr ⊢
  exact ⟨fun ⟨⟨hy, _, ha⟩, hm⟩ ↦ ⟨hy, hm, ha⟩, fun ⟨hy, hm, ha⟩ ↦ ⟨⟨hy, hm ▸ hr, ha⟩, hm⟩⟩

/-- Single-maximum contribution to `pAdm (admTriple mode) (m + 1) k l`. -/
theorem card_singleMax_pAdm (mode : AdmMode) {m k l : ℕ}
    (hk1 : 1 ≤ k) (hkm : k ≤ m + 1) (hl2 : 2 ≤ l) :
    ((avoidingParkingFunctions (m + 1) (admTriple mode)).filter fun x ↦
        maxEntry x = k ∧ admissiblePosCount (admTriple mode) x = l ∧
          (Finset.univ.filter fun i : Fin (m + 1) ↦ (x i : ℕ) = k - 1).card = 1).card =
      (l - 1) * ∑ r ∈ Finset.range k, pAdm (admTriple mode) m r (l - 1) := by
  classical
  let a : Fin (m + 1) := ⟨k - 1, by omega⟩
  let S_y := (avoidingParkingFunctions m (admTriple mode)).filter fun y ↦
    maxEntry y < k ∧ admissiblePosCount (admTriple mode) y = l - 1
  let Pairs := S_y.sigma fun y ↦ Finset.univ.filter fun p : Fin (m + 1) ↦
    IsAdmissiblePos (admTriple mode) y p
  have hPairs_card : Pairs.card =
      (l - 1) * ∑ r ∈ Finset.range k, pAdm (admTriple mode) m r (l - 1) := by
    rw [Finset.card_sigma, Finset.sum_congr rfl fun y hy ↦ (by
        rw [← admissiblePosCount_eq_card]; exact (Finset.mem_filter.mp hy).2.2 :
        (Finset.univ.filter fun p : Fin (m + 1) ↦ IsAdmissiblePos (admTriple mode) y p).card =
          l - 1), Finset.sum_const, smul_eq_mul, mul_comm, card_filter_maxEntry_lt_adm]
  rw [← hPairs_card]
  have hlt_of : ∀ y : Fin m → Fin m, maxEntry y < k → ∀ t : Fin m, Fin.castSucc (y t) < a :=
    fun y hy t ↦ Fin.lt_def.mpr
      (by have := (maxEntry_lt_iff_forall hk1 y).mp hy t; dsimp [a]; omega)
  let φ : (Σ _ : Fin m → Fin m, Fin (m + 1)) → (Fin (m + 1) → Fin (m + 1)) :=
    fun ⟨y, p⟩ ↦ insertAt p a (Fin.castSucc ∘ y)
  refine (Finset.card_bij (fun qp _ ↦ φ qp) ?_ ?_ ?_).symm
  · rintro ⟨y, p⟩ hqp
    simp only [Pairs, Finset.mem_sigma, S_y, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_avoidingParkingFunctions] at hqp ⊢
    rcases hqp with ⟨⟨⟨hpf, hav⟩, hmax, hadm_cnt⟩, hadm_p⟩; have hlt_y := hlt_of y hmax
    refine ⟨⟨isPF_insertAt_le p a hpf fun t ↦ le_of_lt (hlt_y t),
        (avoids_admTriple_insertAt mode p a y hlt_y).mpr ⟨hav, hadm_p⟩⟩, ?_, ?_, ?_⟩
    · refine (maxEntry_eq_iff (Nat.succ_pos m) _ k).mpr ⟨⟨p, by simp [φ, a]; omega⟩, fun i ↦ ?_⟩
      by_cases hi : i = p
      · subst hi; simp [φ, a]; omega
      · obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq hi
        have := Fin.lt_def.mp (hlt_y t); dsimp only [φ]
        rw [insertAt_apply_succAbove]; dsimp only [Function.comp_apply, a] at *; omega
    · dsimp only [φ]; rw [admissiblePosCount_insertAt mode p a y hlt_y hadm_p, hadm_cnt]; omega
    · have hcard := card_filter_insertAt p a (Fin.castSucc ∘ y) (fun v ↦ (v : ℕ) = k - 1)
      have h0 : (Finset.univ.filter fun t : Fin m ↦ ((Fin.castSucc ∘ y) t : ℕ) = k - 1) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun t _ ↦ by
          have := Fin.lt_def.mp (hlt_y t); dsimp only [Function.comp_apply, a] at *; omega
      rw [h0, Finset.card_empty, ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hcard; exact hcard
  · rintro ⟨y₁, p₁⟩ h1 ⟨y₂, p₂⟩ _ heq
    simp only [Pairs, Finset.mem_sigma, S_y, Finset.mem_filter] at h1
    have hp : p₁ = p₂ := by
      by_contra hne; obtain ⟨t, ht⟩ := Fin.exists_succAbove_eq (Ne.symm hne)
      have h1' : φ ⟨y₁, p₁⟩ p₂ = Fin.castSucc (y₁ t) := by
        dsimp only [φ, Function.comp_apply]; rw [← ht, insertAt_apply_succAbove]; rfl
      have h2' : φ ⟨y₂, p₂⟩ p₂ = a := by simp [φ]
      rw [heq, h2'] at h1'; exact (ne_of_lt (hlt_of y₁ h1.1.2.1 t)) h1'.symm
    subst hp
    have hy_eq : y₁ = y₂ := funext fun t ↦
      Fin.castSucc_injective _ (congrFun (insertAt_right_injective p₁ a heq) t)
    subst hy_eq; rfl
  · intro x hx
    simp only [Finset.mem_filter, mem_avoidingParkingFunctions] at hx
    rcases hx with ⟨⟨hpf, hav⟩, hmax, hadm_cnt, hcard⟩
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hcard
    have hxp : x p = a := Fin.ext
      (Finset.mem_filter.mp ((Finset.ext_iff.mp hp p).mpr (Finset.mem_singleton_self p))).2
    have hm := (maxEntry_eq_iff (Nat.succ_pos m) x k).mp hmax
    have hlt_rest : ∀ t : Fin m, x (p.succAbove t) < a := fun t ↦ by
      have hle : (x (p.succAbove t) : ℕ) + 1 ≤ k := hm.2 _
      have hne : (x (p.succAbove t) : ℕ) ≠ k - 1 := fun heq ↦ Fin.succAbove_ne p t (by
        have hmem : p.succAbove t ∈ Finset.univ.filter fun i : Fin (m + 1) ↦ (x i : ℕ) = k - 1 :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
        rwa [hp, Finset.mem_singleton] at hmem)
      exact Fin.lt_def.mpr (by dsimp [a]; omega)
    have hlt_m : ∀ t : Fin m, (x (p.succAbove t)).1 < m := fun t ↦
      lt_of_lt_of_le (Fin.lt_def.mp (hlt_rest t)) (Nat.le_of_lt_succ a.isLt)
    let y : Fin m → Fin m := fun t ↦ ⟨(x (p.succAbove t)).1, hlt_m t⟩
    have hxeq : x = insertAt p a (Fin.castSucc ∘ y) :=
      eq_insertAt_iff.mpr ⟨hxp, (funext fun t ↦ Fin.ext rfl).symm⟩
    have hy_max : maxEntry y < k := (maxEntry_lt_iff_forall hk1 y).mpr fun t ↦ by
      have := Fin.lt_def.mp (hlt_rest t); dsimp only [y, a] at *; omega
    have hy_adm : (∀ τ ∈ admTriple mode, AvoidsList y τ) ∧ IsAdmissiblePos (admTriple mode) y p :=
      (avoids_admTriple_insertAt mode p a y (hlt_of y hy_max)).mp (hxeq ▸ hav)
    have hadm_y : admissiblePosCount (admTriple mode) y = l - 1 := by
      have h1 := admissiblePosCount_insertAt mode p a y (hlt_of y hy_max) hy_adm.2
      rw [← hxeq, hadm_cnt] at h1; omega
    refine ⟨⟨y, p⟩, Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨mem_avoidingParkingFunctions.mpr
      ⟨isPF_of_insertAt p a hpf hxp (fun t ↦ le_of_lt (hlt_rest t)) hlt_m, hy_adm.1⟩,
      hy_max, hadm_y⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy_adm.2⟩⟩, hxeq.symm⟩

/-- Witness from the proof of Theorem `\ref{thm: 112-122}`: for `π = 3311` (`![2, 2, 0, 0]`), the
admissible positions for `{111, 121, 122}` are `{0, 2, 4}` (1-indexed `1, 3, 5`). -/
theorem witness_3311_admissible :
    let w : Fin 4 → Fin 4 := ![2, 2, 0, 0]
    w ∈ avoidingParkingFunctions 4 {pat111, pat121, pat122} ∧
      (∀ p : Fin 5, IsAdmissiblePos {pat111, pat121, pat122} w p ↔
        p = 0 ∨ p = 2 ∨ p = 4) ∧
      admissiblePosCount {pat111, pat121, pat122} w = 3 := by
  classical
  intro w
  have hadm : ∀ p : Fin 5, IsAdmissiblePos {pat111, pat121, pat122} w p ↔
      p = 0 ∨ p = 2 ∨ p = 4 := fun p ↦ by
    rw [← admTriple_ends121, isAdmissiblePos_admTriple_iff]
    fin_cases p <;> (dsimp only [w]; decide)
  refine ⟨mem_avoidingParkingFunctions.mpr ⟨isParkingFunction_iff.mpr (fun j ↦ by
      fin_cases j <;> decide), ?_⟩, hadm, ?_⟩
  · intro τ hτ
    rcases hτ with rfl | rfl | rfl
    · rw [avoids_pat111_triple_iff]; decide
    · rw [avoids_pat121_iff]; decide
    · rw [avoids_pat122_iff]; decide
  · rw [admissiblePosCount_eq_card,
      show (Finset.univ.filter fun p : Fin 5 ↦ IsAdmissiblePos {pat111, pat121, pat122} w p) =
        {0, 2, 4} by ext p; simp [hadm]]
    decide

/-- Witness from the proof of Theorem `\ref{thm: 112-122}`: `π = 3123` (`![2, 0, 1, 2]`) avoids
`{111, 121, 122}` even though its largest entries are non-adjacent. -/
theorem witness_3123_avoids :
    (![2, 0, 1, 2] : Fin 4 → Fin 4) ∈ avoidingParkingFunctions 4 {pat111, pat121, pat122} := by
  refine mem_avoidingParkingFunctions.mpr
    ⟨isParkingFunction_iff.mpr (fun j ↦ by fin_cases j <;> decide), fun τ hτ ↦ ?_⟩
  rcases hτ with rfl | rfl | rfl
  · rw [avoids_pat111_triple_iff]; decide
  · rw [avoids_pat121_iff]; decide
  · rw [avoids_pat122_iff]; decide

end Theorem112_122

end Papers.arxiv_2610_02489
