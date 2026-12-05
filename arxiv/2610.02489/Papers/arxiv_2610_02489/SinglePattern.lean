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
import Mathlib.Tactic.FinCases
import Papers.arxiv_2610_02489.PatternInsertion

/-!
# Avoiding `111` and a Single Pattern in `{212, 221, 122}`

Formalization of Theorem `\label{thm: 212}` in Section 4 (`\label{sec: 111-single}`) of Kassie
Archer and Robert P. Laudone, *Pattern restricted parking functions with limited preferences*
(`arXiv:2610.02489`), proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2610.02489».count212Max`: number of `{pat111, σ}`-avoiding parking functions
  of length `n` with `maxEntry x = k`.
- `Papers.«arxiv-2610.02489».count212Max_rec`, `Papers.«arxiv-2610.02489».count212Max_diag`,
  `Papers.«arxiv-2610.02489».avoidingCount_pat212_eq_pat122`,
  `Papers.«arxiv-2610.02489».avoidingCount_pat212_eq_pat221`,
  `Papers.«arxiv-2610.02489».avoidingCount_pat221_eq_pat122`: Theorem `\label{thm: 212}`.

## Source correspondence & errata

* `Pattern-restricted-parking-functions.tex`:
  Section 4 (`\label{sec: 111-single}`), Theorem `\label{thm: 212}`.
* Source discrepancies: none in this module.
-/

public section

namespace Papers.arxiv_2610_02489

open Combinatorics

/-! ### Theorem `\label{thm: 212}`: `{111, σ}` for `σ ∈ {212, 221, 122}` -/

/-- The number `p_{n,k}` of `{111, σ}`-avoiding parking functions of size `n` with
`maxEntry = k`. -/
noncomputable def count212Max (σ : List ℕ) (n k : ℕ) : ℕ :=
  ((avoidingParkingFunctions n {pat111, σ}).filter fun x ↦ maxEntry x = k).card

/-- Definitional unfolding lemma for `count212Max`. -/
theorem count212Max_def (σ : List ℕ) (n k : ℕ) :
    count212Max σ n k =
      ((avoidingParkingFunctions n {pat111, σ}).filter fun x ↦ maxEntry x = k).card := by rfl

/-- Reversal symmetry equates `count212Max pat221 n k` and `count212Max pat122 n k`. -/
theorem count212Max_pat221_eq_pat122 (n k : ℕ) :
    count212Max pat221 n k = count212Max pat122 n k := by
  rw [count212Max_def, count212Max_def, ← reverse_pair pat122 pat221 rfl]
  exact card_avoiding_maxEntry_reverse {pat111, pat122}

/-- Reversal symmetry equates `avoidingCount n {pat111, pat221}` and
`avoidingCount n {pat111, pat122}`. -/
theorem avoidingCount_pat221_eq_pat122 (n : ℕ) :
    avoidingCount n {pat111, pat221} = avoidingCount n {pat111, pat122} := by
  rw [← reverse_pair pat122 pat221 rfl]
  exact avoidingCount_reverse_set n {pat111, pat122}

/-- For `1 ≤ n`, `avoidingCount n {pat111, σ}` is the sum of `count212Max σ n k` over
`1 ≤ k ≤ n`. -/
theorem avoidingCount_eq_sum_count212Max (σ : List ℕ) {n : ℕ} (hn : 1 ≤ n) :
    avoidingCount n {pat111, σ} = ∑ k ∈ Finset.Icc 1 n, count212Max σ n k := by
  rw [avoidingCount_def]; simp only [count212Max_def]
  refine Finset.card_eq_sum_card_fiberwise fun x _ ↦ ?_
  simp only [Finset.mem_coe, Finset.mem_Icc]; exact ⟨maxEntry_pos hn x, maxEntry_le x⟩

private lemma count212Max_eq_zero_of_outside (σ : List ℕ) {n k : ℕ} (hn : 1 ≤ n)
    (hk : k = 0 ∨ n < k) : count212Max σ n k = 0 := by
  rw [count212Max_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x _; have := maxEntry_pos hn x; have := maxEntry_le x; omega

private lemma count212Max_zero (σ : List ℕ) (hσ : σ ≠ []) (k : ℕ) :
    count212Max σ 0 k = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk
    rw [count212Max_def, Finset.filter_eq_self.mpr fun x _ ↦ maxEntry_zero x, ← avoidingCount_def,
      avoidingCount_zero _ fun τ hτ ↦ (Set.mem_insert_iff.mp hτ).elim (fun h ↦ h ▸ by decide)
        fun h ↦ (Set.mem_singleton_iff.mp h) ▸ hσ]; simp
  · simp only [hk, ↓reduceIte, count212Max_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _; rw [maxEntry_zero]; exact Ne.symm hk

/-- Base case `(n, k) = (1, 1)` for `σ ∈ {pat212, pat221, pat122}`. -/
theorem count212Max_one_one {σ : List ℕ}
    (hσ : σ ∈ ({pat212, pat221, pat122} : Set (List ℕ))) : count212Max σ 1 1 = 1 := by
  have hlen : σ.length = 3 := by rcases hσ with rfl | rfl | rfl <;> rfl
  rw [count212Max_def, avoidingParkingFunctions_two_patterns_small (by omega) σ hlen,
    Finset.card_eq_one]
  refine ⟨![0], Finset.ext fun x ↦ ?_⟩
  simp only [Finset.mem_filter, mem_parkingFunctions, Finset.mem_singleton]
  exact ⟨fun _ ↦ funext fun i ↦ by fin_cases i; exact Fin.eq_zero _, fun h ↦ h ▸
    ⟨isParkingFunction_iff.mpr fun j ↦ by fin_cases j; decide,
      (maxEntry_eq_iff (by omega) _ 1).mpr ⟨⟨0, by simp⟩, fun i ↦ by fin_cases i; simp⟩⟩⟩

/-- Base case `(n, k) = (2, 1)` for `σ ∈ {pat212, pat221, pat122}`. -/
theorem count212Max_two_one {σ : List ℕ}
    (hσ : σ ∈ ({pat212, pat221, pat122} : Set (List ℕ))) : count212Max σ 2 1 = 1 := by
  have hlen : σ.length = 3 := by rcases hσ with rfl | rfl | rfl <;> rfl
  rw [count212Max_def, avoidingParkingFunctions_two_patterns_small (by omega) σ hlen,
    Finset.card_eq_one]
  refine ⟨![0, 0], Finset.ext fun x ↦ ?_⟩
  simp only [Finset.mem_filter, mem_parkingFunctions, Finset.mem_singleton]
  exact ⟨fun ⟨_, hm⟩ ↦ funext fun i ↦ by
    have := ((maxEntry_eq_iff (by omega) x 1).mp hm).2 i
    fin_cases i <;> exact Fin.ext (by simp at this ⊢; omega),
    fun h ↦ h ▸ ⟨isParkingFunction_iff.mpr fun j ↦ by fin_cases j <;> decide,
      (maxEntry_eq_iff (by omega) _ 1).mpr ⟨⟨0, by simp⟩, fun i ↦ by fin_cases i <;> simp⟩⟩⟩

/-- Base case `(n, k) = (2, 2)` for `σ ∈ {pat212, pat221, pat122}`. -/
theorem count212Max_two_two {σ : List ℕ}
    (hσ : σ ∈ ({pat212, pat221, pat122} : Set (List ℕ))) : count212Max σ 2 2 = 2 := by
  have hlen : σ.length = 3 := by rcases hσ with rfl | rfl | rfl <;> rfl
  rw [count212Max_def, avoidingParkingFunctions_two_patterns_small (by omega) σ hlen,
    Finset.card_eq_two]
  refine ⟨![0, 1], ![1, 0], fun h ↦ by simpa using congrFun h 0, Finset.ext fun x ↦ ?_⟩
  simp only [Finset.mem_filter, mem_parkingFunctions, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun ⟨hpf, hm⟩ ↦ ?_, fun h ↦ h.elim
    (fun h ↦ h ▸ ⟨isParkingFunction_iff.mpr fun j ↦ by fin_cases j <;> decide,
      (maxEntry_eq_iff (by omega) _ 2).mpr ⟨⟨1, by simp⟩, fun i ↦ by fin_cases i <;> simp⟩⟩)
    (fun h ↦ h ▸ ⟨isParkingFunction_iff.mpr fun j ↦ by fin_cases j <;> decide,
      (maxEntry_eq_iff (by omega) _ 2).mpr ⟨⟨0, by simp⟩, fun i ↦ by fin_cases i <;> simp⟩⟩)⟩
  by_cases h0 : x 0 = 0 <;> by_cases h1 : x 1 = 0
  · obtain ⟨i, hi⟩ := ((maxEntry_eq_iff (by omega) x 2).mp hm).1
    fin_cases i <;> simp [h0, h1] at hi
  · left; funext i; fin_cases i
    exacts [h0, Fin.ext (by have := (x 1).isLt; have := Fin.val_ne_of_ne h1; simp; omega)]
  · right; funext i; fin_cases i
    exacts [Fin.ext (by have := (x 0).isLt; have := Fin.val_ne_of_ne h0; simp; omega), h1]
  · have hle := isParkingFunction_iff.mp hpf 0
    have h0e : (Finset.univ.filter fun i : Fin 2 ↦ x i ≤ 0) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun i _ hle0 ↦ by
        fin_cases i; exacts [h0 (le_antisymm hle0 (Fin.zero_le _)),
          h1 (le_antisymm hle0 (Fin.zero_le _))]
    rw [h0e, Finset.card_empty] at hle; simp at hle

/-- For `n ≥ 3`, no `{111, σ}`-avoiding parking function has `maxEntry x = 1`. -/
theorem count212Max_ge_three_one {σ : List ℕ}
    (hσ : σ ∈ ({pat212, pat221, pat122} : Set (List ℕ))) {n : ℕ} (hn : 3 ≤ n) :
    count212Max σ n 1 = 0 := by
  have _ := hσ
  rw [count212Max_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x hx hm; rw [mem_avoidingParkingFunctions] at hx
  have h111 := (avoids_pat111_iff x).mp (hx.2 pat111 (Set.mem_insert _ _)) ⟨0, by omega⟩
  have hm2 := ((maxEntry_eq_iff (by omega) x 1).mp hm).2
  have hall : (Finset.univ.filter fun i : Fin n ↦ x i = ⟨0, by omega⟩) = Finset.univ :=
    Finset.filter_eq_self.mpr fun i _ ↦ Fin.ext (by have := hm2 i; dsimp at *; omega)
  rw [hall, Finset.card_univ, Fintype.card_fin] at h111; omega

private lemma card_singleMax_insertAt {m : ℕ} {σ : List ℕ} (hσ : σ = pat212 ∨ σ = pat122)
    (a : Fin (m + 1)) (P : (Fin (m + 1) → Fin (m + 1)) → Prop) [DecidablePred P]
    (Q : (Fin m → Fin m) → Prop) [DecidablePred Q]
    (hy_lt : ∀ y : Fin m → Fin m, Q y → ∀ t : Fin m, (y t).1 < a.1)
    (hP_fwd : ∀ p (y : Fin m → Fin m), Q y → P (insertAt p a (Fin.castSucc ∘ y)))
    (hP_bwd : ∀ x : Fin (m + 1) → Fin (m + 1), IsParkingFunction x → P x →
      (∀ i, x i ≤ a) ∧ (Finset.univ.filter fun i : Fin (m + 1) ↦ x i = a).card = 1)
    (hQ_bwd : ∀ (p : Fin (m + 1)) (x : Fin (m + 1) → Fin (m + 1))
      (hlt : ∀ t : Fin m, (x (p.succAbove t)).1 < a.1),
      P x → x p = a → Q (fun t ↦ ⟨(x (p.succAbove t)).1, by have := hlt t; omega⟩)) :
    ((avoidingParkingFunctions (m + 1) {pat111, σ}).filter P).card =
      (m + 1) * ((avoidingParkingFunctions m {pat111, σ}).filter Q).card := by
  refine card_bij_insertAt a Fin.castSucc (fun _ _ h ↦ Fin.castSucc_lt_castSucc_iff.mpr h) P Q
    (fun y hQ t h ↦ absurd (congrArg Fin.val h) (Nat.ne_of_lt (hy_lt y hQ t)))
    (fun p y hy_av hQ ↦ avoids_insertAt_castSucc hσ p a (hy_lt y hQ) hy_av)
    (fun p y hpf hQ ↦ ⟨isPF_insertAt_castSucc p a hpf, hP_fwd p y hQ⟩) fun x hx hP ↦ ?_
  have hpf := (mem_avoidingParkingFunctions.mp hx).1
  obtain ⟨hle, hcard⟩ := hP_bwd x hpf hP; obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hcard
  have hxp : x p = a := (Finset.mem_filter.mp
    ((Finset.ext_iff.mp hp p).mpr (Finset.mem_singleton.mpr rfl))).2
  have hlt : ∀ t : Fin m, (x (p.succAbove t)).1 < a.1 := fun t ↦ by
    have hne : x (p.succAbove t) ≠ a := fun ht ↦ Fin.succAbove_ne p t
      (Finset.mem_singleton.mp (hp ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩))
    exact Fin.lt_def.mp (lt_of_le_of_ne (hle (p.succAbove t)) hne)
  exact ⟨p, hxp, fun t ↦ ⟨(x (p.succAbove t)).1, by have := hlt t; omega⟩,
    funext fun _ ↦ Fin.ext rfl, isPF_of_insertAt_castSucc p a hpf hxp hlt, hQ_bwd p x hlt hP hxp⟩

private lemma count212Max_diag_aux {σ : List ℕ} (hσ : σ = pat212 ∨ σ = pat122) (m : ℕ) :
    count212Max σ (m + 1 + 1) (m + 1 + 1) =
      (m + 1 + 1) * avoidingCount (m + 1) {pat111, σ} := by
  rw [count212Max_def, avoidingCount_def, ← (Finset.filter_eq_self
    (s := avoidingParkingFunctions (m + 1) {pat111, σ}) (p := fun _ ↦ True)).mpr
      fun _ _ ↦ trivial]
  refine card_singleMax_insertAt hσ (Fin.last (m + 1)) (fun x ↦ maxEntry x = m + 1 + 1)
    (fun _ ↦ True) (fun y _ t ↦ by simp; omega)
    (fun p y _ ↦ (maxEntry_eq_iff (by omega)
      (insertAt p (Fin.last (m + 1)) (Fin.castSucc ∘ y)) (m + 1 + 1)).mpr
        ⟨⟨p, by simp⟩, fun _ ↦ Fin.isLt _⟩)
    (fun x hpf hm ↦ ⟨fun i ↦ Fin.le_def.mpr (by have := (x i).isLt; simp; omega), ?_⟩)
    fun _ _ _ _ _ ↦ trivial
  obtain ⟨⟨p₀, hp₀⟩, _⟩ := (maxEntry_eq_iff (by omega) x (m + 1 + 1)).mp hm
  have h1 : 1 ≤ (Finset.univ.filter fun i : Fin (m + 1 + 1) ↦ x i = Fin.last (m + 1)).card :=
    Finset.card_pos.mpr ⟨p₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext (by simp; omega)⟩⟩
  have hle := le_trans (isParkingFunction_iff.mp hpf ⟨m, by omega⟩)
    (Finset.card_le_card (show
        (Finset.univ.filter fun i : Fin (m + 1 + 1) ↦ x i ≤ ⟨m, by omega⟩) ⊆
        Finset.univ.filter fun i : Fin (m + 1 + 1) ↦ ¬ x i = Fin.last (m + 1) from fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, Fin.ext_iff,
        Fin.val_last] at hi ⊢; omega))
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (m + 1 + 1)))) (p := fun i ↦ x i = Fin.last (m + 1))
  rw [Finset.card_univ, Fintype.card_fin] at hsum; dsimp only at hle; omega

/-- Diagonal identity `p_{n,n} = n * p_{n-1}(111, σ)` for `n ≥ 3` and
`σ ∈ {pat212, pat221, pat122}`. -/
theorem count212Max_diag {σ : List ℕ}
    (hσ : σ ∈ ({pat212, pat221, pat122} : Set (List ℕ))) {n : ℕ} (hn : 3 ≤ n) :
    count212Max σ n n = n * avoidingCount (n - 1) {pat111, σ} := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; simp only [show m + 3 - 1 = m + 2 by omega]
  rcases hσ with rfl | rfl | rfl
  · exact count212Max_diag_aux (Or.inl rfl) (m + 1)
  · rw [count212Max_pat221_eq_pat122, avoidingCount_pat221_eq_pat122]
    exact count212Max_diag_aux (Or.inr rfl) (m + 1)
  · exact count212Max_diag_aux (Or.inr rfl) (m + 1)

private lemma count212Max_part_noPrev (σ : List ℕ) {n k : ℕ}
    (hn : 3 ≤ n) (hk1 : 1 < k) (hkn : k < n) :
    ((avoidingParkingFunctions n {pat111, σ}).filter fun x ↦
        maxEntry x = k ∧ ¬ ∃ i : Fin n, (x i : ℕ) = k - 2).card =
      count212Max σ n (k - 1) := by
  rw [count212Max_def]; symm
  refine card_swapVal_up_eq {pat111, σ} (by omega : k - 1 < n) (by omega : k - 2 + 1 = k - 1)
    _ _ ?_ ?_
  · rintro y hy_mem hm
    have h111 := (avoids_pat111_iff y).mp
      ((mem_avoidingParkingFunctions.mp hy_mem).2 pat111 (Set.mem_insert _ _)) ⟨k - 2, by omega⟩
    have hm' := (maxEntry_eq_iff (by omega) y (k - 1)).mp hm
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun i ↦ (y i : ℕ) < k - 2)
    have hsub : (Finset.univ.filter fun i : Fin n ↦ ¬ (y i : ℕ) < k - 2) =
        Finset.univ.filter fun i : Fin n ↦ y i = ⟨k - 2, by omega⟩ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
      have := hm'.2 i; omega
    rw [hsub, Finset.card_univ, Fintype.card_fin] at hsum; obtain ⟨i0, hi0⟩ := hm'.1
    refine ⟨fun i ↦ Nat.ne_of_lt (hm'.2 i), by omega, (maxEntry_eq_iff (by omega) _ k).mpr
      ⟨⟨i0, by simp [show (y i0 : ℕ) = k - 2 by omega]; omega⟩, fun i ↦ ?_⟩, fun ⟨i, hi⟩ ↦ ?_⟩
    · simp only [val_ite_mk]; have := hm'.2 i; split_ifs <;> omega
    · simp only [val_ite_mk] at hi; split_ifs at hi <;> omega
  · rintro x _ ⟨hm, hno⟩; have hm' := (maxEntry_eq_iff (by omega) x k).mp hm
    obtain ⟨i0, hi0⟩ := hm'.1
    refine ⟨fun i h ↦ hno ⟨i, h⟩, (maxEntry_eq_iff (by omega) _ (k - 1)).mpr
      ⟨⟨i0, by simp [show (x i0 : ℕ) = k - 1 by omega]; omega⟩, fun i ↦ ?_⟩⟩
    simp only [val_ite_mk]; have := hm'.2 i; have : (x i : ℕ) ≠ k - 2 := fun h ↦ hno ⟨i, h⟩
    split_ifs <;> omega

private lemma count212Max_part_singleMax {σ : List ℕ} (hσ : σ = pat212 ∨ σ = pat122)
    {n k : ℕ} (hn : 3 ≤ n) (hk1 : 1 < k) (hkn : k < n) :
    ((avoidingParkingFunctions n {pat111, σ}).filter fun x ↦
        (maxEntry x = k ∧ ∃ i : Fin n, (x i : ℕ) = k - 2) ∧
        (Finset.univ.filter fun i : Fin n ↦ x i = ⟨k - 1, by omega⟩).card = 1).card =
      n * count212Max σ (n - 1) (k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
  simp only [Nat.add_sub_cancel, count212Max_def]; let a : Fin (m + 1) := ⟨k - 1, by omega⟩
  refine card_singleMax_insertAt hσ a
    (fun x ↦ (maxEntry x = k ∧ ∃ i : Fin (m + 1), (x i : ℕ) = k - 2) ∧
      (Finset.univ.filter fun i : Fin (m + 1) ↦ x i = a).card = 1)
    (fun y ↦ maxEntry y = k - 1)
    (fun y hm t ↦ by
      have := ((maxEntry_eq_iff (by omega) y (k - 1)).mp hm).2 t; dsimp [a]; omega)
    (fun p y hm ↦ ?_)
    (fun x _ hP ↦ ⟨fun i ↦ Fin.le_def.mpr (by
      have := ((maxEntry_eq_iff (by omega) x k).mp hP.1.1).2 i; dsimp [a]; omega), hP.2⟩)
    fun p x hlt hP hxp ↦ ?_
  · have hm' := (maxEntry_eq_iff (by omega) y (k - 1)).mp hm; obtain ⟨t₀, ht₀⟩ := hm'.1
    have hc := card_filter_insertAt p a (Fin.castSucc ∘ y) (· = a)
    have h0 : (Finset.univ.filter fun t : Fin m ↦ (Fin.castSucc ∘ y) t = a) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun t _ h ↦ by
        have := congrArg Fin.val h; have := hm'.2 t; dsimp [a] at *; omega
    rw [h0, Finset.card_empty] at hc
    refine ⟨⟨(maxEntry_eq_iff (by omega) _ k).mpr ⟨⟨p, by simp [a]; omega⟩, fun i ↦ ?_⟩,
      ⟨p.succAbove t₀, by simp; omega⟩⟩, by simpa using hc⟩
    rcases eq_or_ne i p with rfl | hip; · simp [a]; omega
    obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq hip; have := hm'.2 t; simp; omega
  · obtain ⟨i₀, hi₀⟩ := hP.1.2; obtain ⟨t₀, rfl⟩ := Fin.exists_succAbove_eq
      (show i₀ ≠ p from fun h ↦ by have := congrArg Fin.val (h ▸ hxp); dsimp [a] at *; omega)
    exact (maxEntry_eq_iff (by omega) _ (k - 1)).mpr
      ⟨⟨t₀, by dsimp; omega⟩, fun t ↦ by have := hlt t; dsimp [a] at *; omega⟩

private lemma count212Max_part_doubleMax {σ : List ℕ} (hσ : σ = pat212 ∨ σ = pat122)
    {n k : ℕ} (hn : 3 ≤ n) (hk1 : 1 < k) (hkn : k < n) :
    ((avoidingParkingFunctions n {pat111, σ}).filter fun x ↦
        (maxEntry x = k ∧ ∃ i : Fin n, (x i : ℕ) = k - 2) ∧
        (Finset.univ.filter fun i : Fin n ↦ x i = ⟨k - 1, by omega⟩).card = 2).card =
      (n - 1) * count212Max σ (n - 2) (k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ n)
  simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, count212Max_def]
  let mode : TwoMode := if σ = pat212 then .adj else .first
  let a : Fin (m + 2) := ⟨k - 1, by omega⟩
  let f : Fin m → Fin (m + 2) := Fin.castLE (by omega)
  have hf_mono : StrictMono f := fun _ _ h ↦ Fin.lt_def.mpr (Fin.lt_def.mp h)
  refine card_bij_twoInsert mode a f hf_mono
    (fun x ↦ (maxEntry x = k ∧ ∃ i : Fin (m + 2), (x i : ℕ) = k - 2) ∧
      (Finset.univ.filter fun i : Fin (m + 2) ↦ x i = a).card = 2)
    (fun y ↦ maxEntry y = k - 1)
    (fun y hm t h ↦ by
      have := ((maxEntry_eq_iff (by omega) y (k - 1)).mp hm).2 t
      have := congrArg Fin.val h; dsimp [f, a] at *; omega)
    (fun p y hy_av hm ↦ avoids_max_twoInsert hσ p a (f ∘ y)
      (fun t ↦ Fin.lt_def.mpr (by
        have := ((maxEntry_eq_iff (by omega) y (k - 1)).mp hm).2 t; dsimp [f, a]; omega))
      ((avoidsList_comp_strictMono_left hf_mono σ).mpr hy_av))
    (fun p y hpf hm ↦ ?_) (fun x hx ⟨⟨hm, hi_prev⟩, hcard⟩ ↦ ?_)
  · have hm' := (maxEntry_eq_iff (by omega) y (k - 1)).mp hm; obtain ⟨t₀, ht₀⟩ := hm'.1
    have hpf_g : IsParkingFunction (twoInsert mode p a (f ∘ y)) :=
      isPF_of_insert_le (by omega : m ≤ m + 2) 2 a _ y (by dsimp [a]; omega)
        (fun j ↦ card_filter_twoInsert_le mode p a (f ∘ y) j) (by omega) hpf
    have hc := card_filter_twoInsert mode p a (f ∘ y) (· = a)
    have h0 : (Finset.univ.filter fun t : Fin m ↦ (f ∘ y) t = a) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun t _ h ↦ by
        have := congrArg Fin.val h; have := hm'.2 t; dsimp [f, a] at *; omega
    rw [h0, Finset.card_empty] at hc
    refine ⟨hpf_g, ⟨(maxEntry_eq_iff (by omega) _ k).mpr
      ⟨⟨outerPos mode p, by rw [twoInsert_apply_outer]; dsimp [a]; omega⟩, fun i ↦ ?_⟩,
      ⟨(outerPos mode p).succAbove (p.succAbove t₀),
        by rw [twoInsert_apply_rest]; dsimp [f]; omega⟩⟩, by simpa using hc⟩
    rcases twoInsert_cases mode p i with rfl | rfl | ⟨t, rfl⟩
    · rw [twoInsert_apply_outer]; dsimp [a]; omega
    · rw [twoInsert_apply_inner]; dsimp [a]; omega
    · rw [twoInsert_apply_rest]; have := hm'.2 t; dsimp [f]; omega
  · have hx_mem := mem_avoidingParkingFunctions.mp hx
    have hm' := (maxEntry_eq_iff (by omega) x k).mp hm
    obtain ⟨p, hx1, hx2, hlt⟩ := extract_two_pos_max hσ (hx_mem.2 σ (Set.mem_insert_of_mem _ rfl))
      (fun i ↦ Fin.le_def.mpr (by have := hm'.2 i; dsimp [a]; omega)) hcard
    change x (outerPos mode p) = a at hx1
    change x ((outerPos mode p).succAbove p) = a at hx2
    change ∀ t : Fin m, x ((outerPos mode p).succAbove (p.succAbove t)) < a at hlt
    let y : Fin m → Fin m := fun t ↦
      ⟨(x ((outerPos mode p).succAbove (p.succAbove t))).1,
        by have := Fin.lt_def.mp (hlt t); dsimp [a] at *; omega⟩
    have hy_comp : f ∘ y = x ∘ ((outerPos mode p).succAbove ∘ p.succAbove) :=
      funext fun t ↦ Fin.ext rfl
    have hpf_y : IsParkingFunction y := isPF_of_insert_lt_bwd (by omega : m ≤ m + 2) 2 a x y
      (fun j ↦ by
        have hc := card_filter_twoInsert_le mode p a (f ∘ y) j
        rwa [hy_comp, ← eq_twoInsert_of mode p a x hx1 hx2] at hc)
      (fun t ↦ by have := Fin.lt_def.mp (hlt t); dsimp [y, a] at *; omega) hx_mem.1
    obtain ⟨i₀, hi₀⟩ := hi_prev
    obtain ⟨t₀, ht₀⟩ := exists_twoInsert_rest_of_ne mode p hx1 hx2 (i := i₀) fun h ↦ by
      have := congrArg Fin.val h; dsimp [a] at *; omega
    refine ⟨p, hx1, hx2, y, hy_comp, hpf_y, (maxEntry_eq_iff (by omega) y (k - 1)).mpr
      ⟨⟨t₀, by dsimp [y]; rw [ht₀]; omega⟩,
        fun t ↦ by have := Fin.lt_def.mp (hlt t); dsimp [y, a] at *; omega⟩⟩

private lemma count212Max_rec_aux {σ : List ℕ} (hσ : σ = pat212 ∨ σ = pat122)
    {n k : ℕ} (hn : 3 ≤ n) (hk1 : 1 < k) (hkn : k < n) :
    count212Max σ n k = count212Max σ n (k - 1) +
      n * count212Max σ (n - 1) (k - 1) + (n - 1) * count212Max σ (n - 2) (k - 1) := by
  have h1 : count212Max σ n k =
      ((avoidingParkingFunctions n {pat111, σ}).filter fun x ↦
        maxEntry x = k ∧ ¬ ∃ i : Fin n, (x i : ℕ) = k - 2).card +
      ((avoidingParkingFunctions n {pat111, σ}).filter fun x ↦
        maxEntry x = k ∧ ∃ i : Fin n, (x i : ℕ) = k - 2).card := by
    rw [count212Max_def, ← Finset.card_filter_add_card_filter_not
      (s := (avoidingParkingFunctions n {pat111, σ}).filter fun x ↦ maxEntry x = k)
      (p := fun x ↦ ∃ i : Fin n, (x i : ℕ) = k - 2), add_comm]
    simp only [Finset.filter_filter]
  have h2 := card_split_one_two
    ((avoidingParkingFunctions n {pat111, σ}).filter fun x ↦
      maxEntry x = k ∧ ∃ i : Fin n, (x i : ℕ) = k - 2)
    ⟨k - 1, by omega⟩ fun x hx ↦ by
      simp only [Finset.mem_filter, mem_avoidingParkingFunctions] at hx
      obtain ⟨i0, hi0⟩ := ((maxEntry_eq_iff (by omega) x k).mp hx.2.1).1
      exact ⟨Finset.card_pos.mpr ⟨i0, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Fin.ext (by simp; omega)⟩⟩,
        (avoids_pat111_iff x).mp (hx.1.2 pat111 (Set.mem_insert _ _)) ⟨k - 1, by omega⟩⟩
  simp only [Finset.filter_filter] at h2
  rw [h1, h2, count212Max_part_noPrev σ hn hk1 hkn,
    count212Max_part_singleMax hσ hn hk1 hkn, count212Max_part_doubleMax hσ hn hk1 hkn]; omega

/-- Recurrence `p_{n,k} = p_{n,k-1} + n p_{n-1,k-1} + (n-1) p_{n-2,k-1}` for `3 ≤ n`, `1 < k < n`,
and `σ ∈ {pat212, pat221, pat122}`. -/
theorem count212Max_rec {σ : List ℕ}
    (hσ : σ ∈ ({pat212, pat221, pat122} : Set (List ℕ))) {n k : ℕ}
    (hn : 3 ≤ n) (hk1 : 1 < k) (hkn : k < n) :
    count212Max σ n k = count212Max σ n (k - 1) +
      n * count212Max σ (n - 1) (k - 1) + (n - 1) * count212Max σ (n - 2) (k - 1) := by
  rcases hσ with rfl | rfl | rfl
  · exact count212Max_rec_aux (Or.inl rfl) hn hk1 hkn
  · simp only [count212Max_pat221_eq_pat122]; exact count212Max_rec_aux (Or.inr rfl) hn hk1 hkn
  · exact count212Max_rec_aux (Or.inr rfl) hn hk1 hkn

private lemma pair_212_122 (m : ℕ) :
    (∀ r : ℕ, count212Max pat212 m r = count212Max pat122 m r) ∧
      avoidingCount m {pat111, pat212} = avoidingCount m {pat111, pat122} := by
  induction m using Nat.strong_induction_on with | ind m ih =>
    have hcounts : ∀ r : ℕ, count212Max pat212 m r = count212Max pat122 m r := by
      intro r; induction r using Nat.strong_induction_on with | ind r ihr =>
        cases m with
        | zero =>
          rw [count212Max_zero pat212 (by decide) r, count212Max_zero pat122 (by decide) r]
        | succ m' =>
          by_cases hout : r = 0 ∨ m' + 1 < r
          · rw [count212Max_eq_zero_of_outside pat212 (by omega) hout,
              count212Max_eq_zero_of_outside pat122 (by omega) hout]
          · rcases m' with _ | _ | m
            · rw [show r = 1 by omega, count212Max_one_one (by simp),
                count212Max_one_one (by simp)]
            · rcases show r = 1 ∨ r = 2 by omega with rfl | rfl
              · rw [count212Max_two_one (by simp), count212Max_two_one (by simp)]
              · rw [count212Max_two_two (by simp), count212Max_two_two (by simp)]
            · set n := m + 3
              rcases lt_or_eq_of_le (by omega : 1 ≤ r) with hr1 | hr1
              · rcases lt_or_eq_of_le (by omega : r ≤ n) with hrn | rfl
                · rw [count212Max_rec (by simp) (by omega) hr1 hrn,
                    count212Max_rec (by simp) (by omega) hr1 hrn, ihr (r - 1) (by omega),
                    (ih (n - 1) (by omega)).1 (r - 1), (ih (n - 2) (by omega)).1 (r - 1)]
                · rw [count212Max_diag (by simp) (by omega),
                    count212Max_diag (by simp) (by omega), (ih (n - 1) (by omega)).2]
              · rw [← hr1, count212Max_ge_three_one (by simp) (by omega),
                  count212Max_ge_three_one (by simp) (by omega)]
    refine ⟨hcounts, ?_⟩
    cases m with
    | zero => rw [avoidingCount_zero _ (by rintro τ (rfl | rfl) <;> decide),
        avoidingCount_zero _ (by rintro τ (rfl | rfl) <;> decide)]
    | succ m =>
      rw [avoidingCount_eq_sum_count212Max pat212 (by omega),
        avoidingCount_eq_sum_count212Max pat122 (by omega)]
      exact Finset.sum_congr rfl fun r _ ↦ hcounts r

/-- Equality of `maxEntry`-refined counts `count212Max pat212 n k = count212Max pat122 n k`. -/
theorem count212Max_pat212_eq_pat122 (n k : ℕ) :
    count212Max pat212 n k = count212Max pat122 n k := (pair_212_122 n).1 k

/-- Wilf-equivalence `p_n(111, 212) = p_n(111, 122)`. -/
theorem avoidingCount_pat212_eq_pat122 (n : ℕ) :
    avoidingCount n {pat111, pat212} = avoidingCount n {pat111, pat122} := (pair_212_122 n).2

/-- Wilf-equivalence `p_n(111, 212) = p_n(111, 221)`. -/
theorem avoidingCount_pat212_eq_pat221 (n : ℕ) :
    avoidingCount n {pat111, pat212} = avoidingCount n {pat111, pat221} :=
  (avoidingCount_pat212_eq_pat122 n).trans (avoidingCount_pat221_eq_pat122 n).symm

end Papers.arxiv_2610_02489
