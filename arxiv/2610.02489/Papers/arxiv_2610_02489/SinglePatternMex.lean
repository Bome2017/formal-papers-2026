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
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FinCases
import Papers.arxiv_2610_02489.PatternInsertion

/-!
# Avoiding `111` and a Single Pattern in `{121, 211, 112}`

Formalization of Theorem `\label{thm: 121}` in Section 4 (`\label{sec: 111-single}`) of Kassie
Archer and Robert P. Laudone, *Pattern restricted parking functions with limited preferences*
(`arXiv:2610.02489`), proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2610.02489».count121Mex`: number of `{pat111, σ}`-avoiding parking functions
  of length `n` with `mexPref x = k`.
- `Papers.«arxiv-2610.02489».count121Mex_one`, `Papers.«arxiv-2610.02489».count121Mex_rec_nat`,
  `Papers.«arxiv-2610.02489».count121Mex_rec_int`, `Papers.«arxiv-2610.02489».count121Mex_self`,
  `Papers.«arxiv-2610.02489».avoidingCount_pat121_eq_pat112`,
  `Papers.«arxiv-2610.02489».avoidingCount_pat121_eq_pat211`,
  `Papers.«arxiv-2610.02489».avoidingCount_pat211_eq_pat112`: Theorem `\label{thm: 121}`.

## Source correspondence & errata

* `Pattern-restricted-parking-functions.tex`:
  Section 4 (`\label{sec: 111-single}`), Theorem `\label{thm: 121}`.
* Source discrepancies: none in this module.
-/

public section

namespace Papers.arxiv_2610_02489

open Combinatorics

/-! ### Theorem `\label{thm: 121}`: `{111, σ}` for `σ ∈ {121, 211, 112}` -/

/-- The number `p_{n,k}` of `{111, σ}`-avoiding parking functions of size `n` with
`mexPref = k`. -/
noncomputable def count121Mex (σ : List ℕ) (n k : ℕ) : ℕ :=
  ((avoidingParkingFunctions n {pat111, σ}).filter fun x ↦ mexPref x = k).card

/-- Definitional unfolding lemma for `count121Mex`. -/
theorem count121Mex_def (σ : List ℕ) (n k : ℕ) :
    count121Mex σ n k =
      ((avoidingParkingFunctions n {pat111, σ}).filter fun x ↦ mexPref x = k).card := by rfl

/-- Reversal symmetry equates `count121Mex pat211 n k` and `count121Mex pat112 n k`. -/
theorem count121Mex_pat211_eq_pat112 (n k : ℕ) :
    count121Mex pat211 n k = count121Mex pat112 n k := by
  rw [count121Mex_def, count121Mex_def, ← reverse_pair pat112 pat211 rfl]
  exact card_avoiding_mexPref_reverse {pat111, pat112}

/-- Reversal symmetry equates `avoidingCount n {pat111, pat211}` and
`avoidingCount n {pat111, pat112}`. -/
theorem avoidingCount_pat211_eq_pat112 (n : ℕ) :
    avoidingCount n {pat111, pat211} = avoidingCount n {pat111, pat112} := by
  rw [← reverse_pair pat112 pat211 rfl]; exact avoidingCount_reverse_set n {pat111, pat112}

/-- For `1 ≤ n`, `avoidingCount n {pat111, σ}` is the sum of `count121Mex σ n k` over
`1 ≤ k ≤ n`. -/
theorem avoidingCount_eq_sum_count121Mex (σ : List ℕ) {n : ℕ} (hn : 1 ≤ n) :
    avoidingCount n {pat111, σ} = ∑ k ∈ Finset.Icc 1 n, count121Mex σ n k := by
  rw [avoidingCount_def]; simp only [count121Mex_def]
  refine Finset.card_eq_sum_card_fiberwise fun x hx ↦ ?_
  simp only [Finset.mem_coe, mem_avoidingParkingFunctions, Finset.mem_Icc] at hx ⊢
  exact ⟨one_le_mexPref_of_isParkingFunction hn hx.1, mexPref_le x⟩

/-- No nonempty parking function has `mexPref x = 0`. -/
theorem count121Mex_zero (σ : List ℕ) {m : ℕ} (hm : 1 ≤ m) : count121Mex σ m 0 = 0 := by
  rw [count121Mex_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x hx _; have := one_le_mexPref_of_isParkingFunction hm
    (mem_avoidingParkingFunctions.mp hx).1; omega

private lemma count121Mex_eq_zero_of_gt (σ : List ℕ) {n k : ℕ} (hk : n < k) :
    count121Mex σ n k = 0 := by
  rw [count121Mex_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x _ _; have := mexPref_le x; omega

private lemma count121Mex_at_zero (σ : List ℕ) (hσ : σ ≠ []) (k : ℕ) :
    count121Mex σ 0 k = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk
    rw [count121Mex_def, Finset.filter_eq_self.mpr fun x _ ↦ by have := mexPref_le x; omega,
      ← avoidingCount_def, avoidingCount_zero _ fun τ hτ ↦ (Set.mem_insert_iff.mp hτ).elim
        (fun h ↦ h ▸ by decide) fun h ↦ (Set.mem_singleton_iff.mp h) ▸ hσ]; simp
  · simp only [hk, ↓reduceIte]; exact count121Mex_eq_zero_of_gt σ (by omega)

/-- Empty parking function count `p_0(111, σ) = 1` for `σ ∈ {pat121, pat211, pat112}`. -/
theorem avoidingCount_zero_pair {σ : List ℕ}
    (hσ : σ ∈ ({pat121, pat211, pat112} : Set (List ℕ))) : avoidingCount 0 {pat111, σ} = 1 :=
  avoidingCount_zero _ fun τ hτ ↦ (Set.mem_insert_iff.mp hτ).elim (fun h ↦ h ▸ by decide)
    fun h ↦ by rw [Set.mem_singleton_iff.mp h]; rcases hσ with rfl | rfl | rfl <;> decide

/-- Base case `(n, k) = (1, 1)` for `σ ∈ {pat121, pat211, pat112}`. -/
theorem count121Mex_one_one {σ : List ℕ}
    (hσ : σ ∈ ({pat121, pat211, pat112} : Set (List ℕ))) : count121Mex σ 1 1 = 1 := by
  have hlen : σ.length = 3 := by rcases hσ with rfl | rfl | rfl <;> rfl
  rw [count121Mex_def, avoidingParkingFunctions_two_patterns_small (by omega) σ hlen,
    Finset.card_eq_one]
  refine ⟨![0], Finset.ext fun x ↦ ?_⟩
  simp only [Finset.mem_filter, mem_parkingFunctions, Finset.mem_singleton]
  exact ⟨fun _ ↦ funext fun i ↦ by fin_cases i; exact Fin.eq_zero _, fun h ↦ h ▸
    ⟨isParkingFunction_iff.mpr fun j ↦ by fin_cases j; decide, (mexPref_eq_iff _ 1).mpr
      ⟨fun _ hj ↦ ⟨0, by simp; omega⟩, fun ⟨i, hi⟩ ↦ by fin_cases i; simp at hi⟩⟩⟩

/-- Diagonal identity `p_{n,n} = n!` for `σ ∈ {pat121, pat211, pat112}` and `n ≥ 2`. -/
theorem count121Mex_self {σ : List ℕ}
    (hσ : σ ∈ ({pat121, pat211, pat112} : Set (List ℕ))) {n : ℕ} (_hn : 2 ≤ n) :
    count121Mex σ n n = n.factorial := by
  have hnodup : ∃ r s : Fin σ.length, r ≠ s ∧ σ[r] = σ[s] := by
    rcases hσ with rfl | rfl | rfl
    exacts [⟨0, 2, by decide, rfl⟩, ⟨1, 2, by decide, rfl⟩, ⟨0, 1, by decide, rfl⟩]
  rw [count121Mex_def]
  conv_rhs => rw [← Fintype.card_fin n, ← Fintype.card_perm, ← Finset.card_univ]
  refine (Finset.card_bij (fun (π : Equiv.Perm (Fin n)) _ ↦ fun i ↦ π i)
    ?_ (fun _ _ _ _ h ↦ Equiv.ext fun i ↦ congrFun h i) ?_).symm
  · intro π _; simp only [Finset.mem_filter, mem_avoidingParkingFunctions]
    have hav : ∀ τ : List ℕ, (∃ r s : Fin τ.length, r ≠ s ∧ τ[r] = τ[s]) →
        AvoidsList (fun i : Fin n ↦ π i) τ := fun τ ⟨r, s, hrs, hτ⟩ ↦ by
      rw [avoidsList_iff_lt_and_eq]; rintro ⟨e, he, _, heq⟩
      exact hrs (he.injective (π.injective ((heq r s).mpr hτ)))
    refine ⟨⟨(isParkingFunction_iff_exists_perm_le _).mpr ⟨π.symm, fun i ↦ by simp⟩,
      fun τ hτ ↦ (Set.mem_insert_iff.mp hτ).elim (fun h ↦ h ▸ hav pat111 ⟨0, 1, by decide, rfl⟩)
        fun h ↦ (Set.mem_singleton_iff.mp h) ▸ hav σ hnodup⟩, (mexPref_eq_iff _ n).mpr
      ⟨fun j hj ↦ ⟨π.symm ⟨j, hj⟩, by simp⟩, fun ⟨i, hi⟩ ↦ by have := (π i).isLt; omega⟩⟩
  · intro x hx; simp only [Finset.mem_filter, mem_avoidingParkingFunctions] at hx
    have hsurj : Function.Surjective x := fun j ↦
      let ⟨i, hi⟩ := ((mexPref_eq_iff x n).mp hx.2).1 j.1 j.isLt; ⟨i, Fin.ext hi⟩
    exact ⟨Equiv.ofBijective x ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩,
      Finset.mem_univ _, rfl⟩

private lemma exists_twoInsert_zero_pos_iff (mode : TwoMode) {m : ℕ} (p : Fin (m + 1))
    (f : Fin m → Fin (m + 2)) (y : Fin m → Fin m) {j : ℕ} (hj : 0 < j) :
    (∃ i : Fin (m + 2), (twoInsert mode p (0 : Fin (m + 2)) (f ∘ y) i).1 = j) ↔
      ∃ t : Fin m, (f (y t)).1 = j := by
  refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun ⟨t, ht⟩ ↦
    ⟨(outerPos mode p).succAbove (p.succAbove t), by rw [twoInsert_apply_rest]; exact ht⟩⟩
  rcases twoInsert_cases mode p i with rfl | rfl | ⟨t, rfl⟩
  exacts [by rw [twoInsert_apply_outer] at hi; simp at hi; omega,
    by rw [twoInsert_apply_inner] at hi; simp at hi; omega,
    ⟨t, by rw [twoInsert_apply_rest] at hi; exact hi⟩]

private lemma card_doubleZero_of_mexPref_one {n : ℕ} {x : Fin n → Fin n} (hn : 2 ≤ n)
    (hpf : IsParkingFunction x) (hav111 : AvoidsList x pat111) (hmex : mexPref x = 1) :
    (Finset.univ.filter fun i : Fin n ↦ x i = ⟨0, by omega⟩).card = 2 := by
  have hm := ((mexPref_eq_iff x 1).mp hmex).2
  have hle2 := (avoids_pat111_iff x).mp hav111 ⟨0, by omega⟩
  have hge2 := le_trans (isParkingFunction_iff.mp hpf ⟨1, hn⟩)
    (Finset.card_le_card (show
        (Finset.univ.filter fun i : Fin n ↦ x i ≤ ⟨1, hn⟩) ⊆
        Finset.univ.filter fun i : Fin n ↦ x i = ⟨0, by omega⟩ from fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, Fin.ext_iff] at hi ⊢
      have : (x i : ℕ) ≠ 1 := fun h ↦ hm ⟨i, h⟩
      omega))
  dsimp at hge2; omega

private lemma count121Mex_one_aux {σ : List ℕ} (hσ : σ = pat121 ∨ σ = pat112)
    {n : ℕ} (hn : 2 ≤ n) :
    count121Mex σ n 1 = (n - 1) * avoidingCount (n - 2) {pat111, σ} := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega,
    count121Mex_def, avoidingCount_def]
  rw [← (Finset.filter_eq_self (s := avoidingParkingFunctions m {pat111, σ})
    (p := fun _ ↦ True)).mpr fun _ _ ↦ trivial]
  let mode : TwoMode := if σ = pat121 then .adj else .last
  refine card_bij_twoInsert mode 0 (skipTwo 0) (strictMono_skipTwo 0 m) (fun x ↦ mexPref x = 1)
    (fun _ ↦ True) (fun _ _ _ ↦ ne_of_gt (skipTwo_pos 0 _))
    (fun p y hy_av _ ↦ avoids_min_twoInsert hσ p 0 (skipTwo 0 ∘ y) (fun t ↦ skipTwo_pos 0 (y t))
      ((avoidsList_comp_strictMono_left (strictMono_skipTwo 0 m) σ).mpr hy_av))
    (fun p y hpf _ ↦ ⟨isPF_twoInsert_skipTwo mode p 0 hpf, (mexPref_eq_iff _ 1).mpr
      ⟨fun j hj ↦ ⟨outerPos mode p, by rw [show j = 0 by omega, twoInsert_apply_outer]; rfl⟩,
        fun h ↦ let ⟨t, ht⟩ := (exists_twoInsert_zero_pos_iff mode p (skipTwo 0) y
          (by omega)).mp h; skipTwo_ne_succ 0 (y t) ht⟩⟩)
    (fun x hx hmex ↦ ?_)
  have hx_mem := mem_avoidingParkingFunctions.mp hx; have hm := (mexPref_eq_iff x 1).mp hmex
  have hcard := card_doubleZero_of_mexPref_one (by omega) hx_mem.1
    (hx_mem.2 pat111 (Set.mem_insert _ _)) hmex
  obtain ⟨p, hx1, hx2, hgt⟩ :=
    extract_two_pos_min hσ (hx_mem.2 σ (Set.mem_insert_of_mem _ rfl)) hcard
  have hgt2 : ∀ t : Fin m, 2 ≤ (x ((outerPos mode p).succAbove (p.succAbove t)) : ℕ) := fun t ↦ by
    have h1 := Fin.lt_def.mp (hgt t)
    have h2 : (x ((outerPos mode p).succAbove (p.succAbove t)) : ℕ) ≠ 1 := fun h ↦ hm.2 ⟨_, h⟩
    dsimp only [mode, Fin.val_zero] at h1 h2 ⊢; omega
  let y : Fin m → Fin m := fun t ↦
    ⟨(x ((outerPos mode p).succAbove (p.succAbove t))).1 - 2, by have := hgt2 t; omega⟩
  have hy_comp : skipTwo 0 ∘ y = x ∘ ((outerPos mode p).succAbove ∘ p.succAbove) := by
    funext t; have := hgt2 t; apply Fin.ext
    simp only [Function.comp_apply, val_skipTwo, Nat.not_lt_zero, ↓reduceIte]
    dsimp only [y]; omega
  exact ⟨p, hx1, hx2, y, hy_comp, isPF_of_twoInsert_skipTwo mode p 0 hx_mem.1 hcard
    (fun s hs ↦ hm.1 s hs) (Nat.zero_le m)
    (hy_comp ▸ eq_twoInsert_of mode p 0 x hx1 hx2), trivial⟩

/-- Identity `p_{n,1} = (n - 1) p_{n-2}(111, σ)` for `σ ∈ {pat121, pat211, pat112}` and
`n ≥ 2`. -/
theorem count121Mex_one {σ : List ℕ}
    (hσ : σ ∈ ({pat121, pat211, pat112} : Set (List ℕ))) {n : ℕ} (hn : 2 ≤ n) :
    count121Mex σ n 1 = (n - 1) * avoidingCount (n - 2) {pat111, σ} := by
  rcases hσ with rfl | rfl | rfl
  · exact count121Mex_one_aux (Or.inl rfl) hn
  · rw [count121Mex_pat211_eq_pat112, avoidingCount_pat211_eq_pat112]
    exact count121Mex_one_aux (Or.inr rfl) hn
  · exact count121Mex_one_aux (Or.inr rfl) hn

private lemma card_singleZero_mexPref {σ : List ℕ} (hσ : σ = pat121 ∨ σ = pat112)
    {n r : ℕ} (hn : 2 ≤ n) (hr1 : 1 ≤ r) (hrn : r < n) :
    ((avoidingParkingFunctions n {pat111, σ}).filter fun x ↦
        mexPref x = r ∧ (Finset.univ.filter fun i : Fin n ↦ x i = ⟨0, by omega⟩).card = 1).card =
      n * count121Mex σ (n - 1) (r - 1) := by
  by_cases hr : r = 1
  · subst hr; simp only [Nat.sub_self, count121Mex_zero σ (by omega : 1 ≤ n - 1), mul_zero,
      Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro x hx ⟨hmex, _⟩; rw [mem_avoidingParkingFunctions] at hx
    have := card_doubleZero_of_mexPref_one hn hx.1 (hx.2 pat111 (Set.mem_insert _ _)) hmex; omega
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
    simp only [Nat.add_sub_cancel, count121Mex_def]
    refine card_bij_insertAt (0 : Fin (m + 1)) Fin.succ Fin.strictMono_succ
      (fun x ↦ mexPref x = r ∧
        (Finset.univ.filter fun i : Fin (m + 1) ↦ x i = ⟨0, by omega⟩).card = 1)
      (fun y ↦ mexPref y = r - 1) (fun _ _ t ↦ Fin.succ_ne_zero _)
      (fun p y hy_av _ ↦ avoids_insertAt_succ hσ p hy_av)
      (fun p y hpf hmex ↦ ?_) (fun x hx ⟨hmex, hcard⟩ ↦ ?_)
    · refine ⟨isPF_insertAt_succ p hpf, (mexPref_eq_iff _ r).mpr ⟨fun j hj ↦ ?_, ?_⟩, ?_⟩
      · by_cases hj0 : j = 0; · subst hj0; exact ⟨p, by simp⟩
        obtain ⟨t, ht⟩ := ((mexPref_eq_iff y (r - 1)).mp hmex).1 (j - 1) (by omega)
        exact ⟨p.succAbove t, by simp; omega⟩
      · rintro ⟨i, hi⟩; by_cases hip : i = p; · subst hip; simp at hi; omega
        obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq hip; rw [insertAt_apply_succAbove] at hi
        exact ((mexPref_eq_iff y (r - 1)).mp hmex).2 ⟨t, by simp at hi; omega⟩
      · have hc := card_filter_insertAt p 0 (Fin.succ ∘ y) (fun v ↦ v = ⟨0, by omega⟩)
        have h0 : (Finset.univ.filter fun t : Fin m ↦ (Fin.succ ∘ y) t = ⟨0, by omega⟩) = ∅ :=
          Finset.filter_eq_empty_iff.mpr fun t _ h ↦
            Fin.succ_ne_zero (y t) (Fin.ext (Fin.ext_iff.mp h))
        rwa [h0, Finset.card_empty, add_zero, ite_eq_left_iff.mpr fun h ↦
          absurd (Fin.ext rfl : (0 : Fin (m + 1)) = ⟨0, _⟩) h] at hc
    · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hcard
      have hxp : x p = 0 := Fin.ext (Fin.ext_iff.mp (Finset.mem_filter.mp
        ((Finset.ext_iff.mp hp p).mpr (Finset.mem_singleton.mpr rfl))).2)
      have hne0 : ∀ t : Fin m, x (p.succAbove t) ≠ 0 := fun t ht ↦ Fin.succAbove_ne p t
        (Finset.mem_singleton.mp (hp ▸ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Fin.ext (Fin.ext_iff.mp ht)⟩))
      let y : Fin m → Fin m := fun t ↦ (x (p.succAbove t)).pred (hne0 t)
      have hm := (mexPref_eq_iff x r).mp hmex
      refine ⟨p, hxp, y, funext fun t ↦ by simp [y, Fin.succ_pred],
        isPF_of_insertAt_succ p (mem_avoidingParkingFunctions.mp hx).1 hxp hne0,
        (mexPref_eq_iff y (r - 1)).mpr ⟨fun j hj ↦ ?_, fun ⟨t, ht⟩ ↦ ?_⟩⟩
      · obtain ⟨i, hi⟩ := hm.1 (j + 1) (by omega)
        obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq
          (show i ≠ p from fun h ↦ by rw [h, hxp] at hi; simp at hi)
        exact ⟨t, by simp [y, hi]⟩
      · apply hm.2 ⟨p.succAbove t, ?_⟩
        have h1 := congrArg Fin.val (Fin.succ_pred (x (p.succAbove t)) (hne0 t))
        simp only [Fin.val_succ] at h1; dsimp only [y] at ht ⊢; omega

private lemma card_doubleZero_swap_eq {σ : List ℕ} {n k : ℕ}
    (hn : 3 ≤ n) (hk1 : 1 < k) (hkn : k < n) :
    ((avoidingParkingFunctions n {pat111, σ}).filter fun x ↦
        mexPref x = k ∧ (Finset.univ.filter fun i : Fin n ↦ x i = ⟨0, by omega⟩).card = 2).card =
      ((avoidingParkingFunctions n {pat111, σ}).filter fun x ↦ mexPref x = k - 1 ∧
        (Finset.univ.filter fun i : Fin n ↦ x i = ⟨0, by omega⟩).card = 2 ∧
        ∃ i : Fin n, (x i : ℕ) = k).card := by
  refine card_swapVal_up_eq {pat111, σ} hkn (by omega : k - 1 + 1 = k) _ _ ?_ ?_
  · rintro x _ ⟨hmex, hcard⟩; have hm := (mexPref_eq_iff x k).mp hmex
    have hle_cnt := card_le_of_mex_and_doubleZero (r := k - 2) (by omega)
      (fun m hm_lt ↦ hm.1 m (by omega)) hcard
    have hle_sub := Finset.card_le_card (show
        (Finset.univ.filter fun i : Fin n ↦ x i ≤ ⟨k - 2, by omega⟩) ⊆
        Finset.univ.filter fun i : Fin n ↦ (x i : ℕ) < k - 1 from fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def] at hi ⊢; omega)
    refine ⟨fun i hi ↦ hm.2 ⟨i, hi⟩, by omega, (mexPref_eq_iff _ (k - 1)).mpr
      ⟨fun j hj ↦ let ⟨i, hi⟩ := hm.1 j (by omega)
        ⟨i, by simp only [val_ite_mk]; split_ifs <;> omega⟩,
      fun ⟨i, hi⟩ ↦ by simp only [val_ite_mk] at hi; split_ifs at hi <;> omega⟩,
      ?_, let ⟨i0, hi0⟩ := hm.1 (k - 1) (by omega); ⟨i0, by simp [hi0]⟩⟩
    convert hcard using 2; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.ext_iff, val_ite_mk]; split_ifs <;> omega
  · rintro y _ ⟨hmex, hcard, ⟨i_k, hi_k⟩⟩; have hm := (mexPref_eq_iff y (k - 1)).mp hmex
    refine ⟨fun i hi ↦ hm.2 ⟨i, hi⟩, (mexPref_eq_iff _ k).mpr ⟨fun j hj ↦ ?_, fun ⟨i, hi⟩ ↦ by
      simp only [val_ite_mk] at hi; split_ifs at hi <;> omega⟩, ?_⟩
    · by_cases hjk : j = k - 1; · subst hjk; exact ⟨i_k, by simp [hi_k]⟩
      obtain ⟨i, hi⟩ := hm.1 j (by omega)
      exact ⟨i, by simp only [val_ite_mk]; split_ifs <;> omega⟩
    · convert hcard using 2; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.ext_iff, val_ite_mk]; split_ifs <;> omega

private lemma card_doubleZero_noNext_eq {σ : List ℕ} (hσ : σ = pat121 ∨ σ = pat112)
    {n k : ℕ} (hn : 3 ≤ n) (hk1 : 1 < k) (hkn : k < n) :
    ((avoidingParkingFunctions n {pat111, σ}).filter fun x ↦ mexPref x = k - 1 ∧
        (Finset.univ.filter fun i : Fin n ↦ x i = ⟨0, by omega⟩).card = 2 ∧
        ¬ ∃ i : Fin n, (x i : ℕ) = k).card =
      (n - 1) * count121Mex σ (n - 2) (k - 2) := by
  by_cases hk2 : k = 2
  · subst hk2; rw [count121Mex_zero σ (by omega), mul_zero, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    rintro x hx ⟨hmex, hcard, hno⟩; rw [mem_avoidingParkingFunctions] at hx
    have hm := ((mexPref_eq_iff x 1).mp hmex).2
    have hle := le_trans (isParkingFunction_iff.mp hx.1 ⟨2, hn⟩)
      (Finset.card_le_card (show
          (Finset.univ.filter fun i : Fin n ↦ x i ≤ ⟨2, hn⟩) ⊆
          Finset.univ.filter fun i : Fin n ↦ x i = ⟨0, by omega⟩ from fun i hi ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, Fin.ext_iff] at hi ⊢
        have : (x i : ℕ) ≠ 1 := fun h ↦ hm ⟨i, h⟩
        have : (x i : ℕ) ≠ 2 := fun h ↦ hno ⟨i, h⟩
        omega))
    dsimp at hle; omega
  · have hk3 : 3 ≤ k := by omega
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ n)
    simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, count121Mex_def]
    let mode : TwoMode := if σ = pat121 then .adj else .last
    refine card_bij_twoInsert mode 0 (skipTwo (k - 2)) (strictMono_skipTwo (k - 2) m)
      (fun x ↦ mexPref x = k - 1 ∧ (Finset.univ.filter fun i : Fin (m + 2) ↦ x i = 0).card = 2 ∧
        ¬ ∃ i : Fin (m + 2), (x i : ℕ) = k)
      (fun y ↦ mexPref y = k - 2) (fun _ _ _ ↦ ne_of_gt (skipTwo_pos (k - 2) _))
      (fun p y hy_av _ ↦ avoids_min_twoInsert hσ p 0 (skipTwo (k - 2) ∘ y)
        (fun t ↦ skipTwo_pos (k - 2) (y t))
        ((avoidsList_comp_strictMono_left (strictMono_skipTwo (k - 2) m) σ).mpr hy_av))
      (fun p y hpf hmex ↦ ?_) (fun x hx ⟨hmex, hcard, hno_k⟩ ↦ ?_)
    · have hm := (mexPref_eq_iff y (k - 2)).mp hmex
      refine ⟨isPF_twoInsert_skipTwo mode p (k - 2) hpf, (mexPref_eq_iff _ (k - 1)).mpr
        ⟨fun j hj ↦ ?_, ?_⟩, card_zero_twoInsert_skipTwo mode p (k - 2) y, ?_⟩
      · by_cases hj0 : j = 0
        · subst hj0; exact ⟨outerPos mode p, by rw [twoInsert_apply_outer]; rfl⟩
        obtain ⟨t, ht⟩ := hm.1 (j - 1) (by omega)
        rw [exists_twoInsert_zero_pos_iff mode p (skipTwo (k - 2)) y (by omega)]
        exact ⟨t, by simp only [val_skipTwo]; split_ifs <;> omega⟩
      · rw [exists_twoInsert_zero_pos_iff mode p (skipTwo (k - 2)) y (by omega)]
        rintro ⟨t, ht⟩; exact skipTwo_ne_succ (k - 2) (y t) (by omega)
      · rw [exists_twoInsert_zero_pos_iff mode p (skipTwo (k - 2)) y (by omega)]
        rintro ⟨t, ht⟩; simp only [val_skipTwo] at ht; split_ifs at ht
        exacts [by omega, hm.2 ⟨t, by omega⟩]
    · have hx_mem := mem_avoidingParkingFunctions.mp hx
      have hm := (mexPref_eq_iff x (k - 1)).mp hmex
      obtain ⟨p, hx1, hx2, hgt⟩ :=
        extract_two_pos_min hσ (hx_mem.2 σ (Set.mem_insert_of_mem _ rfl)) hcard
      have hrest : ∀ t : Fin m, (x ((outerPos mode p).succAbove (p.succAbove t)) : ℕ) ≠ 0 ∧
          (x ((outerPos mode p).succAbove (p.succAbove t)) : ℕ) ≠ k - 1 ∧
          (x ((outerPos mode p).succAbove (p.succAbove t)) : ℕ) ≠ k := fun t ↦
        ⟨Nat.ne_of_gt (Fin.lt_def.mp (hgt t)), fun h ↦ hm.2 ⟨_, h⟩, fun h ↦ hno_k ⟨_, h⟩⟩
      let y : Fin m → Fin m := fun t ↦
        let w := x ((outerPos mode p).succAbove (p.succAbove t))
        if hw : w.1 ≤ k - 2 then ⟨w.1 - 1, by omega⟩
        else ⟨w.1 - 2, by have := hrest t; have := w.isLt; omega⟩
      have hy_shift : skipTwo (k - 2) ∘ y = x ∘ ((outerPos mode p).succAbove ∘ p.succAbove) := by
        funext t; have hr := hrest t; apply Fin.ext
        simp only [Function.comp_apply, val_skipTwo, y]; split_ifs <;> dsimp only at * <;> omega
      refine ⟨p, hx1, hx2, y, hy_shift, isPF_of_twoInsert_skipTwo mode p (k - 2) hx_mem.1 hcard
        (fun s hs ↦ hm.1 s (by omega)) (by omega)
        (hy_shift ▸ eq_twoInsert_of mode p 0 x hx1 hx2), (mexPref_eq_iff y (k - 2)).mpr
          ⟨fun j hj ↦ ?_, fun ⟨t, ht⟩ ↦ ?_⟩⟩
      · obtain ⟨i, hi⟩ := hm.1 (j + 1) (by omega)
        obtain ⟨t, ht⟩ := exists_twoInsert_rest_of_ne mode p hx1 hx2 (i := i)
          (fun h ↦ by rw [h] at hi; simp only [Fin.val_zero] at hi; omega)
        have hxt : (x ((outerPos mode p).succAbove (p.succAbove t)) : ℕ) = j + 1 := ht ▸ hi
        exact ⟨t, by dsimp only [y]; split_ifs <;> dsimp only <;> omega⟩
      · have hr := hrest t; dsimp only [y] at ht; split_ifs at ht <;> dsimp only at ht <;> omega

private lemma count121Mex_split_twoZeros {σ : List ℕ} (hσ : σ = pat121 ∨ σ = pat112)
    {n r : ℕ} (hn : 2 ≤ n) (hr1 : 1 ≤ r) (hrn : r < n) :
    count121Mex σ n r = n * count121Mex σ (n - 1) (r - 1) +
      ((avoidingParkingFunctions n {pat111, σ}).filter fun x ↦ mexPref x = r ∧
        (Finset.univ.filter fun i : Fin n ↦ x i = ⟨0, by omega⟩).card = 2).card := by
  have hsplit := card_split_one_two
    ((avoidingParkingFunctions n {pat111, σ}).filter fun x ↦ mexPref x = r) ⟨0, by omega⟩
    fun x hx ↦ by
      simp only [Finset.mem_filter, mem_avoidingParkingFunctions] at hx
      obtain ⟨i0, hi0⟩ := ((mexPref_eq_iff x r).mp hx.2).1 0 (by omega)
      exact ⟨Finset.card_pos.mpr ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext hi0⟩⟩,
        (avoids_pat111_iff x).mp (hx.1.2 pat111 (Set.mem_insert _ _)) ⟨0, by omega⟩⟩
  simp only [Finset.filter_filter, ← count121Mex_def] at hsplit
  rw [hsplit, card_singleZero_mexPref hσ hn hr1 hrn]

private lemma count121Mex_rec_nat_aux {σ : List ℕ} (hσ : σ = pat121 ∨ σ = pat112)
    {n k : ℕ} (hn : 2 ≤ n) (hk1 : 1 < k) (hkn : k < n) :
    count121Mex σ n k + n * count121Mex σ (n - 1) (k - 2) +
        (n - 1) * count121Mex σ (n - 2) (k - 2) =
      n * count121Mex σ (n - 1) (k - 1) + count121Mex σ n (k - 1) := by
  have hn3 : 3 ≤ n := by omega
  have hk_split := count121Mex_split_twoZeros hσ hn (by omega : 1 ≤ k) hkn
  have hk1_split := count121Mex_split_twoZeros hσ hn (by omega : 1 ≤ k - 1) (by omega)
  rw [show k - 1 - 1 = k - 2 by omega] at hk1_split
  have hY_split := (Finset.card_filter_add_card_filter_not
    (s := (avoidingParkingFunctions n {pat111, σ}).filter fun x ↦
      mexPref x = k - 1 ∧ (Finset.univ.filter fun i : Fin n ↦ x i = ⟨0, by omega⟩).card = 2)
    (p := fun x ↦ ∃ i : Fin n, (x i : ℕ) = k)).symm
  simp only [Finset.filter_filter, and_assoc] at hY_split
  rw [hk_split, hk1_split, hY_split, card_doubleZero_swap_eq hn3 hk1 hkn,
    card_doubleZero_noNext_eq hσ hn3 hk1 hkn]; omega

/-- Natural-number recurrence for `count121Mex σ n k` when `2 ≤ n`, `1 < k < n`, and
`σ ∈ {pat121, pat211, pat112}`. -/
theorem count121Mex_rec_nat {σ : List ℕ}
    (hσ : σ ∈ ({pat121, pat211, pat112} : Set (List ℕ))) {n k : ℕ}
    (hn : 2 ≤ n) (hk1 : 1 < k) (hkn : k < n) :
    count121Mex σ n k + n * count121Mex σ (n - 1) (k - 2) +
        (n - 1) * count121Mex σ (n - 2) (k - 2) =
      n * count121Mex σ (n - 1) (k - 1) + count121Mex σ n (k - 1) := by
  rcases hσ with rfl | rfl | rfl
  · exact count121Mex_rec_nat_aux (Or.inl rfl) hn hk1 hkn
  · simp only [count121Mex_pat211_eq_pat112]
    exact count121Mex_rec_nat_aux (Or.inr rfl) hn hk1 hkn
  · exact count121Mex_rec_nat_aux (Or.inr rfl) hn hk1 hkn

/-- Integer recurrence for `count121Mex σ n k` when `2 ≤ n`, `1 < k < n`, and
`σ ∈ {pat121, pat211, pat112}`. -/
theorem count121Mex_rec_int {σ : List ℕ}
    (hσ : σ ∈ ({pat121, pat211, pat112} : Set (List ℕ))) {n k : ℕ}
    (hn : 2 ≤ n) (hk1 : 1 < k) (hkn : k < n) :
    (count121Mex σ n k : ℤ) =
      n * count121Mex σ (n - 1) (k - 1) + count121Mex σ n (k - 1) -
        n * count121Mex σ (n - 1) (k - 2) - (n - 1) * count121Mex σ (n - 2) (k - 2) := by
  have hz : (count121Mex σ n k : ℤ) + (n : ℤ) * count121Mex σ (n - 1) (k - 2) +
      ((n - 1 : ℕ) : ℤ) * count121Mex σ (n - 2) (k - 2) =
      (n : ℤ) * count121Mex σ (n - 1) (k - 1) + count121Mex σ n (k - 1) := by
    exact_mod_cast count121Mex_rec_nat hσ hn hk1 hkn
  rw [Int.ofNat_sub (by omega), Int.ofNat_one] at hz; omega

private lemma pair_121_112 (m : ℕ) :
    (∀ r : ℕ, count121Mex pat121 m r = count121Mex pat112 m r) ∧
      avoidingCount m {pat111, pat121} = avoidingCount m {pat111, pat112} := by
  induction m using Nat.strong_induction_on with | ind m ih =>
    have hcounts : ∀ r : ℕ, count121Mex pat121 m r = count121Mex pat112 m r := by
      intro r; induction r using Nat.strong_induction_on with | ind r ihr =>
        cases m with
        | zero => rw [count121Mex_at_zero pat121 (by decide),
            count121Mex_at_zero pat112 (by decide)]
        | succ m' =>
          by_cases hr0 : r = 0
          · subst hr0; rw [count121Mex_zero pat121 (by omega), count121Mex_zero pat112 (by omega)]
          · by_cases hgt : m' + 1 < r
            · rw [count121Mex_eq_zero_of_gt pat121 hgt, count121Mex_eq_zero_of_gt pat112 hgt]
            · rcases m' with _ | m
              · rw [show r = 1 by omega, count121Mex_one_one (by simp),
                  count121Mex_one_one (by simp)]
              · set n := m + 2
                rcases lt_or_eq_of_le (by omega : 1 ≤ r) with hr1 | hr1
                · rcases lt_or_eq_of_le (by omega : r ≤ n) with hrn | rfl
                  · have h1 := count121Mex_rec_nat (σ := pat121) (by simp) (by omega) hr1 hrn
                    have h2 := count121Mex_rec_nat (σ := pat112) (by simp) (by omega) hr1 hrn
                    rw [ihr (r - 1) (by omega), (ih (n - 1) (by omega)).1 (r - 1),
                      (ih (n - 1) (by omega)).1 (r - 2), (ih (n - 2) (by omega)).1 (r - 2)] at h1
                    omega
                  · rw [count121Mex_self (by simp) (by omega),
                      count121Mex_self (by simp) (by omega)]
                · rw [← hr1, count121Mex_one (by simp) (by omega),
                    count121Mex_one (by simp) (by omega), (ih (n - 2) (by omega)).2]
    refine ⟨hcounts, ?_⟩
    cases m with
    | zero => rw [avoidingCount_zero_pair (by simp), avoidingCount_zero_pair (by simp)]
    | succ k =>
      rw [avoidingCount_eq_sum_count121Mex pat121 (by omega),
        avoidingCount_eq_sum_count121Mex pat112 (by omega)]
      exact Finset.sum_congr rfl fun r _ ↦ hcounts r

/-- Equality of `mexPref`-refined counts `count121Mex pat121 n k = count121Mex pat112 n k`. -/
theorem count121Mex_pat121_eq_pat112 (n k : ℕ) :
    count121Mex pat121 n k = count121Mex pat112 n k := (pair_121_112 n).1 k

/-- Wilf-equivalence `p_n(111, 121) = p_n(111, 112)`. -/
theorem avoidingCount_pat121_eq_pat112 (n : ℕ) :
    avoidingCount n {pat111, pat121} = avoidingCount n {pat111, pat112} := (pair_121_112 n).2

/-- Wilf-equivalence `p_n(111, 121) = p_n(111, 211)`. -/
theorem avoidingCount_pat121_eq_pat211 (n : ℕ) :
    avoidingCount n {pat111, pat121} = avoidingCount n {pat111, pat211} :=
  (avoidingCount_pat121_eq_pat112 n).trans (avoidingCount_pat211_eq_pat112 n).symm

end Papers.arxiv_2610_02489
