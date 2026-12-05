module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aurora Hiveley, "Repetition in Permutation
   Wordle", arXiv:2601.05971, https://arxiv.org/abs/2601.05971, DOI:
   https://doi.org/10.47443/dml.2026.112. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_05971.Defs

import Mathlib.Tactic

/-!
# Cyclic-Shift Strategies and Offending Permutations for CSL and CSR

This module formalizes the core cyclic-shift results from *Repetition in Permutation Wordle*
(arXiv:2601.05971):

* `csRight_not_isOffending`, `csRight_guessSeq_eq_self`, `csLeft_not_isOffending`, and
  `csLeft_guessSeq_eq_self`: neither rightward nor leftward cyclic shift ever repeats an incorrect
  entry, and both solve any secret permutation of length `n` within `n` guesses.
* `exSec2Strategy`, `exSec2Secret`, `exSec2_isOffending`: the explicit length-`5` example from
  Section 2 where entry `0` (1-based entry `1`) repeats at position `0` on the third guess.
* `offendingCsL`, `offendingCsL_mem_derangements`, `isOffending_of_csL_top`, `csL_isOffending`:
  construction and verification of offending permutations for right-inductive strategies whose
  top component is `(finRotate n)⁻¹` when `4 ≤ n`.
* `offendingCsR`, `offendingCsR_mem_derangements`, `isOffending_of_csR_top`, `csR_isOffending`:
  construction and verification of offending permutations for left-inductive strategies whose
  top component is `finRotate n` when `4 ≤ n`.
* `strategy_eq_csRight_or_csLeft_of_le_three`: every strategy of length `n ≤ 3` coincides with
  either `csRight n` or `csLeft n`.
-/

@[expose] public section

namespace Papers.arxiv_2601_05971

open Equiv Equiv.Perm Finset

section CyclicShiftNoDupes

private theorem csRight_track_eq {n : ℕ} (ω : Equiv.Perm (Fin n)) (v : Fin n) {t : ℕ}
    (ht : (guessSeq (csRight n) ω t).symm v = ω.symm v) :
    (guessSeq (csRight n) ω (t + 1)).symm v = ω.symm v := by
  have h1 : guessSeq (csRight n) ω t (ω.symm v) = ω (ω.symm v) := by
    nth_rw 1 [← ht]
    rw [apply_symm_apply, apply_symm_apply]
  have h2 := guessSeq_apply_of_eq (csRight n) ω (Nat.le_succ t) h1
  rw [apply_symm_apply] at h2
  exact (Equiv.symm_apply_eq _).mpr h2.symm

private theorem csRight_track_step_lt {n : ℕ} (ω : Equiv.Perm (Fin n)) (v : Fin n) {t : ℕ}
    (ht : (guessSeq (csRight n) ω t).symm v ≠ ω.symm v) :
    (ω.symm v - (guessSeq (csRight n) ω (t + 1)).symm v).val <
      (ω.symm v - (guessSeq (csRight n) ω t).symm v).val := by
  let γ := guessSeq (csRight n) ω t
  let p := γ.symm v
  let q := ω.symm v
  let s := incorrectPositions γ ω
  have hp_mem : p ∈ s := by
    rw [mem_incorrectPositions]
    intro hpeq
    apply ht
    have hv : ω p = v := by rw [← hpeq, apply_symm_apply]
    exact ((Equiv.symm_apply_eq ω).mpr hv.symm).symm
  have hq_mem : q ∈ s := by
    rw [mem_incorrectPositions]
    intro hqeq
    apply ht
    have hv : γ q = v := by rw [hqeq, apply_symm_apply]
    exact (Equiv.symm_apply_eq γ).mpr hv.symm
  have hstep : stepPerm (csRight n) ω γ = subsetPermLift s (finRotate s.card) := by
    rw [stepPerm_def, csRight_component]
  have hp_next : (guessSeq (csRight n) ω (t + 1)).symm v = nextInFinset s ⟨p, hp_mem⟩ p := by
    have hact : guessSeq (csRight n) ω (t + 1) (stepPerm (csRight n) ω γ p) = v := by
      rw [guessSeq_succ, stepGuess_apply_stepPerm]
      exact apply_symm_apply γ v
    have hp_eq : (guessSeq (csRight n) ω (t + 1)).symm v = stepPerm (csRight n) ω γ p :=
      (Equiv.symm_apply_eq (guessSeq (csRight n) ω (t + 1))).mpr hact.symm
    rw [hp_eq, hstep, subsetPermLift_finRotate_apply_mem hp_mem]
  rw [hp_next]
  exact sub_nextInFinset_val_lt ⟨p, hp_mem⟩ hq_mem ht

private theorem csRight_track_bound {n : ℕ} (ω : Equiv.Perm (Fin n)) (v : Fin n) (t : ℕ) :
    (guessSeq (csRight n) ω t).symm v = ω.symm v ∨
      (ω.symm v - (guessSeq (csRight n) ω t).symm v).val + t < n := by
  induction t with
  | zero => exact Or.inr (by simp)
  | succ t ih =>
    rcases ih with ht | ht
    · exact Or.inl (csRight_track_eq ω v ht)
    · by_cases hpt : (guessSeq (csRight n) ω t).symm v = ω.symm v
      · exact Or.inl (csRight_track_eq ω v hpt)
      · have hlt := csRight_track_step_lt ω v hpt
        exact Or.inr (by omega)

private theorem csRight_track_add_lt {n : ℕ} (ω : Equiv.Perm (Fin n)) (v : Fin n) (s k : ℕ)
    (hs : (guessSeq (csRight n) ω s).symm v ≠ ω.symm v) :
    (guessSeq (csRight n) ω (s + k + 1)).symm v = ω.symm v ∨
      (ω.symm v - (guessSeq (csRight n) ω (s + k + 1)).symm v).val <
        (ω.symm v - (guessSeq (csRight n) ω s).symm v).val := by
  induction k with
  | zero => exact Or.inr (csRight_track_step_lt ω v hs)
  | succ k ih =>
    rcases ih with hq | hlt
    · exact Or.inl (csRight_track_eq ω v hq)
    · by_cases hcur : (guessSeq (csRight n) ω (s + k + 1)).symm v = ω.symm v
      · exact Or.inl (csRight_track_eq ω v hcur)
      · exact Or.inr ((csRight_track_step_lt ω v hcur).trans hlt)

/-- Rightward cyclic shift never duplicates an incorrect entry in the same position. -/
theorem csRight_not_isOffending (n : ℕ) (ω : Equiv.Perm (Fin n)) :
    ¬ IsOffending (csRight n) ω := by
  rw [isOffending_def]
  rintro ⟨s, t, hst, i, hne, heq⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hst
  let v := guessSeq (csRight n) ω s i
  have hps : (guessSeq (csRight n) ω s).symm v = i := symm_apply_apply _ i
  have hpt : (guessSeq (csRight n) ω (s + k + 1)).symm v = i := by
    dsimp [v]
    rw [heq]
    exact symm_apply_apply _ i
  have hsq : (guessSeq (csRight n) ω s).symm v ≠ ω.symm v := by
    intro h
    apply hne
    rw [hps] at h
    have hvi : ω i = v := by rw [h, apply_symm_apply]
    exact hvi.symm
  rcases csRight_track_add_lt ω v s k hsq with hq | hlt
  · apply hsq
    rw [hps, ← hpt, hq]
  · rw [hps, hpt] at hlt
    exact Nat.lt_irrefl _ hlt

/-- Rightward cyclic shift guesses any secret permutation of length `n` within `n` steps. -/
theorem csRight_guessSeq_eq_self (n : ℕ) (ω : Equiv.Perm (Fin n)) :
    guessSeq (csRight n) ω n = ω := by
  have hsymm : (guessSeq (csRight n) ω n).symm = ω.symm := by
    apply Equiv.Perm.ext
    intro v
    rcases csRight_track_bound ω v n with h | h
    · exact h
    · exact absurd h (by omega)
  exact inv_inj.mp hsymm

/-- Leftward cyclic shift never duplicates an incorrect entry in the same position. -/
theorem csLeft_not_isOffending (n : ℕ) (ω : Equiv.Perm (Fin n)) :
    ¬ IsOffending (csLeft n) ω := by
  let ω' : Equiv.Perm (Fin n) := Fin.revPerm * ω * Fin.revPerm
  have hrr : (Fin.revPerm : Equiv.Perm (Fin n)) * Fin.revPerm = 1 := by
    apply Equiv.Perm.ext; intro x; simp
  have hω : Fin.revPerm * ω' * Fin.revPerm = ω := by
    dsimp [ω']
    simp only [mul_assoc, hrr, mul_one]
    rw [← mul_assoc, hrr, one_mul]
  rw [← Strategy.revConj_csRight, ← hω, isOffending_revConj_iff]
  exact csRight_not_isOffending n ω'

/-- Leftward cyclic shift guesses any secret permutation of length `n` within `n` steps. -/
theorem csLeft_guessSeq_eq_self (n : ℕ) (ω : Equiv.Perm (Fin n)) :
    guessSeq (csLeft n) ω n = ω := by
  let ω' : Equiv.Perm (Fin n) := Fin.revPerm * ω * Fin.revPerm
  have hrr : (Fin.revPerm : Equiv.Perm (Fin n)) * Fin.revPerm = 1 := by
    apply Equiv.Perm.ext; intro x; simp
  have hω : Fin.revPerm * ω' * Fin.revPerm = ω := by
    dsimp [ω']
    simp only [mul_assoc, hrr, mul_one]
    rw [← mul_assoc, hrr, one_mul]
  rw [← Strategy.revConj_csRight, ← hω, guessSeq_revConj, csRight_guessSeq_eq_self n ω', hω]

end CyclicShiftNoDupes

section Section2Example

/-- The length-`5` strategy from Section 2 (`[[1], [2, 1], [2, 3, 1], [2, 1, 4, 3],
[3, 4, 5, 2, 1]]` in 1-based indexing). -/
def exSec2Strategy : Strategy 5 where
  component k _ :=
    match k with
    | 0 => 1
    | 1 => 1
    | 2 => finRotate 2
    | 3 => finRotate 3
    | 4 => ⟨![1, 0, 3, 2], ![1, 0, 3, 2],
        fun x ↦ by fin_cases x <;> rfl, fun x ↦ by fin_cases x <;> rfl⟩
    | 5 => ⟨![2, 3, 4, 1, 0], ![4, 3, 0, 1, 2],
        fun x ↦ by fin_cases x <;> rfl, fun x ↦ by fin_cases x <;> rfl⟩
    | _ + 6 => 1
  component_mem_derangements k hk2 hk := by
    rcases (by omega : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) with rfl | rfl | rfl | rfl
    · exact finRotate_mem_derangements (by omega)
    · exact finRotate_mem_derangements (by omega)
    · dsimp only; exact fun x ↦ by fin_cases x <;> decide
    · dsimp only; exact fun x ↦ by fin_cases x <;> decide

/-- The secret permutation `[3, 0, 4, 1, 2]` (1-based `[4, 1, 5, 2, 3]`) from Section 2. -/
def exSec2Secret : Equiv.Perm (Fin 5) :=
  ⟨![3, 0, 4, 1, 2], ![1, 3, 4, 0, 2],
    fun x ↦ by fin_cases x <;> rfl, fun x ↦ by fin_cases x <;> rfl⟩

/-- In the Section 2 example, `exSec2Secret` is an offending permutation for `exSec2Strategy`,
repeating entry `0` at position `0` between guesses `0` and `2`. -/
theorem exSec2_isOffending : IsOffending exSec2Strategy exSec2Secret := by
  rw [isOffending_def]
  refine ⟨0, 2, by decide, 0, ?_, ?_⟩
  · rw [guessSeq_zero]; decide
  · set γ1 := guessSeq exSec2Strategy exSec2Secret 1
    set s := incorrectPositions γ1 exSec2Secret
    have hder : exSec2Secret ∈ derangements (Fin 5) := fun x ↦ by fin_cases x <;> decide
    have hγ1 : γ1 = (exSec2Strategy.component 5 le_rfl)⁻¹ :=
      guessSeq_one_of_mem_derangements exSec2Strategy hder
    have hinc : s = {0, 1, 2} := by
      ext j
      rw [mem_incorrectPositions, hγ1]
      fin_cases j <;> decide
    have hcard : s.card = 3 := by rw [hinc]; decide
    have hcomp :
        exSec2Strategy.component s.card (card_incorrectPositions_le γ1 exSec2Secret) =
          finRotate s.card := by
      have hle := card_incorrectPositions_le γ1 exSec2Secret
      change exSec2Strategy.component s.card hle = finRotate s.card
      generalize s.card = k at hle hcard
      subst hcard
      rfl
    have h2 : (2 : Fin 5) ∈ s := by rw [hinc]; decide
    have hstep : stepPerm exSec2Strategy exSec2Secret γ1 2 = 0 := by
      rw [stepPerm_def]
      change subsetPermLift s (exSec2Strategy.component s.card _) 2 = 0
      rw [hcomp, subsetPermLift_finRotate_apply_mem h2]
      have hmax : ∀ z ∈ s, z ≤ (2 : Fin 5) := by
        intro z hz
        rw [hinc] at hz
        fin_cases z <;> simp_all
      rw [nextInFinset_eq_min' ⟨2, h2⟩ hmax]
      refine le_antisymm (Finset.min'_le _ 0 (by rw [hinc]; decide))
        (Finset.le_min' _ _ _ fun z _ ↦ Fin.zero_le z)
    have hγ2_0 : guessSeq exSec2Strategy exSec2Secret 2 0 = γ1 2 := by
      rw [guessSeq_succ]
      change stepGuess exSec2Strategy exSec2Secret γ1 0 = γ1 2
      rw [← hstep, stepGuess_apply_stepPerm]
    rw [guessSeq_zero, hγ2_0, hγ1]
    decide

end Section2Example

section OffendingCsLCsR

private theorem finRotate_val {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    (finRotate n i).val = (i.val + 1) % n := by
  have : NeZero n := ⟨by omega⟩
  rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n)]

private theorem finRotate_inv_zero_val {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    ((finRotate n)⁻¹ 0).val = n - 1 := by
  have h : finRotate n ⟨n - 1, by omega⟩ = 0 := by
    apply Fin.ext
    rw [finRotate_val hn, Fin.val_zero, Nat.sub_add_cancel (by omega), Nat.mod_self]
  have hinv : (finRotate n)⁻¹ 0 = ⟨n - 1, by omega⟩ := by
    rw [Perm.inv_def]
    exact (Equiv.symm_apply_eq (finRotate n)).mpr h.symm
  rw [hinv]

private theorem finRotate_inv_val_of_pos {n : ℕ} (hn : 2 ≤ n) {i : Fin n} (hi : 0 < i.val) :
    ((finRotate n)⁻¹ i).val = i.val - 1 := by
  have : NeZero n := ⟨by omega⟩
  have h : finRotate n ⟨i.val - 1, by omega⟩ = i := by
    apply Fin.ext
    rw [finRotate_val hn, Nat.sub_add_cancel hi, Nat.mod_eq_of_lt i.isLt]
  have hinv : (finRotate n)⁻¹ i = ⟨i.val - 1, by omega⟩ := by
    rw [Perm.inv_def]
    exact (Equiv.symm_apply_eq (finRotate n)).mpr h.symm
  rw [hinv]

private def csLFunNat (n i : ℕ) : ℕ :=
  if i = 0 then 1 else if i = 1 then n - 1 else if i = 2 then 0 else i - 1

private def csLInvNat (n i : ℕ) : ℕ :=
  if i = 0 then 2 else if i = 1 then 0 else if i = n - 1 then 1 else i + 1

private theorem csL_left_nat {n i : ℕ} (hn : 4 ≤ n) (hi : i < n) :
    csLInvNat n (csLFunNat n i) = i := by
  by_cases h0 : i = 0
  · have h : csLFunNat n i = 1 := by simp [csLFunNat, h0]
    rw [h, h0]; simp [csLInvNat]
  · by_cases h1 : i = 1
    · have h : csLFunNat n i = n - 1 := by simp [csLFunNat, h1]
      rw [h]; dsimp only [csLInvNat]; split_ifs <;> omega
    · by_cases h2 : i = 2
      · have h : csLFunNat n i = 0 := by simp [csLFunNat, h2]
        rw [h]; dsimp only [csLInvNat]; split_ifs <;> omega
      · have h : csLFunNat n i = i - 1 := by simp [csLFunNat, h0, h1, h2]
        rw [h]; dsimp only [csLInvNat]; split_ifs <;> omega

private theorem csL_right_nat {n : ℕ} (hn : 4 ≤ n) (i : ℕ) :
    csLFunNat n (csLInvNat n i) = i := by
  by_cases h0 : i = 0
  · have h : csLInvNat n i = 2 := by simp [csLInvNat, h0]
    rw [h, h0]; simp [csLFunNat]
  · by_cases h1 : i = 1
    · have h : csLInvNat n i = 0 := by simp [csLInvNat, h1]
      rw [h]; dsimp only [csLFunNat]; split_ifs <;> omega
    · by_cases htop : i = n - 1
      · have h : csLInvNat n i = 1 := by
          dsimp only [csLInvNat]; rw [htop]; split_ifs <;> omega
        rw [h, htop]; simp [csLFunNat]
      · have h : csLInvNat n i = i + 1 := by simp [csLInvNat, h0, h1, htop]
        rw [h]; simp [csLFunNat]; split_ifs; omega

/-- The offending permutation `[1, n - 1, 0, 2, ..., n - 2]` (1-based `[2, n, 1, 3, ..., n - 1]`)
for `csL n` when `4 ≤ n`. -/
def offendingCsL (n : ℕ) (hn : 4 ≤ n) : Equiv.Perm (Fin n) where
  toFun i :=
    ⟨if i.val = 0 then 1
     else if i.val = 1 then n - 1
     else if i.val = 2 then 0
     else i.val - 1, by have := i.isLt; split_ifs <;> omega⟩
  invFun i :=
    ⟨if i.val = 0 then 2
     else if i.val = 1 then 0
     else if i.val = n - 1 then 1
     else i.val + 1, by have := i.isLt; split_ifs <;> omega⟩
  left_inv i := by exact Fin.ext (csL_left_nat hn i.isLt)
  right_inv i := by exact Fin.ext (csL_right_nat hn i.val)

private theorem offendingCsL_val {n : ℕ} (hn : 4 ≤ n) (i : Fin n) :
    (offendingCsL n hn i).val =
      if i.val = 0 then 1
      else if i.val = 1 then n - 1
      else if i.val = 2 then 0
      else i.val - 1 := rfl

/-- For `4 ≤ n`, `offendingCsL n hn` is a derangement of `Fin n`. -/
theorem offendingCsL_mem_derangements {n : ℕ} (hn : 4 ≤ n) :
    offendingCsL n hn ∈ derangements (Fin n) := by
  intro i hi
  have hval := congrArg Fin.val hi
  rw [offendingCsL_val hn i] at hval
  split_ifs at hval <;> omega

/-- Any right-inductive strategy of length `n ≥ 4` whose top component is `(finRotate n)⁻¹`
is offended by `offendingCsL n hn`. -/
theorem isOffending_of_csL_top {n : ℕ} (hn : 4 ≤ n) (S : Strategy n)
    (hInd : IsRightInductive S) (hTop : S.component n le_rfl = (finRotate n)⁻¹) :
    IsOffending S (offendingCsL n hn) := by
  have : NeZero n := ⟨by omega⟩
  let ω := offendingCsL n hn
  have hγ1 : guessSeq S ω 1 = finRotate n := by
    rw [guessSeq_one_of_mem_derangements S (offendingCsL_mem_derangements hn), hTop, inv_inv]
  let s := incorrectPositions (guessSeq S ω 1) ω
  have hs_eq : s = Finset.univ.erase 0 := by
    ext i
    simp only [s, mem_incorrectPositions, hγ1, Finset.mem_erase, Finset.mem_univ, and_true, ne_eq]
    have := i.isLt
    constructor
    · intro hne hi0
      apply hne
      apply Fin.ext
      rw [hi0, finRotate_val (by omega), offendingCsL_val hn 0, Fin.val_zero, Nat.zero_add,
        Nat.mod_eq_of_lt (by omega : 1 < n)]
      rfl
    · intro hi0 hbad
      have hval := congrArg Fin.val hbad
      rw [finRotate_val (by omega), offendingCsL_val hn i] at hval
      have hi0' : i.val ≠ 0 := fun h ↦ hi0 (Fin.ext h)
      split_ifs at hval with h0 h1 h2
      · exact hi0' h0
      · have hmod : (i.val + 1) % n = 2 := by rw [h1, Nat.mod_eq_of_lt (by omega)]
        omega
      · have hmod : (i.val + 1) % n = 3 := by rw [h2, Nat.mod_eq_of_lt (by omega)]
        omega
      · by_cases hitop : i.val = n - 1
        · have hmod : (i.val + 1) % n = 0 := by
            rw [hitop, Nat.sub_add_cancel (by omega), Nat.mod_self]
          omega
        · have hmod : (i.val + 1) % n = i.val + 1 := Nat.mod_eq_of_lt (by omega)
          omega
  have hcard_lt : s.card < n := by
    rw [hs_eq, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_fin]
    omega
  have h1val : (1 : Fin n).val = 1 := by
    rw [Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n)]
  have h2val : (2 : Fin n).val = 2 := by
    change 2 % n = 2; exact Nat.mod_eq_of_lt (by omega : 2 < n)
  have h1_mem : (1 : Fin n) ∈ s := by
    rw [hs_eq]
    exact Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by rw [h1val, Fin.val_zero]; omega),
      Finset.mem_univ _⟩
  have h2_mem : (2 : Fin n) ∈ s := by
    rw [hs_eq]
    exact Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by rw [h2val, Fin.val_zero]; omega),
      Finset.mem_univ _⟩
  have hstep : stepPerm S ω (guessSeq S ω 1) 1 = 2 := by
    rw [stepPerm_def]
    change subsetPermLift s (S.component s.card _) 1 = 2
    rw [hInd s.card hcard_lt, subsetPermLift_finRotate_apply_mem h1_mem]
    refine nextInFinset_eq_of_lt ⟨1, h1_mem⟩ h2_mem ?_ ?_
    · rw [Fin.lt_def, h1val, h2val]; omega
    · intro z _ h1z
      rw [Fin.lt_def, h1val] at h1z
      rw [Fin.le_def, h2val]
      omega
  have hγ2_2 : guessSeq S ω 2 2 = guessSeq S ω 1 1 := by
    rw [guessSeq_succ, ← hstep, stepGuess_apply_stepPerm]
  have hγ1_1 : guessSeq S ω 1 1 = 2 := by
    rw [hγ1]
    apply Fin.ext
    rw [finRotate_val (by omega), h1val, h2val, Nat.mod_eq_of_lt (by omega : 1 + 1 < n)]
  rw [isOffending_def]
  refine ⟨0, 2, by decide, 2, ?_, ?_⟩
  · rw [guessSeq_zero, Perm.one_apply]
    intro hbad
    have hval := congrArg Fin.val hbad
    rw [offendingCsL_val hn 2, h2val] at hval
    split_ifs at hval <;> omega
  · rw [guessSeq_zero, hγ2_2, hγ1_1]; rfl

/-- For `4 ≤ n`, `offendingCsL n hn` is an offending permutation for `csL n`. -/
theorem csL_isOffending {n : ℕ} (hn : 4 ≤ n) : IsOffending (csL n) (offendingCsL n hn) :=
  isOffending_of_csL_top hn (csL n) (csL_isRightInductive n) (csL_component_top n)

private def csRFunNat (n i : ℕ) : ℕ :=
  if i = 0 then n - 1 else if i = n - 2 then 0 else if i = n - 1 then 1 else i + 1

private def csRInvNat (n i : ℕ) : ℕ :=
  if i = 0 then n - 2 else if i = 1 then n - 1 else if i = n - 1 then 0 else i - 1

private theorem csR_left_nat {n i : ℕ} (hn : 4 ≤ n) (hi : i < n) :
    csRInvNat n (csRFunNat n i) = i := by
  by_cases h0 : i = 0
  · have h : csRFunNat n i = n - 1 := by simp [csRFunNat, h0]
    rw [h]; dsimp only [csRInvNat]; split_ifs <;> omega
  · by_cases h2 : i = n - 2
    · have h : csRFunNat n i = 0 := by
        dsimp only [csRFunNat]; rw [h2]; split_ifs <;> omega
      rw [h]; dsimp only [csRInvNat]; split_ifs <;> omega
    · by_cases h1 : i = n - 1
      · have h : csRFunNat n i = 1 := by
          dsimp only [csRFunNat]; rw [h1]; split_ifs <;> omega
        rw [h, h1]; simp [csRInvNat]
      · have h : csRFunNat n i = i + 1 := by simp [csRFunNat, h0, h2, h1]
        rw [h]; simp [csRInvNat]; split_ifs <;> omega

private theorem csR_right_nat {n i : ℕ} (hn : 4 ≤ n) (hi : i < n) :
    csRFunNat n (csRInvNat n i) = i := by
  by_cases h0 : i = 0
  · have h : csRInvNat n i = n - 2 := by simp [csRInvNat, h0]
    rw [h]; dsimp only [csRFunNat]; split_ifs <;> omega
  · by_cases h1 : i = 1
    · have h : csRInvNat n i = n - 1 := by simp [csRInvNat, h1]
      rw [h]; dsimp only [csRFunNat]; split_ifs <;> omega
    · by_cases htop : i = n - 1
      · have h : csRInvNat n i = 0 := by
          dsimp only [csRInvNat]; rw [htop]; split_ifs <;> omega
        rw [h]; dsimp only [csRFunNat]; split_ifs <;> omega
      · have h : csRInvNat n i = i - 1 := by simp [csRInvNat, h0, h1, htop]
        rw [h]; dsimp only [csRFunNat]; split_ifs <;> omega

/-- The offending permutation `[n - 1, 2, ..., n - 2, 0, 1]` (1-based `[n, 3, ..., n - 1, 1, 2]`)
for `csR n` when `4 ≤ n`. -/
def offendingCsR (n : ℕ) (hn : 4 ≤ n) : Equiv.Perm (Fin n) where
  toFun i :=
    ⟨if i.val = 0 then n - 1
     else if i.val = n - 2 then 0
     else if i.val = n - 1 then 1
     else i.val + 1, by have := i.isLt; split_ifs <;> omega⟩
  invFun i :=
    ⟨if i.val = 0 then n - 2
     else if i.val = 1 then n - 1
     else if i.val = n - 1 then 0
     else i.val - 1, by have := i.isLt; split_ifs <;> omega⟩
  left_inv i := by exact Fin.ext (csR_left_nat hn i.isLt)
  right_inv i := by exact Fin.ext (csR_right_nat hn i.isLt)

private theorem offendingCsR_val {n : ℕ} (hn : 4 ≤ n) (i : Fin n) :
    (offendingCsR n hn i).val =
      if i.val = 0 then n - 1
      else if i.val = n - 2 then 0
      else if i.val = n - 1 then 1
      else i.val + 1 := rfl

/-- For `4 ≤ n`, `offendingCsR n hn` is a derangement of `Fin n`. -/
theorem offendingCsR_mem_derangements {n : ℕ} (hn : 4 ≤ n) :
    offendingCsR n hn ∈ derangements (Fin n) := by
  intro i hi
  have hval := congrArg Fin.val hi
  rw [offendingCsR_val hn i] at hval
  split_ifs at hval <;> omega

private theorem prevInFinset_eq_of_lt {n : ℕ} {s : Finset (Fin n)} (hs : s.Nonempty)
    {x y : Fin n} (hy : y ∈ s) (hyx : y < x) (hgreatest : ∀ z ∈ s, z < x → z ≤ y) :
    prevInFinset s hs x = y := by
  have hfilt : (s.filter (· < x)).Nonempty := ⟨y, Finset.mem_filter.mpr ⟨hy, hyx⟩⟩
  rw [prevInFinset_def, dite_eq_left hfilt]
  exact le_antisymm
    (Finset.max'_le _ _ _ fun z hz ↦ let hz' := Finset.mem_filter.mp hz; hgreatest z hz'.1 hz'.2)
    (Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨hy, hyx⟩))

/-- Any left-inductive strategy of length `n ≥ 4` whose top component is `finRotate n`
is offended by `offendingCsR n hn`. -/
theorem isOffending_of_csR_top {n : ℕ} (hn : 4 ≤ n) (S : Strategy n)
    (hInd : IsLeftInductive S) (hTop : S.component n le_rfl = finRotate n) :
    IsOffending S (offendingCsR n hn) := by
  have : NeZero n := ⟨by omega⟩
  let ω := offendingCsR n hn
  have hγ1 : guessSeq S ω 1 = (finRotate n)⁻¹ := by
    rw [guessSeq_one_of_mem_derangements S (offendingCsR_mem_derangements hn), hTop]
  let s := incorrectPositions (guessSeq S ω 1) ω
  have hs_eq : s = Finset.univ.erase 0 := by
    ext i
    simp only [s, mem_incorrectPositions, hγ1, Finset.mem_erase, Finset.mem_univ, and_true, ne_eq]
    constructor
    · intro hne hi0
      apply hne
      apply Fin.ext
      rw [hi0, finRotate_inv_zero_val (by omega), offendingCsR_val hn 0, Fin.val_zero]
      simp
    · intro hi0 hbad
      have hval := congrArg Fin.val hbad
      have hi0' : 0 < i.val := Nat.pos_of_ne_zero fun h ↦ hi0 (Fin.ext h)
      rw [finRotate_inv_val_of_pos (by omega) hi0', offendingCsR_val hn i] at hval
      split_ifs at hval <;> omega
  have hcard_lt : s.card < n := by
    rw [hs_eq, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_fin]
    omega
  have h1val : (1 : Fin n).val = 1 := by
    rw [Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n)]
  have h2val : (2 : Fin n).val = 2 := by
    change 2 % n = 2; exact Nat.mod_eq_of_lt (by omega : 2 < n)
  have h1_mem : (1 : Fin n) ∈ s := by
    rw [hs_eq]
    exact Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by rw [h1val, Fin.val_zero]; omega),
      Finset.mem_univ _⟩
  have h2_mem : (2 : Fin n) ∈ s := by
    rw [hs_eq]
    exact Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by rw [h2val, Fin.val_zero]; omega),
      Finset.mem_univ _⟩
  have hstep : stepPerm S ω (guessSeq S ω 1) 2 = 1 := by
    rw [stepPerm_def]
    change subsetPermLift s (S.component s.card _) 2 = 1
    rw [hInd s.card hcard_lt, subsetPermLift_finRotate_inv_apply_mem h2_mem]
    refine prevInFinset_eq_of_lt ⟨2, h2_mem⟩ h1_mem ?_ ?_
    · rw [Fin.lt_def, h1val, h2val]; omega
    · intro z hzs hz2
      rw [hs_eq, Finset.mem_erase] at hzs
      have hz0 : z.val ≠ 0 := fun h ↦ hzs.1 (Fin.ext h)
      rw [Fin.lt_def, h2val] at hz2
      rw [Fin.le_def, h1val]
      omega
  have hγ2_1 : guessSeq S ω 2 1 = guessSeq S ω 1 2 := by
    rw [guessSeq_succ, ← hstep, stepGuess_apply_stepPerm]
  have hγ1_2 : guessSeq S ω 1 2 = 1 := by
    rw [hγ1]
    apply Fin.ext
    have h2pos : 0 < (2 : Fin n).val := by rw [h2val]; omega
    rw [finRotate_inv_val_of_pos (by omega) h2pos, h2val, h1val]
  rw [isOffending_def]
  refine ⟨0, 2, by decide, 1, ?_, ?_⟩
  · rw [guessSeq_zero, Perm.one_apply]
    intro hbad
    have hval := congrArg Fin.val hbad
    rw [offendingCsR_val hn 1, h1val] at hval
    split_ifs at hval <;> omega
  · rw [guessSeq_zero, hγ2_1, hγ1_2]; rfl

/-- For `4 ≤ n`, `offendingCsR n hn` is an offending permutation for `csR n`. -/
theorem csR_isOffending {n : ℕ} (hn : 4 ≤ n) : IsOffending (csR n) (offendingCsR n hn) :=
  isOffending_of_csR_top hn (csR n) (csR_isLeftInductive n) (csR_component_top n)

end OffendingCsLCsR

section SmallLength

/-- Any strategy of length `n ≤ 3` is either `csRight n` or `csLeft n`. -/
theorem strategy_eq_csRight_or_csLeft_of_le_three {n : ℕ} (hn : n ≤ 3) (S : Strategy n) :
    S = csRight n ∨ S = csLeft n := by
  by_cases hn3 : n = 3
  · subst hn3
    have hder := S.component_mem_derangements 3 (by omega) le_rfl
    set σ := S.component 3 le_rfl
    have h0ne : σ 0 ≠ 0 := hder 0
    have h0_cases : σ 0 = 1 ∨ σ 0 = 2 := by
      have h0v : (σ 0).val ≠ 0 := fun hv ↦ h0ne (Fin.ext hv)
      have hlt := (σ 0).isLt
      rcases (by omega : (σ 0).val = 1 ∨ (σ 0).val = 2) with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    rcases h0_cases with h0 | h0
    · left
      apply Strategy.ext_ge_two; intro k hk2 hk3
      rcases (by omega : k = 2 ∨ k = 3) with rfl | rfl
      · exact S.component_two_eq_finRotate (by omega)
      · rw [csRight_component]
        have h2ne1 : σ 2 ≠ 1 := fun h ↦ absurd (σ.injective (h.trans h0.symm)) (by decide)
        have h2ne2 : σ 2 ≠ 2 := hder 2
        have h2 : σ 2 = 0 := Fin.ext <| by
          have hv1 : (σ 2).val ≠ 1 := fun hv ↦ h2ne1 (Fin.ext hv)
          have hv2 : (σ 2).val ≠ 2 := fun hv ↦ h2ne2 (Fin.ext hv)
          have hlt := (σ 2).isLt
          omega
        have h1ne1 : σ 1 ≠ 1 := fun h ↦ absurd (σ.injective (h.trans h0.symm)) (by decide)
        have h1ne0 : σ 1 ≠ 0 := fun h ↦ absurd (σ.injective (h.trans h2.symm)) (by decide)
        have h1 : σ 1 = 2 := Fin.ext <| by
          have hv1 : (σ 1).val ≠ 1 := fun hv ↦ h1ne1 (Fin.ext hv)
          have hv0 : (σ 1).val ≠ 0 := fun hv ↦ h1ne0 (Fin.ext hv)
          have hlt := (σ 1).isLt
          omega
        apply Equiv.Perm.ext; intro x
        fin_cases x
        · change σ 0 = finRotate 3 0; rw [h0]; decide
        · change σ 1 = finRotate 3 1; rw [h1]; decide
        · change σ 2 = finRotate 3 2; rw [h2]; decide
    · right
      apply Strategy.ext_ge_two; intro k hk2 hk3
      rcases (by omega : k = 2 ∨ k = 3) with rfl | rfl
      · rw [csLeft_component, S.component_two (by omega), finRotate_two]
        apply Equiv.Perm.ext; intro x; fin_cases x <;> decide
      · rw [csLeft_component]
        have h1ne2 : σ 1 ≠ 2 := fun h ↦ absurd (σ.injective (h.trans h0.symm)) (by decide)
        have h1ne1 : σ 1 ≠ 1 := hder 1
        have h1 : σ 1 = 0 := Fin.ext <| by
          have hv2 : (σ 1).val ≠ 2 := fun hv ↦ h1ne2 (Fin.ext hv)
          have hv1 : (σ 1).val ≠ 1 := fun hv ↦ h1ne1 (Fin.ext hv)
          have hlt := (σ 1).isLt
          omega
        have h2ne2 : σ 2 ≠ 2 := hder 2
        have h2ne0 : σ 2 ≠ 0 := fun h ↦ absurd (σ.injective (h.trans h1.symm)) (by decide)
        have h2 : σ 2 = 1 := Fin.ext <| by
          have hv2 : (σ 2).val ≠ 2 := fun hv ↦ h2ne2 (Fin.ext hv)
          have hv0 : (σ 2).val ≠ 0 := fun hv ↦ h2ne0 (Fin.ext hv)
          have hlt := (σ 2).isLt
          omega
        apply Equiv.Perm.ext; intro x
        fin_cases x
        · change σ 0 = (finRotate 3)⁻¹ 0; rw [h0]; decide
        · change σ 1 = (finRotate 3)⁻¹ 1; rw [h1]; decide
        · change σ 2 = (finRotate 3)⁻¹ 2; rw [h2]; decide
  · left
    apply Strategy.ext_ge_two; intro k hk2 hkn
    have hk_eq : k = 2 := by omega
    subst hk_eq
    exact S.component_two_eq_finRotate hkn

/-- No strategy of length `n ≤ 3` admits an offending permutation. -/
theorem not_isOffending_of_le_three {n : ℕ} (hn : n ≤ 3) (S : Strategy n)
    (ω : Equiv.Perm (Fin n)) : ¬ IsOffending S ω := by
  rcases strategy_eq_csRight_or_csLeft_of_le_three hn S with rfl | rfl
  · exact csRight_not_isOffending n ω
  · exact csLeft_not_isOffending n ω

end SmallLength

end Papers.arxiv_2601_05971
