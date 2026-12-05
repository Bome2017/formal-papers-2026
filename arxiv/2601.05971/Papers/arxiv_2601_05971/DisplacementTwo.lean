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
# Offending Permutations via Displacement Two and Minimum Non-One Displacement

This module formalizes the two constructive offending-permutation algorithms for right-inductive
strategies whose top inverse permutation has either a displacement entry equal to `2` or no
displacement entry equal to `2` and at least one entry in `{3, ..., n - 2}`, together with the
worked examples for `n = 4` and `n = 6`.

## Main declarations

* `alg2sKStep`, `alg2sSetK`, `alg2sJ2`, `alg2sOmega`: repaired greedy constructor for the case
  where `disp π` contains `2`, enforcing cyclic non-adjacency `(i - 1) ∉ K ∧ (i + 1) ∉ K`.
* `alg2sOmega_spec`, `alg2sOmega_isOffending`: correctness and offendingness for `4 ≤ n` outside
  the exceptional involution `disp π = [2, 2, 2, 2]` at `n = 4`.
* `exSub2sStrategy`, `exSub2sOmega`, `exSub2s_isOffending`: the `n = 4` worked example with
  top component `[2, 4, 1, 3]` (1-based).
* `algNo2sMu`, `algNo2sIota`, `algNo2sSetK`, `algNo2sOmega`: constructor for the case where
  `disp π` avoids `2` and contains an entry in `{3, ..., n - 2}`.
* `algNo2sOmega_spec`, `algNo2sOmega_isOffending`: correctness and offendingness for `4 ≤ n`.
* `exNo2sStrategy`, `exNo2sOmega`, `exNo2s_isOffending`: the `n = 6` worked example with
  top component `[3, 4, 6, 5, 1, 2]` (1-based).
-/

@[expose] public section

namespace Papers.arxiv_2601_05971

open Equiv Equiv.Perm Finset
open Fin.NatCast

section CommonHelpers

private theorem subsetPermLift_congr {n : ℕ} {s t : Finset (Fin n)} (h : s = t)
    {hs : s.card ≤ n} {ht : t.card ≤ n} (S : Strategy n) :
    subsetPermLift s (S.component s.card hs) = subsetPermLift t (S.component t.card ht) := by
  subst h; rfl

private theorem stepPerm_of_incorrectPositions_eq {n : ℕ} {S : Strategy n}
    (hS : IsRightInductive S) {ω γ : Equiv.Perm (Fin n)} {L : Finset (Fin n)}
    (hL : incorrectPositions γ ω = L) (hLlt : L.card < n) :
    stepPerm S ω γ = subsetPermLift L (finRotate L.card) := by
  rw [stepPerm_def, subsetPermLift_congr hL (ht := hLlt.le) S, hS L.card hLlt]

private theorem fin_val_one {n : ℕ} [NeZero n] (hn : 2 ≤ n) : (1 : Fin n).val = 1 := by
  rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]

private theorem fin_val_two {n : ℕ} [NeZero n] (hn : 3 ≤ n) : (2 : Fin n).val = 2 := by
  change 2 % n = 2
  exact Nat.mod_eq_of_lt (by omega)

private theorem fin_one_add_one {n : ℕ} [NeZero n] : (1 : Fin n) + 1 = 2 :=
  one_add_one_eq_two

private theorem fin_add_one_ne_self {n : ℕ} [NeZero n] (hn : 2 ≤ n) (x : Fin n) : x + 1 ≠ x := by
  intro h
  have h1 : (1 : Fin n) = 0 := by rw [← add_sub_cancel_left x (1 : Fin n), h, sub_self]
  have hval := congrArg Fin.val h1
  rw [fin_val_one hn, Fin.val_zero] at hval
  omega

private theorem fin_add_two_ne_self {n : ℕ} [NeZero n] (hn : 3 ≤ n) (x : Fin n) : x + 2 ≠ x := by
  intro h
  have h2 : (2 : Fin n) = 0 := by rw [← add_sub_cancel_left x (2 : Fin n), h, sub_self]
  have hval := congrArg Fin.val h2
  rw [fin_val_two hn, Fin.val_zero] at hval
  omega

private theorem subsetPermLift_finRotate_eq_self_iff {n : ℕ} {L : Finset (Fin n)}
    (hL : 2 ≤ L.card) (i : Fin n) :
    subsetPermLift L (finRotate L.card) i = i ↔ i ∉ L := by
  constructor
  · intro hi hiL
    rw [subsetPermLift_apply_mem L (finRotate L.card) hiL] at hi
    set e := L.orderIsoOfFin rfl
    set j := e.symm ⟨i, hiL⟩
    have hj : (e (finRotate L.card j)).1 = (e j).1 := by simpa [j] using hi
    have hrot : finRotate L.card j = j := e.injective (Subtype.ext hj)
    exact (finRotate_mem_derangements hL j) hrot
  · intro hi
    exact subsetPermLift_apply_notMem L (finRotate L.card) hi

private theorem subsetPermLift_finRotate_sq_eq_self_iff {n : ℕ} {L : Finset (Fin n)}
    (hL : 3 ≤ L.card) (i : Fin n) :
    subsetPermLift L (finRotate L.card ^ 2) i = i ↔ i ∉ L := by
  constructor
  · intro hi hiL
    rw [subsetPermLift_apply_mem L (finRotate L.card ^ 2) hiL] at hi
    set e := L.orderIsoOfFin rfl
    set j := e.symm ⟨i, hiL⟩
    have hj : (e ((finRotate L.card ^ 2) j)).1 = (e j).1 := by simpa [j] using hi
    have hrot : (finRotate L.card ^ 2) j = j := e.injective (Subtype.ext hj)
    have : NeZero L.card := ⟨by omega⟩
    rw [sq, Perm.mul_apply, finRotate_apply, finRotate_apply, add_assoc,
      fin_one_add_one] at hrot
    exact fin_add_two_ne_self hL j hrot
  · intro hi
    exact subsetPermLift_apply_notMem L (finRotate L.card ^ 2) hi

private theorem nextInFinset_eq_add_one {n : ℕ} [NeZero n] (hn : 2 ≤ n) {L : Finset (Fin n)}
    {x : Fin n} (hx : x ∈ L) (hx1 : x + 1 ∈ L) :
    nextInFinset L ⟨x, hx⟩ x = x + 1 := by
  refine nextInFinset_eq_of_le_sub ⟨x, hx⟩ hx1 (fin_add_one_ne_self hn x) fun z _ hzx ↦ ?_
  rw [add_sub_cancel_left, fin_val_one hn]
  have hne : (z - x).val ≠ 0 := fun hv ↦ hzx (sub_eq_zero.mp (Fin.ext hv))
  omega

private theorem guessSeq_of_subsetPermLift_sq {n : ℕ} (S : Strategy n) (hS : IsRightInductive S)
    {J : Finset (Fin n)} (hJne : J.Nonempty) (hJcard : J.card ≤ n - 3)
    {ω : Equiv.Perm (Fin n)}
    (hωeq : ω = (S.component n le_rfl)⁻¹ * (subsetPermLift Jᶜ (finRotate Jᶜ.card ^ 2))⁻¹)
    (hω : ω ∈ derangements (Fin n)) :
    let π := (S.component n le_rfl)⁻¹
    let ρ := subsetPermLift Jᶜ (finRotate Jᶜ.card)
    guessSeq S ω 1 = π ∧
      correctPositions (guessSeq S ω 1) ω = J ∧
      guessSeq S ω 2 = π * ρ⁻¹ ∧
      correctPositions (guessSeq S ω 2) ω = J ∧
      guessSeq S ω 3 = ω := by
  intro π ρ
  have hJ1 : 1 ≤ J.card := Finset.one_le_card.mpr hJne
  have hcomp : Jᶜ.card + J.card = n := by
    rw [card_compl_add_card, Fintype.card_fin]
  have hL3 : 3 ≤ Jᶜ.card := by omega
  have hL2 : 2 ≤ Jᶜ.card := by omega
  have hLlt : Jᶜ.card < n := by omega
  have hsq : subsetPermLift Jᶜ (finRotate Jᶜ.card ^ 2) = ρ * ρ := by
    rw [sq, subsetPermLift_mul]
  have hg1 : guessSeq S ω 1 = π := guessSeq_one_of_mem_derangements S hω
  have hc1 : correctPositions (guessSeq S ω 1) ω = J := by
    rw [hg1, hωeq]
    ext i
    rw [mem_correctPositions]
    change π i = (π * (subsetPermLift Jᶜ (finRotate Jᶜ.card ^ 2))⁻¹) i ↔ i ∈ J
    rw [Perm.mul_apply, π.apply_eq_iff_eq, eq_comm, Perm.inv_eq_iff_eq, eq_comm,
      subsetPermLift_finRotate_sq_eq_self_iff hL3 i, mem_compl, not_not]
  have hi1 : incorrectPositions (guessSeq S ω 1) ω = Jᶜ := by
    rw [← compl_correctPositions, hc1]
  have hg2 : guessSeq S ω 2 = π * ρ⁻¹ := by
    rw [guessSeq_succ, stepGuess_def, stepPerm_of_incorrectPositions_eq hS hi1 hLlt, hg1]
  have hc2 : correctPositions (guessSeq S ω 2) ω = J := by
    rw [hg2, hωeq]
    ext i
    rw [mem_correctPositions]
    change (π * ρ⁻¹) i = (π * (subsetPermLift Jᶜ (finRotate Jᶜ.card ^ 2))⁻¹) i ↔ i ∈ J
    rw [hsq, mul_inv_rev, Perm.mul_apply, Perm.mul_apply, π.apply_eq_iff_eq,
      Perm.mul_apply, ρ⁻¹.apply_eq_iff_eq, eq_comm, Perm.inv_eq_iff_eq, eq_comm,
      subsetPermLift_finRotate_eq_self_iff hL2 i, mem_compl, not_not]
  have hi2 : incorrectPositions (guessSeq S ω 2) ω = Jᶜ := by
    rw [← compl_correctPositions, hc2]
  have hg3 : guessSeq S ω 3 = ω := by
    rw [guessSeq_succ, stepGuess_def, stepPerm_of_incorrectPositions_eq hS hi2 hLlt, hg2, hωeq]
    change π * ρ⁻¹ * ρ⁻¹ = π * (subsetPermLift Jᶜ (finRotate Jᶜ.card ^ 2))⁻¹
    rw [hsq, mul_inv_rev, mul_assoc]
  exact ⟨hg1, hc1, hg2, hc2, hg3⟩

end CommonHelpers

section Alg2s

/-- Single greedy step for building the anchor set `K` when `disp π` contains `2`, adding `i`
only if `K.card < n - 3`, `disp π i = 2`, and neither cyclic neighbor `i - 1` nor `i + 1` is
already in `K`. -/
def alg2sKStep {n : ℕ} (π : Equiv.Perm (Fin n)) (K : Finset (Fin n)) (i : Fin n) :
    Finset (Fin n) :=
  have : NeZero n := ⟨Nat.ne_zero_of_lt i.pos⟩
  if K.card < n - 3 ∧ disp π i = 2 ∧ (i - 1) ∉ K ∧ (i + 1) ∉ K then insert i K else K

/-- Definitional formula for `alg2sKStep`. -/
theorem alg2sKStep_def {n : ℕ} [NeZero n] (π : Equiv.Perm (Fin n)) (K : Finset (Fin n))
    (i : Fin n) :
    alg2sKStep π K i =
      if K.card < n - 3 ∧ disp π i = 2 ∧ (i - 1) ∉ K ∧ (i + 1) ∉ K then insert i K else K :=
  rfl

/-- The greedy non-adjacent set `K` of indices with displacement `2`, capped at `n - 3`. -/
def alg2sSetK {n : ℕ} (π : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  (List.finRange n).foldl (alg2sKStep π) ∅

/-- Definitional formula for `alg2sSetK`. -/
theorem alg2sSetK_def {n : ℕ} (π : Equiv.Perm (Fin n)) :
    alg2sSetK π = (List.finRange n).foldl (alg2sKStep π) ∅ := rfl

/-- The target correct-position set `J₂ = K + 1` on the second guess in the `2 ∈ D` case. -/
def alg2sJ2 {n : ℕ} (π : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  (alg2sSetK π).image fun i ↦
    have : NeZero n := ⟨Nat.ne_zero_of_lt i.pos⟩
    i + 1

/-- Definitional formula for `alg2sJ2`. -/
theorem alg2sJ2_def {n : ℕ} [NeZero n] (π : Equiv.Perm (Fin n)) :
    alg2sJ2 π = (alg2sSetK π).image (· + 1) := rfl

@[simp]
theorem mem_alg2sJ2 {n : ℕ} [NeZero n] {π : Equiv.Perm (Fin n)} {x : Fin n} :
    x ∈ alg2sJ2 π ↔ ∃ i ∈ alg2sSetK π, i + 1 = x :=
  Finset.mem_image

/-- The offending permutation constructed from the top component `sn` when `disp sn⁻¹` contains
`2`, obtained by locking `alg2sJ2 sn⁻¹` and shifting the remaining positions rightward twice. -/
def alg2sOmega {n : ℕ} (sn : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  sn⁻¹ * (subsetPermLift (alg2sJ2 sn⁻¹)ᶜ (finRotate (alg2sJ2 sn⁻¹)ᶜ.card ^ 2))⁻¹

/-- Definitional formula for `alg2sOmega`. -/
theorem alg2sOmega_def {n : ℕ} (sn : Equiv.Perm (Fin n)) :
    alg2sOmega sn =
      sn⁻¹ * (subsetPermLift (alg2sJ2 sn⁻¹)ᶜ (finRotate (alg2sJ2 sn⁻¹)ᶜ.card ^ 2))⁻¹ := rfl

private theorem alg2sKStep_subset {n : ℕ} [NeZero n] (π : Equiv.Perm (Fin n))
    (K : Finset (Fin n)) (i : Fin n) : K ⊆ alg2sKStep π K i := by
  rw [alg2sKStep_def]
  split_ifs
  · exact Finset.subset_insert i K
  · exact Subset.rfl

private theorem alg2sKStep_foldl_subset {n : ℕ} [NeZero n] (π : Equiv.Perm (Fin n))
    (l : List (Fin n)) (K₀ : Finset (Fin n)) : K₀ ⊆ l.foldl (alg2sKStep π) K₀ := by
  induction l generalizing K₀ with
  | nil => exact Subset.rfl
  | cons a t ih => exact (alg2sKStep_subset π K₀ a).trans (ih _)

private theorem alg2sKStep_foldl_inv {n : ℕ} [NeZero n] (hn : 2 ≤ n) (π : Equiv.Perm (Fin n))
    (l : List (Fin n)) (K₀ : Finset (Fin n))
    (hcard : K₀.card ≤ n - 3) (hdisp : ∀ x ∈ K₀, disp π x = 2)
    (hnadj : ∀ x ∈ K₀, x + 1 ∉ K₀) :
    let K := l.foldl (alg2sKStep π) K₀
    K.card ≤ n - 3 ∧
      (∀ x ∈ K, disp π x = 2) ∧
      (∀ x ∈ K, x + 1 ∉ K) ∧
      (∀ i ∈ l, i ∉ K → (i - 1) ∉ K → (i + 1) ∉ K → disp π i = 2 → K.card = n - 3) := by
  induction l generalizing K₀ with
  | nil =>
    refine ⟨hcard, hdisp, hnadj, fun i hi ↦ ?_⟩
    simp at hi
  | cons a t ih =>
    have hstep_card : (alg2sKStep π K₀ a).card ≤ n - 3 := by
      rw [alg2sKStep_def]
      split_ifs with h
      · exact (Finset.card_insert_le a K₀).trans (by omega)
      · exact hcard
    have hstep_disp : ∀ x ∈ alg2sKStep π K₀ a, disp π x = 2 := by
      intro x hx
      rw [alg2sKStep_def] at hx
      split_ifs at hx with h
      · rcases Finset.mem_insert.mp hx with rfl | hx₀
        · exact h.2.1
        · exact hdisp x hx₀
      · exact hdisp x hx
    have hstep_nadj : ∀ x ∈ alg2sKStep π K₀ a, x + 1 ∉ alg2sKStep π K₀ a := by
      intro x hx hx1
      rw [alg2sKStep_def] at hx hx1
      split_ifs at hx hx1 with h
      · rcases Finset.mem_insert.mp hx with rfl | hx₀
        · rcases Finset.mem_insert.mp hx1 with h1 | h1
          · exact fin_add_one_ne_self hn x h1
          · exact h.2.2.2 h1
        · rcases Finset.mem_insert.mp hx1 with h1 | h1
          · have : x = a - 1 := eq_sub_of_add_eq h1
            exact h.2.2.1 (this ▸ hx₀)
          · exact hnadj x hx₀ h1
      · exact hnadj x hx hx1
    obtain ⟨hc, hd, hna, hm⟩ := ih (alg2sKStep π K₀ a) hstep_card hstep_disp hstep_nadj
    refine ⟨hc, hd, hna, fun i hi hiK him hip hdi ↦ ?_⟩
    rcases List.mem_cons.mp hi with rfl | hit
    · have hsub : alg2sKStep π K₀ i ⊆ t.foldl (alg2sKStep π) (alg2sKStep π K₀ i) :=
        alg2sKStep_foldl_subset π t _
      have hsub₀ : K₀ ⊆ alg2sKStep π K₀ i := alg2sKStep_subset π K₀ i
      have h0sub : K₀ ⊆ t.foldl (alg2sKStep π) (alg2sKStep π K₀ i) := hsub₀.trans hsub
      have hnot_lt : ¬ K₀.card < n - 3 := by
        intro hlt
        have him₀ : i - 1 ∉ K₀ := fun h ↦ him (h0sub h)
        have hip₀ : i + 1 ∉ K₀ := fun h ↦ hip (h0sub h)
        have hin : i ∈ alg2sKStep π K₀ i := by
          rw [alg2sKStep_def]
          split_ifs with h
          · exact Finset.mem_insert_self i K₀
          · exact absurd ⟨hlt, hdi, him₀, hip₀⟩ h
        exact hiK (hsub hin)
      have hle : n - 3 ≤ K₀.card := Nat.le_of_not_lt hnot_lt
      exact le_antisymm hc (hle.trans (Finset.card_le_card h0sub))
    · exact hm i hit hiK him hip hdi

/-- The greedy set `alg2sSetK π` has cardinality at most `n - 3`. -/
theorem alg2sSetK_card_le {n : ℕ} [NeZero n] (hn : 2 ≤ n) (π : Equiv.Perm (Fin n)) :
    (alg2sSetK π).card ≤ n - 3 :=
  (alg2sKStep_foldl_inv hn π (List.finRange n) ∅ (by simp) (by simp) (by simp)).1

/-- Every element of `alg2sSetK π` has displacement `2`. -/
theorem disp_eq_two_of_mem_alg2sSetK {n : ℕ} [NeZero n] (hn : 2 ≤ n) {π : Equiv.Perm (Fin n)}
    {i : Fin n} (hi : i ∈ alg2sSetK π) : disp π i = 2 :=
  (alg2sKStep_foldl_inv hn π (List.finRange n) ∅ (by simp) (by simp) (by simp)).2.1 i hi

/-- No two cyclically consecutive elements belong to `alg2sSetK π`. -/
theorem add_one_notMem_alg2sSetK {n : ℕ} [NeZero n] (hn : 2 ≤ n) {π : Equiv.Perm (Fin n)}
    {i : Fin n} (hi : i ∈ alg2sSetK π) : i + 1 ∉ alg2sSetK π :=
  (alg2sKStep_foldl_inv hn π (List.finRange n) ∅ (by simp) (by simp) (by simp)).2.2.1 i hi

/-- If `i ∈ alg2sSetK π`, then `i - 1 ∉ alg2sSetK π`. -/
theorem sub_one_notMem_alg2sSetK {n : ℕ} [NeZero n] (hn : 2 ≤ n) {π : Equiv.Perm (Fin n)}
    {i : Fin n} (hi : i ∈ alg2sSetK π) : i - 1 ∉ alg2sSetK π := by
  intro hm
  have := add_one_notMem_alg2sSetK hn hm
  simp only [sub_add_cancel] at this
  exact this hi

private theorem alg2sSetK_card_eq_of_missed {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {π : Equiv.Perm (Fin n)} {i : Fin n} (hi : i ∉ alg2sSetK π) (him : i - 1 ∉ alg2sSetK π)
    (hip : i + 1 ∉ alg2sSetK π) (hdi : disp π i = 2) : (alg2sSetK π).card = n - 3 :=
  (alg2sKStep_foldl_inv hn π (List.finRange n) ∅ (by simp) (by simp) (by simp)).2.2.2
    i (List.mem_finRange i) hi him hip hdi

/-- For `4 ≤ n`, if `disp π` contains `2`, then `alg2sSetK π` is nonempty. -/
theorem alg2sSetK_nonempty {n : ℕ} [NeZero n] (hn : 4 ≤ n) {π : Equiv.Perm (Fin n)}
    (h2 : ∃ i : Fin n, disp π i = 2) : (alg2sSetK π).Nonempty := by
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  obtain ⟨i, hi⟩ := h2
  have hc := alg2sSetK_card_eq_of_missed (by omega)
    (by simp [hne]) (by simp [hne]) (by simp [hne]) hi
  rw [hne, Finset.card_empty] at hc
  omega

/-- `alg2sSetK π` is disjoint from `alg2sJ2 π`. -/
theorem disjoint_alg2sSetK_alg2sJ2 {n : ℕ} [NeZero n] (hn : 2 ≤ n) (π : Equiv.Perm (Fin n)) :
    Disjoint (alg2sSetK π) (alg2sJ2 π) := by
  rw [Finset.disjoint_left]
  intro x hx hxJ
  obtain ⟨a, ha, rfl⟩ := mem_alg2sJ2.mp hxJ
  exact add_one_notMem_alg2sSetK hn ha hx

/-- `alg2sSetK π` is contained in `(alg2sJ2 π)ᶜ`. -/
theorem alg2sSetK_subset_compl_alg2sJ2 {n : ℕ} [NeZero n] (hn : 2 ≤ n) (π : Equiv.Perm (Fin n)) :
    alg2sSetK π ⊆ (alg2sJ2 π)ᶜ := by
  intro x hx
  rw [Finset.mem_compl]
  exact Finset.disjoint_left.mp (disjoint_alg2sSetK_alg2sJ2 hn π) hx

/-- `alg2sJ2 π` has the same cardinality as `alg2sSetK π`. -/
theorem alg2sJ2_card {n : ℕ} [NeZero n] (π : Equiv.Perm (Fin n)) :
    (alg2sJ2 π).card = (alg2sSetK π).card := by
  rw [alg2sJ2_def]
  exact Finset.card_image_of_injective _ (fun a b hab ↦ add_right_cancel hab)

/-- For `4 ≤ n`, if `disp π` contains `2`, then `alg2sJ2 π` is nonempty. -/
theorem alg2sJ2_nonempty {n : ℕ} [NeZero n] (hn : 4 ≤ n) {π : Equiv.Perm (Fin n)}
    (h2 : ∃ i : Fin n, disp π i = 2) : (alg2sJ2 π).Nonempty :=
  (alg2sSetK_nonempty hn h2).image (· + 1)

/-- `alg2sJ2 π` has cardinality at most `n - 3`. -/
theorem alg2sJ2_card_le {n : ℕ} [NeZero n] (hn : 2 ≤ n) (π : Equiv.Perm (Fin n)) :
    (alg2sJ2 π).card ≤ n - 3 := by
  rw [alg2sJ2_card]
  exact alg2sSetK_card_le hn π

private theorem nextInFinset_alg2sCompl_of_mem_K {n : ℕ} [NeZero n] (hn : 4 ≤ n)
    {π : Equiv.Perm (Fin n)} {i : Fin n} (hi : i ∈ alg2sSetK π) :
    nextInFinset (alg2sJ2 π)ᶜ ⟨i, alg2sSetK_subset_compl_alg2sJ2 (by omega) π hi⟩ i = i + 2 := by
  have hi2 : i + 2 ∈ (alg2sJ2 π)ᶜ := by
    rw [Finset.mem_compl, mem_alg2sJ2]
    rintro ⟨a, ha, ha2⟩
    have hai : a = i + 1 := add_right_cancel (b := (1 : Fin n)) (by
      rw [ha2, add_assoc, fin_one_add_one])
    exact add_one_notMem_alg2sSetK (by omega) hi (hai ▸ ha)
  refine nextInFinset_eq_of_le_sub _ hi2 (fin_add_two_ne_self (by omega) i) fun z hz hzi ↦ ?_
  rw [add_sub_cancel_left, fin_val_two (by omega)]
  have hne0 : (z - i).val ≠ 0 := fun hv ↦ hzi (sub_eq_zero.mp (Fin.ext hv))
  have hne1 : (z - i).val ≠ 1 := by
    intro hv
    have hz1 : z - i = 1 := Fin.ext (hv.trans (fin_val_one (by omega)).symm)
    have hz1' : z = i + 1 := sub_eq_iff_eq_add'.mp hz1
    rw [Finset.mem_compl, mem_alg2sJ2] at hz
    exact hz ⟨i, hi, hz1'.symm⟩
  omega

private theorem nextInFinset_alg2sCompl_of_notMem_K {n : ℕ} [NeZero n] (hn : 4 ≤ n)
    {π : Equiv.Perm (Fin n)} {y : Fin n} (hyL : y ∈ (alg2sJ2 π)ᶜ) (hyK : y ∉ alg2sSetK π) :
    nextInFinset (alg2sJ2 π)ᶜ ⟨y, hyL⟩ y = y + 1 := by
  have hy1 : y + 1 ∈ (alg2sJ2 π)ᶜ := by
    rw [Finset.mem_compl, mem_alg2sJ2]
    rintro ⟨a, ha, ha1⟩
    exact hyK (add_right_cancel ha1 ▸ ha)
  exact nextInFinset_eq_add_one (by omega) hyL hy1

private theorem missed_two_absurd_n5 {π : Equiv.Perm (Fin 5)}
    {y : Fin 5} (hyJ : y ∉ alg2sJ2 π) (hyK : y ∉ alg2sSetK π) (hy1K : y + 1 ∉ alg2sSetK π)
    (hcard : (alg2sSetK π).card = 2) : False := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < (alg2sSetK π).card)
  obtain ⟨b, hb, hba⟩ := Finset.exists_mem_ne (by omega : 1 < (alg2sSetK π).card) a
  have haJ : a + 1 ∈ alg2sJ2 π := mem_alg2sJ2.mpr ⟨a, ha, rfl⟩
  have ha1K : a + 1 ∉ alg2sSetK π := add_one_notMem_alg2sSetK (by omega) ha
  have hb1J : b + 1 ∈ alg2sJ2 π := mem_alg2sJ2.mpr ⟨b, hb, rfl⟩
  have ham1 : a - 1 ∉ alg2sSetK π := sub_one_notMem_alg2sSetK (by omega) ha
  have hba0 : (b - a).val ≠ 0 := fun h ↦ hba (sub_eq_zero.mp (Fin.ext h))
  have hba1 : (b - a).val ≠ 1 := fun h ↦ by
    have h1 : b - a = 1 := Fin.ext (by rw [h]; rfl)
    exact ha1K (sub_eq_iff_eq_add'.mp h1 ▸ hb)
  have hba4 : (b - a).val ≠ 4 := fun h ↦ by
    have h4 : b - a = 4 := Fin.ext (by rw [h]; rfl)
    have hb_eq : b = a + 4 := sub_eq_iff_eq_add'.mp h4
    have h4m1 : (4 : Fin 5) = -1 := by decide
    have : b = a - 1 := by rw [hb_eq, h4m1, sub_eq_add_neg]
    exact ham1 (this ▸ hb)
  have hblt := (b - a).isLt
  have hya0 : (y - a).val ≠ 0 := fun h ↦ hyK (sub_eq_zero.mp (Fin.ext h) ▸ ha)
  have hya1 : (y - a).val ≠ 1 := fun h ↦ by
    have h1 : y - a = 1 := Fin.ext (by rw [h]; rfl)
    exact hyJ (sub_eq_iff_eq_add'.mp h1 ▸ haJ)
  have hya4 : (y - a).val ≠ 4 := fun h ↦ by
    have h4 : y - a = 4 := Fin.ext (by rw [h]; rfl)
    have hy_eq : y = a + 4 := sub_eq_iff_eq_add'.mp h4
    have hy1_eq : y + 1 = a := by
      rw [hy_eq, add_assoc, show (4 : Fin 5) + 1 = 0 from by decide, add_zero]
    exact hy1K (hy1_eq ▸ ha)
  have hylt := (y - a).isLt
  have hbd : b = a + 2 ∨ b = a + 3 := by
    rcases (by omega : (b - a).val = 2 ∨ (b - a).val = 3) with h | h
    · exact Or.inl (sub_eq_iff_eq_add'.mp (Fin.ext (by rw [h]; rfl)))
    · exact Or.inr (sub_eq_iff_eq_add'.mp (Fin.ext (by rw [h]; rfl)))
  have hyd : y = a + 2 ∨ y = a + 3 := by
    rcases (by omega : (y - a).val = 2 ∨ (y - a).val = 3) with h | h
    · exact Or.inl (sub_eq_iff_eq_add'.mp (Fin.ext (by rw [h]; rfl)))
    · exact Or.inr (sub_eq_iff_eq_add'.mp (Fin.ext (by rw [h]; rfl)))
  rcases hbd with rfl | rfl <;> rcases hyd with rfl | rfl
  · exact hyK hb
  · exact hyJ (by rw [add_assoc, show (2 : Fin 5) + 1 = 3 from by decide] at hb1J; exact hb1J)
  · exact hy1K (by rw [add_assoc, show (2 : Fin 5) + 1 = 3 from by decide]; exact hb)
  · exact hyK hb

private theorem missed_two_absurd_n4 {π : Equiv.Perm (Fin 4)}
    (hder : π ∈ derangements (Fin 4)) (hne : ¬ ∀ i : Fin 4, disp π i = 2)
    {y : Fin 4} (hyJ : y ∉ alg2sJ2 π) (hyK : y ∉ alg2sSetK π) (hy1K : y + 1 ∉ alg2sSetK π)
    (hdy2 : disp π y = 2) (hcard : (alg2sSetK π).card = 1) : False := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < (alg2sSetK π).card)
  have haJ : a + 1 ∈ alg2sJ2 π := mem_alg2sJ2.mpr ⟨a, ha, rfl⟩
  obtain ⟨dy, hdy⟩ : ∃ d : Fin 4, y - a = d := ⟨y - a, rfl⟩
  fin_cases dy
  · exact hyK (sub_eq_zero.mp hdy ▸ ha)
  · exact hyJ (sub_eq_iff_eq_add'.mp hdy ▸ haJ)
  · have hy_eq : y = a + 2 := sub_eq_iff_eq_add'.mp hdy
    have hda : disp π a = 2 := disp_eq_two_of_mem_alg2sSetK (by omega) ha
    rw [disp_def] at hda hdy2
    have hpa : π a = a + 2 := sub_eq_iff_eq_add'.mp hda
    have hpy : π (a + 2) = a := by
      have h1 := sub_eq_iff_eq_add'.mp (hy_eq ▸ hdy2)
      rw [h1, add_assoc, show (2 : Fin 4) + 2 = 0 from by decide, add_zero]
    have hp1 : π (a + 1) = a + 3 := by
      obtain ⟨d1, hd1⟩ : ∃ d : Fin 4, π (a + 1) - a = d := ⟨_, rfl⟩
      fin_cases d1
      · have h1 : π (a + 1) = a := sub_eq_zero.mp hd1
        have hinj : a + 1 = a + 2 := π.injective (h1.trans hpy.symm)
        exact absurd (add_left_cancel hinj) (by decide)
      · exact absurd (sub_eq_iff_eq_add'.mp hd1) (hder (a + 1))
      · have h1 : π (a + 1) = a + 2 := sub_eq_iff_eq_add'.mp hd1
        exact absurd (π.injective (h1.trans hpa.symm)) (fin_add_one_ne_self (by omega) a)
      · exact sub_eq_iff_eq_add'.mp hd1
    have hp3 : π (a + 3) = a + 1 := by
      obtain ⟨d3, hd3⟩ : ∃ d : Fin 4, π (a + 3) - a = d := ⟨_, rfl⟩
      fin_cases d3
      · have h3 : π (a + 3) = a := sub_eq_zero.mp hd3
        have hinj : a + 3 = a + 2 := π.injective (h3.trans hpy.symm)
        exact absurd (add_left_cancel hinj) (by decide)
      · exact sub_eq_iff_eq_add'.mp hd3
      · have h3 : π (a + 3) = a + 2 := sub_eq_iff_eq_add'.mp hd3
        have hinj : a + 3 = a := π.injective (h3.trans hpa.symm)
        have h30 : (3 : Fin 4) = 0 := by rw [← add_sub_cancel_left a (3 : Fin 4), hinj, sub_self]
        exact absurd h30 (by decide)
      · exact absurd (sub_eq_iff_eq_add'.mp hd3) (hder (a + 3))
    apply hne
    intro i
    obtain ⟨di, hdi⟩ : ∃ d : Fin 4, i - a = d := ⟨_, rfl⟩
    fin_cases di
    · have hi : i = a := sub_eq_zero.mp hdi
      rw [hi, disp_def, hpa, add_sub_cancel_left]
    · have hi : i = a + 1 := sub_eq_iff_eq_add'.mp hdi
      rw [hi, disp_def, hp1]
      exact sub_eq_iff_eq_add'.mpr (by rw [add_assoc, show (1 : Fin 4) + 2 = 3 from by decide])
    · have hi : i = a + 2 := sub_eq_iff_eq_add'.mp hdi
      rw [hi, disp_def, hpy]
      exact sub_eq_iff_eq_add'.mpr (by
        rw [add_assoc, show (2 : Fin 4) + 2 = 0 from by decide, add_zero])
    · have hi : i = a + 3 := sub_eq_iff_eq_add'.mp hdi
      rw [hi, disp_def, hp3]
      exact sub_eq_iff_eq_add'.mpr (by rw [add_assoc, show (3 : Fin 4) + 2 = 1 from by decide])
  · have hy_eq : y = a + 3 := sub_eq_iff_eq_add'.mp hdy
    have hy1_eq : y + 1 = a := by
      rw [hy_eq, add_assoc, show (3 : Fin 4) + 1 = 0 from by decide, add_zero]
    exact hy1K (hy1_eq ▸ ha)

private theorem missed_two_absurd_of_card_eq {n : ℕ} [NeZero n] (hn : 4 ≤ n)
    {π : Equiv.Perm (Fin n)} (hder : π ∈ derangements (Fin n))
    (hne : ¬ (n = 4 ∧ ∀ i : Fin n, disp π i = 2))
    {y : Fin n} (hyL : y ∈ (alg2sJ2 π)ᶜ) (hyK : y ∉ alg2sSetK π) (hy1K : y + 1 ∉ alg2sSetK π)
    (hdy2 : disp π y = 2) (hcard : (alg2sSetK π).card = n - 3) : False := by
  have hdisj : Disjoint (alg2sSetK π) (alg2sJ2 π) := disjoint_alg2sSetK_alg2sJ2 (by omega) π
  have hJcard : (alg2sJ2 π).card = n - 3 := by rw [alg2sJ2_card, hcard]
  have hunion : (alg2sSetK π ∪ alg2sJ2 π).card = 2 * (n - 3) := by
    rw [Finset.card_union_of_disjoint hdisj, hcard, hJcard]; omega
  have hle : 2 * (n - 3) ≤ n := by
    rw [← hunion]
    simpa using (alg2sSetK π ∪ alg2sJ2 π).card_le_univ
  have hyJ : y ∉ alg2sJ2 π := Finset.mem_compl.mp hyL
  rcases (by omega : n = 6 ∨ n = 5 ∨ n = 4) with rfl | rfl | rfl
  · have huniv : alg2sSetK π ∪ alg2sJ2 π = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [hunion, Fintype.card_fin])
    have hyKJ : y ∈ alg2sSetK π ∪ alg2sJ2 π := huniv ▸ Finset.mem_univ y
    rcases Finset.mem_union.mp hyKJ with h | h
    · exact hyK h
    · exact hyJ h
  · exact missed_two_absurd_n5 hyJ hyK hy1K hcard
  · exact missed_two_absurd_n4 hder (fun h ↦ hne ⟨rfl, h⟩) hyJ hyK hy1K hdy2 hcard

/-- Derangement property for `alg2sOmega sn` when `disp sn⁻¹` contains `2`, outside the
exceptional all-`2` involution on `Fin 4`. -/
theorem alg2sOmega_mem_derangements {n : ℕ} [NeZero n] (hn : 4 ≤ n) {sn : Equiv.Perm (Fin n)}
    (hder : sn ∈ derangements (Fin n)) (h2 : ∃ i : Fin n, disp sn⁻¹ i = 2)
    (hne : ¬ (n = 4 ∧ ∀ i : Fin n, disp sn⁻¹ i = 2)) :
    alg2sOmega sn ∈ derangements (Fin n) := by
  set π := sn⁻¹
  set K := alg2sSetK π
  set J := alg2sJ2 π
  set L := Jᶜ
  set ρ := subsetPermLift L (finRotate L.card)
  have hπder : π ∈ derangements (Fin n) := fun x hx ↦ hder x (Perm.inv_eq_iff_eq.mp hx).symm
  have hsq : subsetPermLift L (finRotate L.card ^ 2) = ρ * ρ := by
    rw [sq, subsetPermLift_mul]
  intro x hx
  rw [alg2sOmega_def] at hx
  change (π * (subsetPermLift L (finRotate L.card ^ 2))⁻¹) x = x at hx
  rw [hsq, mul_inv_rev, Perm.mul_apply, Perm.mul_apply] at hx
  set y := ρ⁻¹ (ρ⁻¹ x)
  have hxy : x = ρ (ρ y) := by simp [y]
  by_cases hyL : y ∈ L
  · have hρyL : ρ y ∈ L := by
      rw [subsetPermLift_finRotate_apply_mem hyL]
      exact nextInFinset_mem L ⟨y, hyL⟩ y
    by_cases hyK : y ∈ K
    · have hρy : ρ y = y + 2 := by
        rw [subsetPermLift_finRotate_apply_mem hyL]
        exact nextInFinset_alg2sCompl_of_mem_K hn hyK
      have hy2L : y + 2 ∈ L := hρy ▸ hρyL
      have hπy : π y = y + 2 := by
        have hdy : π y - y = 2 := by
          rw [← disp_def]; exact disp_eq_two_of_mem_alg2sSetK (by omega) hyK
        exact sub_eq_iff_eq_add'.mp hdy
      have hstep : ρ (ρ y) = ρ (y + 2) := congrArg ρ hρy
      have hρρy : ρ (ρ y) = (y + 2) + 1 ∨ ρ (ρ y) = (y + 2) + 2 := by
        by_cases hy2K : y + 2 ∈ K
        · right
          rw [hstep, subsetPermLift_finRotate_apply_mem hy2L,
            nextInFinset_alg2sCompl_of_mem_K hn hy2K]
        · left
          rw [hstep, subsetPermLift_finRotate_apply_mem hy2L,
            nextInFinset_alg2sCompl_of_notMem_K hn hy2L hy2K]
      rw [hxy, hπy] at hx
      rcases hρρy with h3 | h4
      · rw [h3] at hx; exact fin_add_one_ne_self (by omega) (y + 2) hx.symm
      · rw [h4] at hx; exact fin_add_two_ne_self (by omega) (y + 2) hx.symm
    · have hρy : ρ y = y + 1 := by
        rw [subsetPermLift_finRotate_apply_mem hyL]
        exact nextInFinset_alg2sCompl_of_notMem_K hn hyL hyK
      have hy1L : y + 1 ∈ L := hρy ▸ hρyL
      have hstep : ρ (ρ y) = ρ (y + 1) := congrArg ρ hρy
      by_cases hy1K : y + 1 ∈ K
      · have hρρy : ρ (ρ y) = (y + 1) + 2 := by
          rw [hstep, subsetPermLift_finRotate_apply_mem hy1L,
            nextInFinset_alg2sCompl_of_mem_K hn hy1K]
        have hπ1 : π (y + 1) = (y + 1) + 2 := by
          have hdy : π (y + 1) - (y + 1) = 2 := by
            rw [← disp_def]; exact disp_eq_two_of_mem_alg2sSetK (by omega) hy1K
          exact sub_eq_iff_eq_add'.mp hdy
        rw [hxy, hρρy] at hx
        have := π.injective (hx.trans hπ1.symm)
        exact fin_add_one_ne_self (by omega) y this.symm
      · have hρρy : ρ (ρ y) = y + 2 := by
          rw [hstep, subsetPermLift_finRotate_apply_mem hy1L,
            nextInFinset_alg2sCompl_of_notMem_K hn hy1L hy1K, add_assoc, fin_one_add_one]
        rw [hxy, hρρy] at hx
        have hdy2 : disp π y = 2 := by rw [disp_def, hx, add_sub_cancel_left]
        have hym1K : y - 1 ∉ K := by
          intro h
          have hyJ : y ∈ J := mem_alg2sJ2.mpr ⟨y - 1, h, sub_add_cancel y 1⟩
          exact Finset.mem_compl.mp hyL hyJ
        have hcard : K.card = n - 3 := alg2sSetK_card_eq_of_missed (by omega) hyK hym1K hy1K hdy2
        exact missed_two_absurd_of_card_eq hn hπder hne hyL hyK hy1K hdy2 hcard
  · have hρy : ρ y = y := subsetPermLift_apply_notMem L (finRotate L.card) hyL
    have hρρy : ρ (ρ y) = y := by rw [hρy, hρy]
    rw [hxy, hρρy] at hx
    exact hπder y hx

/-- Full specification for the `disp`-equals-`2` offending-permutation constructor. For `4 ≤ n`
and any right-inductive strategy `S` whose top inverse `π = (S.component n le_rfl)⁻¹` has at
least one displacement entry equal to `2` (excluding `disp π = [2, 2, 2, 2]` at `n = 4`),
`ω = alg2sOmega (S.component n le_rfl)` is a derangement whose first and second guess-correct sets
equal `alg2sJ2 π`, which reaches `ω` at guess 4 (`guessSeq S ω 3 = ω`), which repeats `i + 2`
at position `i + 2` in guess 3 (`guessSeq S ω 2`) for every `i ∈ alg2sSetK π`, and which is
offending for `S`. -/
theorem alg2sOmega_spec {n : ℕ} [NeZero n] (hn : 4 ≤ n) (S : Strategy n) (hS : IsRightInductive S)
    (h2 : ∃ i : Fin n, disp (S.component n le_rfl)⁻¹ i = 2)
    (hne : ¬ (n = 4 ∧ ∀ i : Fin n, disp (S.component n le_rfl)⁻¹ i = 2)) :
    let π := (S.component n le_rfl)⁻¹
    let ω := alg2sOmega (S.component n le_rfl)
    ω ∈ derangements (Fin n) ∧
      correctPositions (guessSeq S ω 1) ω = alg2sJ2 π ∧
      correctPositions (guessSeq S ω 2) ω = alg2sJ2 π ∧
      guessSeq S ω 3 = ω ∧
      (∀ i ∈ alg2sSetK π,
        guessSeq S ω 2 (i + 2) = i + 2 ∧ i + 2 ∈ incorrectPositions (guessSeq S ω 2) ω) ∧
      IsOffending S ω := by
  intro π ω
  have hω : ω ∈ derangements (Fin n) :=
    alg2sOmega_mem_derangements hn (S.component_mem_derangements n (by omega) le_rfl) h2 hne
  have hJne : (alg2sJ2 π).Nonempty := alg2sJ2_nonempty hn h2
  have hJcard : (alg2sJ2 π).card ≤ n - 3 := alg2sJ2_card_le (by omega) π
  obtain ⟨hg1, hc1, hg2, hc2, hg3⟩ :=
    guessSeq_of_subsetPermLift_sq S hS hJne hJcard (alg2sOmega_def (S.component n le_rfl)) hω
  have hrep : ∀ i ∈ alg2sSetK π,
      guessSeq S ω 2 (i + 2) = i + 2 ∧ i + 2 ∈ incorrectPositions (guessSeq S ω 2) ω := by
    intro i hiK
    set L := (alg2sJ2 π)ᶜ
    set ρ := subsetPermLift L (finRotate L.card)
    have hiL : i ∈ L := alg2sSetK_subset_compl_alg2sJ2 (by omega) π hiK
    have hρi : ρ i = i + 2 := by
      rw [subsetPermLift_finRotate_apply_mem hiL]
      exact nextInFinset_alg2sCompl_of_mem_K hn hiK
    have hρinvi2 : ρ⁻¹ (i + 2) = i := (Perm.inv_eq_iff_eq).mpr hρi.symm
    have hg2val : guessSeq S ω 2 (i + 2) = i + 2 := by
      rw [hg2, Perm.mul_apply, hρinvi2]
      have hdy : π i - i = 2 := by
        rw [← disp_def]; exact disp_eq_two_of_mem_alg2sSetK (by omega) hiK
      exact sub_eq_iff_eq_add'.mp hdy
    have hi2L : i + 2 ∈ L := by
      rw [← hρi, subsetPermLift_mem_iff]
      exact hiL
    have hi2inc : i + 2 ∈ incorrectPositions (guessSeq S ω 2) ω := by
      rw [← compl_correctPositions, hc2]
      exact hi2L
    exact ⟨hg2val, hi2inc⟩
  have hoff : IsOffending S ω := by
    obtain ⟨i, hiK⟩ := alg2sSetK_nonempty hn h2
    obtain ⟨hg2val, hi2inc⟩ := hrep i hiK
    rw [isOffending_def]
    refine ⟨0, 2, by omega, i + 2, ?_, ?_⟩
    · rw [guessSeq_zero, Perm.one_apply]
      intro heq
      rw [mem_incorrectPositions, hg2val] at hi2inc
      exact hi2inc heq
    · rw [guessSeq_zero, Perm.one_apply, hg2val]
  exact ⟨hω, hc1, hc2, hg3, hrep, hoff⟩

/-- For `4 ≤ n`, any right-inductive strategy `S` whose top inverse has a displacement entry
equal to `2` (excluding `disp π = [2, 2, 2, 2]` at `n = 4`) has `alg2sOmega (S.component n le_rfl)`
as an offending permutation. -/
theorem alg2sOmega_isOffending {n : ℕ} [NeZero n] (hn : 4 ≤ n) (S : Strategy n)
    (hS : IsRightInductive S) (h2 : ∃ i : Fin n, disp (S.component n le_rfl)⁻¹ i = 2)
    (hne : ¬ (n = 4 ∧ ∀ i : Fin n, disp (S.component n le_rfl)⁻¹ i = 2)) :
    IsOffending S (alg2sOmega (S.component n le_rfl)) :=
  (alg2sOmega_spec hn S hS h2 hne).2.2.2.2.2

/-- Length-`4` right-inductive strategy with top component `[2, 4, 1, 3]` (1-based), i.e.,
`![1, 3, 0, 2]` on `Fin 4`. -/
def exSub2sStrategy : Strategy 4 where
  component k _ :=
    if h : k = 4 then
      Equiv.permCongr (Fin.castOrderIso h.symm).toEquiv
        ⟨![1, 3, 0, 2], ![2, 0, 3, 1],
          fun x ↦ by fin_cases x <;> rfl, fun x ↦ by fin_cases x <;> rfl⟩
    else finRotate k
  component_mem_derangements k hk _ := by
    by_cases h : k = 4
    · subst h
      intro x hx
      fin_cases x <;> simp_all
    · rw [dite_eq_right h]
      exact finRotate_mem_derangements hk

/-- `exSub2sStrategy` is right-inductive. -/
theorem exSub2sStrategy_isRightInductive : IsRightInductive exSub2sStrategy := by
  rw [isRightInductive_def]
  intro k hk
  exact dite_eq_right (by omega)

/-- The offending permutation `[4, 1, 2, 3]` (1-based) constructed by `alg2sOmega` for
`exSub2sStrategy`. -/
def exSub2sOmega : Equiv.Perm (Fin 4) :=
  alg2sOmega (exSub2sStrategy.component 4 le_rfl)

/-- `exSub2sOmega` equals `![3, 0, 1, 2]` on `Fin 4` (`[4, 1, 2, 3]` in 1-based indexing). -/
theorem exSub2sOmega_eq : ∀ i : Fin 4, exSub2sOmega i = ![3, 0, 1, 2] i := by
  set sn := exSub2sStrategy.component 4 le_rfl
  set π := sn⁻¹
  have hπ : ∀ i : Fin 4, π i = ![2, 0, 3, 1] i := fun i ↦ by fin_cases i <;> rfl
  have hK : alg2sSetK π = {0} := by decide
  have hJ : alg2sJ2 π = {1} := by rw [alg2sJ2_def, hK]; decide
  set L := (alg2sJ2 π)ᶜ
  have hL : L = {0, 2, 3} := by rw [show L = (alg2sJ2 π)ᶜ from rfl, hJ]; decide
  set ρ := subsetPermLift L (finRotate L.card)
  have h0L : (0 : Fin 4) ∈ L := by rw [hL]; decide
  have h2L : (2 : Fin 4) ∈ L := by rw [hL]; decide
  have h3L : (3 : Fin 4) ∈ L := by rw [hL]; decide
  have h1L : (1 : Fin 4) ∉ L := by rw [hL]; decide
  have hρ0 : ρ 0 = 2 := by
    rw [subsetPermLift_finRotate_apply_mem h0L]
    refine nextInFinset_eq_of_lt _ h2L (by decide) fun z hz hz0 ↦ ?_
    rw [hL] at hz; fin_cases z <;> simp_all
  have hρ2 : ρ 2 = 3 :=
    (subsetPermLift_finRotate_apply_mem h2L).trans (nextInFinset_eq_add_one (by omega) h2L h3L)
  have hρ3 : ρ 3 = 0 :=
    (subsetPermLift_finRotate_apply_mem h3L).trans (nextInFinset_eq_add_one (by omega) h3L h0L)
  have hρ1 : ρ 1 = 1 := subsetPermLift_apply_notMem L (finRotate L.card) h1L
  have hsq : subsetPermLift L (finRotate L.card ^ 2) = ρ * ρ := by rw [sq, subsetPermLift_mul]
  have hρi0 : ρ⁻¹ 0 = 3 := (Perm.inv_eq_iff_eq).mpr hρ3.symm
  have hρi1 : ρ⁻¹ 1 = 1 := (Perm.inv_eq_iff_eq).mpr hρ1.symm
  have hρi2 : ρ⁻¹ 2 = 0 := (Perm.inv_eq_iff_eq).mpr hρ0.symm
  have hρi3 : ρ⁻¹ 3 = 2 := (Perm.inv_eq_iff_eq).mpr hρ2.symm
  intro i
  rw [show exSub2sOmega = alg2sOmega sn from rfl, alg2sOmega_def]
  change (π * (subsetPermLift L (finRotate L.card ^ 2))⁻¹) i = ![3, 0, 1, 2] i
  rw [hsq, mul_inv_rev, Perm.mul_apply, Perm.mul_apply]
  fin_cases i <;> simp [hρi0, hρi1, hρi2, hρi3, hπ]

/-- `exSub2sOmega` is an offending permutation for `exSub2sStrategy`. -/
theorem exSub2s_isOffending : IsOffending exSub2sStrategy exSub2sOmega := by
  refine alg2sOmega_isOffending (by omega) exSub2sStrategy exSub2sStrategy_isRightInductive ?_ ?_
  · exact ⟨0, by decide⟩
  · rintro ⟨_, h⟩; exact absurd (h 1) (by decide)

end Alg2s

section AlgNo2s

/-- The minimum natural-number displacement value among entries with `(disp π i).val ≠ 1`,
defaulting to `0` if every entry has displacement value `1`. -/
def algNo2sMu {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ :=
  let vals := (Finset.univ.filter fun i : Fin n ↦ (disp π i).val ≠ 1).image
    fun i ↦ (disp π i).val
  if h : vals.Nonempty then vals.min' h else 0

/-- Definitional formula for `algNo2sMu`. -/
theorem algNo2sMu_def {n : ℕ} (π : Equiv.Perm (Fin n)) :
    algNo2sMu π =
      let vals := (Finset.univ.filter fun i : Fin n ↦ (disp π i).val ≠ 1).image
        fun i ↦ (disp π i).val
      if h : vals.Nonempty then vals.min' h else 0 := rfl

/-- The least index `i : Fin n` attaining `(disp π i).val = algNo2sMu π`, defaulting to `0` if
none exists. -/
def algNo2sIota {n : ℕ} [NeZero n] (π : Equiv.Perm (Fin n)) : Fin n :=
  let idxs := Finset.univ.filter fun i : Fin n ↦ (disp π i).val = algNo2sMu π
  if h : idxs.Nonempty then idxs.min' h else 0

/-- Definitional formula for `algNo2sIota`. -/
theorem algNo2sIota_def {n : ℕ} [NeZero n] (π : Equiv.Perm (Fin n)) :
    algNo2sIota π =
      let idxs := Finset.univ.filter fun i : Fin n ↦ (disp π i).val = algNo2sMu π
      if h : idxs.Nonempty then idxs.min' h else 0 := rfl

/-- The locked position set `K = {algNo2sIota π + k | 1 ≤ k < algNo2sMu π}` in the
`2`-avoiding offending-permutation construction. -/
def algNo2sSetK {n : ℕ} (π : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  if h : 0 < n then
    have : NeZero n := ⟨h.ne'⟩
    ((Finset.range (algNo2sMu π)).filter fun k : ℕ ↦ 1 ≤ k).image fun k : ℕ ↦
      algNo2sIota π + (k : Fin n)
  else ∅

/-- Characterization of `algNo2sSetK` whenever `NeZero n`. -/
theorem algNo2sSetK_eq {n : ℕ} [NeZero n] (π : Equiv.Perm (Fin n)) :
    algNo2sSetK π =
      ((Finset.range (algNo2sMu π)).filter fun k : ℕ ↦ 1 ≤ k).image fun k : ℕ ↦
        algNo2sIota π + (k : Fin n) := by
  rw [algNo2sSetK, dite_eq_left (Nat.pos_of_ne_zero (NeZero.ne n))]

/-- The offending permutation constructed from the top component `sn` when `disp sn⁻¹` avoids `2`
and contains an entry in `{3, ..., n - 2}`. -/
def algNo2sOmega {n : ℕ} (sn : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  sn⁻¹ * (subsetPermLift (algNo2sSetK sn⁻¹)ᶜ (finRotate (algNo2sSetK sn⁻¹)ᶜ.card ^ 2))⁻¹

/-- Definitional formula for `algNo2sOmega`. -/
theorem algNo2sOmega_def {n : ℕ} (sn : Equiv.Perm (Fin n)) :
    algNo2sOmega sn =
      sn⁻¹ * (subsetPermLift (algNo2sSetK sn⁻¹)ᶜ (finRotate (algNo2sSetK sn⁻¹)ᶜ.card ^ 2))⁻¹ := rfl

private theorem algNo2sMu_props {n : ℕ} [NeZero n] {π : Equiv.Perm (Fin n)}
    (hder : π ∈ derangements (Fin n)) (hno2 : ∀ i : Fin n, (disp π i).val ≠ 2)
    (hex : ∃ i : Fin n, 3 ≤ (disp π i).val ∧ (disp π i).val ≤ n - 2) :
    3 ≤ algNo2sMu π ∧ algNo2sMu π ≤ n - 2 ∧
      (disp π (algNo2sIota π)).val = algNo2sMu π ∧
      (∀ i : Fin n, (disp π i).val ≠ 1 → algNo2sMu π ≤ (disp π i).val) := by
  set s := Finset.univ.filter fun i : Fin n ↦ (disp π i).val ≠ 1
  set vals := s.image fun i ↦ (disp π i).val
  obtain ⟨i₀, hi0_ge, hi0_le⟩ := hex
  have hi0_mem : (disp π i₀).val ∈ vals :=
    Finset.mem_image.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, rfl⟩
  have hvals_ne : vals.Nonempty := ⟨_, hi0_mem⟩
  have hmu_eq : algNo2sMu π = vals.min' hvals_ne := by
    rw [algNo2sMu_def]; exact dite_eq_left hvals_ne
  have hmu_mem : algNo2sMu π ∈ vals := hmu_eq ▸ Finset.min'_mem vals hvals_ne
  obtain ⟨j, hj, hjval⟩ := Finset.mem_image.mp hmu_mem
  have hjne1 : (disp π j).val ≠ 1 := (Finset.mem_filter.mp hj).2
  have hjne0 : (disp π j).val ≠ 0 := by
    intro h0
    exact (mem_derangements_iff_disp_ne_zero π).mp hder j (Fin.ext h0)
  have hjne2 : (disp π j).val ≠ 2 := hno2 j
  have h3le : 3 ≤ algNo2sMu π := by omega
  have hle_n2 : algNo2sMu π ≤ n - 2 := by
    rw [hmu_eq]
    exact (Finset.min'_le vals _ hi0_mem).trans hi0_le
  set idxs := Finset.univ.filter fun i : Fin n ↦ (disp π i).val = algNo2sMu π
  have hidxs_ne : idxs.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjval⟩⟩
  have hiota_mem : algNo2sIota π ∈ idxs := by
    rw [algNo2sIota_def, dite_eq_left hidxs_ne]
    exact Finset.min'_mem idxs hidxs_ne
  have hiota_val : (disp π (algNo2sIota π)).val = algNo2sMu π :=
    (Finset.mem_filter.mp hiota_mem).2
  have hmin : ∀ i : Fin n, (disp π i).val ≠ 1 → algNo2sMu π ≤ (disp π i).val := by
    intro i hi1
    rw [hmu_eq]
    exact Finset.min'_le vals _
      (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi1⟩, rfl⟩)
  exact ⟨h3le, hle_n2, hiota_val, hmin⟩

private theorem mem_algNo2sSetK_iff {n : ℕ} [NeZero n] {π : Equiv.Perm (Fin n)}
    (hmu_lt : algNo2sMu π < n) (x : Fin n) :
    x ∈ algNo2sSetK π ↔ 1 ≤ (x - algNo2sIota π).val ∧ (x - algNo2sIota π).val < algNo2sMu π := by
  rw [algNo2sSetK_eq, Finset.mem_image]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [Finset.mem_filter, Finset.mem_range] at hk
    rw [add_sub_cancel_left, Fin.val_natCast, Nat.mod_eq_of_lt (hk.1.trans hmu_lt)]
    exact ⟨hk.2, hk.1⟩
  · rintro ⟨h1, hlt⟩
    refine ⟨(x - algNo2sIota π).val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, h1⟩, ?_⟩
    have hcast : ((x - algNo2sIota π).val : Fin n) = x - algNo2sIota π := by
      apply Fin.ext
      rw [Fin.val_natCast, Nat.mod_eq_of_lt (x - algNo2sIota π).isLt]
    rw [hcast, add_sub_cancel]

private theorem mem_algNo2sSetK_compl_iff {n : ℕ} [NeZero n] {π : Equiv.Perm (Fin n)}
    (hmu_lt : algNo2sMu π < n) (x : Fin n) :
    x ∈ (algNo2sSetK π)ᶜ ↔ x = algNo2sIota π ∨ algNo2sMu π ≤ (x - algNo2sIota π).val := by
  rw [Finset.mem_compl, mem_algNo2sSetK_iff hmu_lt]
  have hzero : (x - algNo2sIota π).val = 0 ↔ x = algNo2sIota π := by
    rw [← Fin.val_zero (n := n), ← Fin.ext_iff, sub_eq_zero]
  omega

private theorem algNo2sSetK_card {n : ℕ} [NeZero n] {π : Equiv.Perm (Fin n)}
    (hmu_pos : 1 ≤ algNo2sMu π) (hmu_lt : algNo2sMu π < n) :
    (algNo2sSetK π).card = algNo2sMu π - 1 := by
  rw [algNo2sSetK_eq, Finset.card_image_of_injOn]
  · have hfilt : (Finset.range (algNo2sMu π)).filter (fun k : ℕ ↦ 1 ≤ k) =
        (Finset.range (algNo2sMu π)).erase 0 := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase]
      omega
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)), Finset.card_range]
  · intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ha hb
    have hfin : (a : Fin n) = (b : Fin n) := add_left_cancel hab
    have hval := congrArg Fin.val hfin
    rw [Fin.val_natCast, Fin.val_natCast, Nat.mod_eq_of_lt (ha.1.trans hmu_lt),
      Nat.mod_eq_of_lt (hb.1.trans hmu_lt)] at hval
    exact hval

private theorem nextInFinset_algNo2sCompl_iota {n : ℕ} [NeZero n]
    {π : Equiv.Perm (Fin n)} (hmu3 : 3 ≤ algNo2sMu π) (hmu_lt : algNo2sMu π < n) :
    have hι : algNo2sIota π ∈ (algNo2sSetK π)ᶜ :=
      (mem_algNo2sSetK_compl_iff hmu_lt _).mpr (Or.inl rfl)
    nextInFinset (algNo2sSetK π)ᶜ ⟨algNo2sIota π, hι⟩ (algNo2sIota π) =
      algNo2sIota π + (algNo2sMu π : Fin n) := by
  intro hι
  set ι := algNo2sIota π
  set μ := algNo2sMu π
  have hy_sub : (ι + (μ : Fin n) - ι).val = μ := by
    rw [add_sub_cancel_left, Fin.val_natCast, Nat.mod_eq_of_lt hmu_lt]
  have hy_mem : ι + (μ : Fin n) ∈ (algNo2sSetK π)ᶜ := by
    rw [mem_algNo2sSetK_compl_iff hmu_lt]
    right
    change μ ≤ (ι + (μ : Fin n) - ι).val
    omega
  have hy_ne : ι + (μ : Fin n) ≠ ι := by
    intro h
    have hval := congrArg (fun z : Fin n ↦ (z - ι).val) h
    rw [hy_sub, sub_self, Fin.val_zero] at hval
    omega
  refine nextInFinset_eq_of_le_sub ⟨ι, hι⟩ hy_mem hy_ne fun z hz hzi ↦ ?_
  rw [hy_sub]
  rcases (mem_algNo2sSetK_compl_iff hmu_lt z).mp hz with rfl | hle
  · exact absurd rfl hzi
  · exact hle

private theorem nextInFinset_algNo2sCompl_ne_iota {n : ℕ} [NeZero n] (hn : 4 ≤ n)
    {π : Equiv.Perm (Fin n)} (hmu_lt : algNo2sMu π < n) {y : Fin n}
    (hyL : y ∈ (algNo2sSetK π)ᶜ) (hyι : y ≠ algNo2sIota π) :
    nextInFinset (algNo2sSetK π)ᶜ ⟨y, hyL⟩ y = y + 1 := by
  set ι := algNo2sIota π
  set μ := algNo2sMu π
  have hle : μ ≤ (y - ι).val := ((mem_algNo2sSetK_compl_iff hmu_lt y).mp hyL).resolve_left hyι
  have hy1L : y + 1 ∈ (algNo2sSetK π)ᶜ := by
    rw [mem_algNo2sSetK_compl_iff hmu_lt]
    have hsub : (y + 1 - ι).val = ((y - ι).val + 1) % n := by
      have : y + 1 - ι = (y - ι) + 1 := add_sub_right_comm y 1 ι
      rw [this, Fin.val_add, fin_val_one (by omega)]
    have hlt := (y - ι).isLt
    by_cases htop : (y - ι).val + 1 = n
    · left
      apply sub_eq_zero.mp
      apply Fin.ext
      rw [hsub, htop, Nat.mod_self, Fin.val_zero]
    · right
      rw [hsub, Nat.mod_eq_of_lt (by omega)]
      omega
  exact nextInFinset_eq_add_one (by omega) hyL hy1L

/-- Derangement property for `algNo2sOmega sn` when `disp sn⁻¹` avoids `2` and has an entry
in `{3, ..., n - 2}`. -/
theorem algNo2sOmega_mem_derangements {n : ℕ} [NeZero n] (hn : 4 ≤ n) {sn : Equiv.Perm (Fin n)}
    (hder : sn ∈ derangements (Fin n)) (hno2 : ∀ i : Fin n, (disp sn⁻¹ i).val ≠ 2)
    (hex : ∃ i : Fin n, 3 ≤ (disp sn⁻¹ i).val ∧ (disp sn⁻¹ i).val ≤ n - 2) :
    algNo2sOmega sn ∈ derangements (Fin n) := by
  set π := sn⁻¹
  set ι := algNo2sIota π
  set μ := algNo2sMu π
  set K := algNo2sSetK π
  set L := Kᶜ
  set ρ := subsetPermLift L (finRotate L.card)
  have hπder : π ∈ derangements (Fin n) := fun x hx ↦ hder x (Perm.inv_eq_iff_eq.mp hx).symm
  obtain ⟨hmu3, hmu_le, hiota_val, _⟩ := algNo2sMu_props hπder hno2 hex
  have hmu_lt : μ < n := by omega
  have hπι : π ι = ι + (μ : Fin n) := by
    have hdisp : disp π ι = (μ : Fin n) := by
      apply Fin.ext
      rw [hiota_val, Fin.val_natCast, Nat.mod_eq_of_lt hmu_lt]
    exact sub_eq_iff_eq_add'.mp (disp_def π ι ▸ hdisp)
  have hsq : subsetPermLift L (finRotate L.card ^ 2) = ρ * ρ := by
    rw [sq, subsetPermLift_mul]
  intro x hx
  rw [algNo2sOmega_def] at hx
  change (π * (subsetPermLift L (finRotate L.card ^ 2))⁻¹) x = x at hx
  rw [hsq, mul_inv_rev, Perm.mul_apply, Perm.mul_apply] at hx
  set y := ρ⁻¹ (ρ⁻¹ x)
  have hxy : x = ρ (ρ y) := by simp [y]
  by_cases hyL : y ∈ L
  · have hρyL : ρ y ∈ L := by
      rw [subsetPermLift_finRotate_apply_mem hyL]
      exact nextInFinset_mem L ⟨y, hyL⟩ y
    by_cases hyι : y = ι
    · have hιL : ι ∈ L := hyι ▸ hyL
      have hρy : ρ y = ι + (μ : Fin n) := by
        rw [hyι, subsetPermLift_finRotate_apply_mem hιL]
        exact nextInFinset_algNo2sCompl_iota hmu3 hmu_lt
      have hμL : ι + (μ : Fin n) ∈ L := hρy ▸ hρyL
      have hρy_ne : ι + (μ : Fin n) ≠ ι := by
        intro h
        have hval := congrArg (fun z : Fin n ↦ (z - ι).val) h
        rw [add_sub_cancel_left, sub_self, Fin.val_natCast, Nat.mod_eq_of_lt hmu_lt,
          Fin.val_zero] at hval
        omega
      have hstep : ρ (ρ y) = ρ (ι + (μ : Fin n)) := congrArg ρ hρy
      have hρρy : ρ (ρ y) = (ι + (μ : Fin n)) + 1 := by
        rw [hstep, subsetPermLift_finRotate_apply_mem hμL,
          nextInFinset_algNo2sCompl_ne_iota hn hmu_lt hμL hρy_ne]
      rw [hxy, hρρy, hyι, hπι] at hx
      exact fin_add_one_ne_self (by omega) (ι + (μ : Fin n)) hx.symm
    · have hρy : ρ y = y + 1 := by
        rw [subsetPermLift_finRotate_apply_mem hyL]
        exact nextInFinset_algNo2sCompl_ne_iota hn hmu_lt hyL hyι
      have hy1L : y + 1 ∈ L := hρy ▸ hρyL
      have hstep : ρ (ρ y) = ρ (y + 1) := congrArg ρ hρy
      by_cases hy1ι : y + 1 = ι
      · have hιL : ι ∈ L := hy1ι ▸ hy1L
        have hρρy : ρ (ρ y) = ι + (μ : Fin n) := by
          rw [hstep, hy1ι, subsetPermLift_finRotate_apply_mem hιL]
          exact nextInFinset_algNo2sCompl_iota hmu3 hmu_lt
        rw [hxy, hρρy, ← hπι] at hx
        exact hyι (π.injective hx)
      · have hρρy : ρ (ρ y) = y + 2 := by
          rw [hstep, subsetPermLift_finRotate_apply_mem hy1L,
            nextInFinset_algNo2sCompl_ne_iota hn hmu_lt hy1L hy1ι, add_assoc, fin_one_add_one]
        rw [hxy, hρρy] at hx
        have hdy2 : disp π y = 2 := by rw [disp_def, hx, add_sub_cancel_left]
        have hval2 : (disp π y).val = 2 := by rw [hdy2, fin_val_two (by omega)]
        exact hno2 y hval2
  · have hρy : ρ y = y := subsetPermLift_apply_notMem L (finRotate L.card) hyL
    have hρρy : ρ (ρ y) = y := by rw [hρy, hρy]
    rw [hxy, hρρy] at hx
    exact hπder y hx

/-- Full specification for the `2`-avoiding offending-permutation constructor. For `4 ≤ n` and
any right-inductive strategy `S` whose top inverse `π = (S.component n le_rfl)⁻¹` avoids
displacement value `2` and has at least one entry in `{3, ..., n - 2}`,
`ω = algNo2sOmega (S.component n le_rfl)` is a derangement whose first and second guess-correct
sets equal `algNo2sSetK π`, which reaches `ω` at guess 4 (`guessSeq S ω 3 = ω`), which repeats
`ι + (μ : Fin n)` in guess 3 (`guessSeq S ω 2`), and which is offending for `S`. -/
theorem algNo2sOmega_spec {n : ℕ} [NeZero n] (hn : 4 ≤ n) (S : Strategy n)
    (hS : IsRightInductive S)
    (hno2 : ∀ i : Fin n, (disp (S.component n le_rfl)⁻¹ i).val ≠ 2)
    (hex : ∃ i : Fin n,
      3 ≤ (disp (S.component n le_rfl)⁻¹ i).val ∧
      (disp (S.component n le_rfl)⁻¹ i).val ≤ n - 2) :
    let π := (S.component n le_rfl)⁻¹
    let μ := algNo2sMu π
    let ι := algNo2sIota π
    let K := algNo2sSetK π
    let ω := algNo2sOmega (S.component n le_rfl)
    ω ∈ derangements (Fin n) ∧
      correctPositions (guessSeq S ω 1) ω = K ∧
      correctPositions (guessSeq S ω 2) ω = K ∧
      guessSeq S ω 3 = ω ∧
      guessSeq S ω 2 (ι + (μ : Fin n)) = ι + (μ : Fin n) ∧
      (ι + (μ : Fin n)) ∈ incorrectPositions (guessSeq S ω 2) ω ∧
      IsOffending S ω := by
  intro π μ ι K ω
  have hπder : π ∈ derangements (Fin n) := by
    have hder := S.component_mem_derangements n (by omega) le_rfl
    intro x hx; exact hder x (Perm.inv_eq_iff_eq.mp hx).symm
  have hω : ω ∈ derangements (Fin n) :=
    algNo2sOmega_mem_derangements hn (S.component_mem_derangements n (by omega) le_rfl) hno2 hex
  obtain ⟨hmu3, hmu_le, hiota_val, _⟩ := algNo2sMu_props hπder hno2 hex
  have hmu_lt : μ < n := by omega
  have hKcard : K.card = μ - 1 := algNo2sSetK_card (by omega) hmu_lt
  have hKne : K.Nonempty := Finset.card_pos.mp (by omega)
  have hKle : K.card ≤ n - 3 := by omega
  obtain ⟨hg1, hc1, hg2, hc2, hg3⟩ :=
    guessSeq_of_subsetPermLift_sq S hS hKne hKle (algNo2sOmega_def (S.component n le_rfl)) hω
  set L := Kᶜ
  set ρ := subsetPermLift L (finRotate L.card)
  have hιL : ι ∈ L := (mem_algNo2sSetK_compl_iff hmu_lt ι).mpr (Or.inl rfl)
  have hρι : ρ ι = ι + (μ : Fin n) := by
    rw [subsetPermLift_finRotate_apply_mem hιL]
    exact nextInFinset_algNo2sCompl_iota hmu3 hmu_lt
  have hρinv : ρ⁻¹ (ι + (μ : Fin n)) = ι := (Perm.inv_eq_iff_eq).mpr hρι.symm
  have hπι : π ι = ι + (μ : Fin n) := by
    have hdisp : disp π ι = (μ : Fin n) := by
      apply Fin.ext
      rw [hiota_val, Fin.val_natCast, Nat.mod_eq_of_lt hmu_lt]
    exact sub_eq_iff_eq_add'.mp (disp_def π ι ▸ hdisp)
  have hg2val : guessSeq S ω 2 (ι + (μ : Fin n)) = ι + (μ : Fin n) := by
    rw [hg2, Perm.mul_apply, hρinv, hπι]
  have hinc : (ι + (μ : Fin n)) ∈ incorrectPositions (guessSeq S ω 2) ω := by
    rw [← compl_correctPositions, hc2, ← hρι, subsetPermLift_mem_iff]
    exact hιL
  have hoff : IsOffending S ω := by
    rw [isOffending_def]
    refine ⟨0, 2, by omega, ι + (μ : Fin n), ?_, ?_⟩
    · rw [guessSeq_zero, Perm.one_apply]
      intro heq
      rw [mem_incorrectPositions, hg2val] at hinc
      exact hinc heq
    · rw [guessSeq_zero, Perm.one_apply, hg2val]
  exact ⟨hω, hc1, hc2, hg3, hg2val, hinc, hoff⟩

/-- For `4 ≤ n`, any right-inductive strategy `S` whose top inverse avoids displacement value `2`
and contains an entry in `{3, ..., n - 2}` has `algNo2sOmega (S.component n le_rfl)` as an
offending permutation. -/
theorem algNo2sOmega_isOffending {n : ℕ} (hn : 4 ≤ n) (S : Strategy n)
    (hS : IsRightInductive S)
    (hno2 : ∀ i : Fin n, (disp (S.component n le_rfl)⁻¹ i).val ≠ 2)
    (hex : ∃ i : Fin n,
      3 ≤ (disp (S.component n le_rfl)⁻¹ i).val ∧
      (disp (S.component n le_rfl)⁻¹ i).val ≤ n - 2) :
    IsOffending S (algNo2sOmega (S.component n le_rfl)) := by
  have : NeZero n := ⟨by omega⟩
  exact (algNo2sOmega_spec hn S hS hno2 hex).2.2.2.2.2.2

/-- Length-`6` right-inductive strategy with top component `[3, 4, 6, 5, 1, 2]` (1-based), i.e.,
`![2, 3, 5, 4, 0, 1]` on `Fin 6`. -/
def exNo2sStrategy : Strategy 6 where
  component k _ :=
    if h : k = 6 then
      Equiv.permCongr (Fin.castOrderIso h.symm).toEquiv
        ⟨![2, 3, 5, 4, 0, 1], ![4, 5, 0, 1, 3, 2],
          fun x ↦ by fin_cases x <;> rfl, fun x ↦ by fin_cases x <;> rfl⟩
    else finRotate k
  component_mem_derangements k hk _ := by
    by_cases h : k = 6
    · subst h
      intro x hx
      fin_cases x <;> simp_all
    · rw [dite_eq_right h]
      exact finRotate_mem_derangements hk

/-- `exNo2sStrategy` is right-inductive. -/
theorem exNo2sStrategy_isRightInductive : IsRightInductive exNo2sStrategy := by
  rw [isRightInductive_def]
  intro k hk
  exact dite_eq_right (by omega)

/-- The offending permutation `[5, 6, 4, 3, 1, 2]` (1-based) constructed by `algNo2sOmega` for
`exNo2sStrategy`. -/
def exNo2sOmega : Equiv.Perm (Fin 6) :=
  algNo2sOmega (exNo2sStrategy.component 6 le_rfl)

/-- `exNo2sOmega` equals `![4, 5, 3, 2, 0, 1]` on `Fin 6` (`[5, 6, 4, 3, 1, 2]` in 1-based
indexing). -/
theorem exNo2sOmega_eq : ∀ i : Fin 6, exNo2sOmega i = ![4, 5, 3, 2, 0, 1] i := by
  set sn := exNo2sStrategy.component 6 le_rfl
  set π := sn⁻¹
  have hπ : ∀ i : Fin 6, π i = ![4, 5, 0, 1, 3, 2] i := fun i ↦ by fin_cases i <;> rfl
  have hno2 : ∀ i : Fin 6, (disp π i).val ≠ 2 := fun i ↦ by fin_cases i <;> decide
  have hex : ∃ i : Fin 6, 3 ≤ (disp π i).val ∧ (disp π i).val ≤ 6 - 2 :=
    ⟨5, by decide, by decide⟩
  have hπder : π ∈ derangements (Fin 6) := fun i hi ↦ by fin_cases i <;> simp_all
  have hmu : algNo2sMu π = 3 := by
    obtain ⟨h3, _, _, hmin⟩ := algNo2sMu_props hπder hno2 hex
    have hle : algNo2sMu π ≤ (disp π 5).val := hmin 5 (by decide)
    have h5 : (disp π 5).val = 3 := by decide
    omega
  have hiota : algNo2sIota π = 5 := by
    obtain ⟨_, _, hval, _⟩ := algNo2sMu_props hπder hno2 hex
    rw [hmu] at hval
    have hne0 : algNo2sIota π ≠ 0 := fun h ↦ by rw [h] at hval; exact absurd hval (by decide)
    have hne1 : algNo2sIota π ≠ 1 := fun h ↦ by rw [h] at hval; exact absurd hval (by decide)
    have hne2 : algNo2sIota π ≠ 2 := fun h ↦ by rw [h] at hval; exact absurd hval (by decide)
    have hne3 : algNo2sIota π ≠ 3 := fun h ↦ by rw [h] at hval; exact absurd hval (by decide)
    have hne4 : algNo2sIota π ≠ 4 := fun h ↦ by rw [h] at hval; exact absurd hval (by decide)
    have hlt := (algNo2sIota π).isLt
    apply Fin.ext
    by_contra h5
    have hcases : (algNo2sIota π).val = 0 ∨ (algNo2sIota π).val = 1 ∨
        (algNo2sIota π).val = 2 ∨ (algNo2sIota π).val = 3 ∨ (algNo2sIota π).val = 4 := by omega
    rcases hcases with h | h | h | h | h
    · exact hne0 (Fin.ext h)
    · exact hne1 (Fin.ext h)
    · exact hne2 (Fin.ext h)
    · exact hne3 (Fin.ext h)
    · exact hne4 (Fin.ext h)
  have hK : algNo2sSetK π = {0, 1} := by rw [algNo2sSetK_eq, hmu, hiota]; decide
  set L := (algNo2sSetK π)ᶜ
  have hL : L = {2, 3, 4, 5} := by rw [show L = (algNo2sSetK π)ᶜ from rfl, hK]; decide
  set ρ := subsetPermLift L (finRotate L.card)
  have h2L : (2 : Fin 6) ∈ L := by rw [hL]; decide
  have h3L : (3 : Fin 6) ∈ L := by rw [hL]; decide
  have h4L : (4 : Fin 6) ∈ L := by rw [hL]; decide
  have h5L : (5 : Fin 6) ∈ L := by rw [hL]; decide
  have h0L : (0 : Fin 6) ∉ L := by rw [hL]; decide
  have h1L : (1 : Fin 6) ∉ L := by rw [hL]; decide
  have hρ0 : ρ 0 = 0 := subsetPermLift_apply_notMem L (finRotate L.card) h0L
  have hρ1 : ρ 1 = 1 := subsetPermLift_apply_notMem L (finRotate L.card) h1L
  have hρ2 : ρ 2 = 3 :=
    (subsetPermLift_finRotate_apply_mem h2L).trans (nextInFinset_eq_add_one (by omega) h2L h3L)
  have hρ3 : ρ 3 = 4 :=
    (subsetPermLift_finRotate_apply_mem h3L).trans (nextInFinset_eq_add_one (by omega) h3L h4L)
  have hρ4 : ρ 4 = 5 :=
    (subsetPermLift_finRotate_apply_mem h4L).trans (nextInFinset_eq_add_one (by omega) h4L h5L)
  have hρ5 : ρ 5 = 2 := by
    have hιL : algNo2sIota π ∈ L := hiota.symm ▸ h5L
    have hstep : ρ 5 = ρ (algNo2sIota π) := congrArg ρ hiota.symm
    rw [hstep, subsetPermLift_finRotate_apply_mem hιL,
      nextInFinset_algNo2sCompl_iota (by omega) (by omega), hiota, hmu]
    decide
  have hsq : subsetPermLift L (finRotate L.card ^ 2) = ρ * ρ := by rw [sq, subsetPermLift_mul]
  have hρi0 : ρ⁻¹ 0 = 0 := (Perm.inv_eq_iff_eq).mpr hρ0.symm
  have hρi1 : ρ⁻¹ 1 = 1 := (Perm.inv_eq_iff_eq).mpr hρ1.symm
  have hρi2 : ρ⁻¹ 2 = 5 := (Perm.inv_eq_iff_eq).mpr hρ5.symm
  have hρi3 : ρ⁻¹ 3 = 2 := (Perm.inv_eq_iff_eq).mpr hρ2.symm
  have hρi4 : ρ⁻¹ 4 = 3 := (Perm.inv_eq_iff_eq).mpr hρ3.symm
  have hρi5 : ρ⁻¹ 5 = 4 := (Perm.inv_eq_iff_eq).mpr hρ4.symm
  intro i
  rw [show exNo2sOmega = algNo2sOmega sn from rfl, algNo2sOmega_def]
  change (π * (subsetPermLift L (finRotate L.card ^ 2))⁻¹) i = ![4, 5, 3, 2, 0, 1] i
  rw [hsq, mul_inv_rev, Perm.mul_apply, Perm.mul_apply]
  fin_cases i <;> simp [hρi0, hρi1, hρi2, hρi3, hρi4, hρi5, hπ]

/-- `exNo2sOmega` is an offending permutation for `exNo2sStrategy`. -/
theorem exNo2s_isOffending : IsOffending exNo2sStrategy exNo2sOmega := by
  refine algNo2sOmega_isOffending (by omega) exNo2sStrategy exNo2sStrategy_isRightInductive ?_ ?_
  · intro i; fin_cases i <;> decide
  · exact ⟨5, by decide, by decide⟩

end AlgNo2s

end Papers.arxiv_2601_05971
