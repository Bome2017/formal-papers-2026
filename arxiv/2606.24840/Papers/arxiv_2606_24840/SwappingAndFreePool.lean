module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga Azenhas, "The inverse reduction map in
   the quantum Littlewood-Richardson bijection", arXiv:2606.24840,
   https://arxiv.org/abs/2606.24840v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Young.SymplecticColumnReduction
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.TFAE

/-!
# Parity-Swapping Equivalence and Free Complement Pool

This module formalizes the parity-swapping equivalence and the free
complement pool `W = [2n] \ (a ∪ s(a))` from Sections 2.2 and 3.2 of Olga Azenhas, *The inverse
reduction map in the quantum Littlewood-Richardson bijection* (`arXiv:2606.24840v2`), under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Swapping lemma**: `NoOddEvenPair`, `lem_swapping_tfae`,
  `lem_swapping_colList_tfae`, and individual pairwise equivalences linking disjointness under
  `Nat.paritySwap`, step lower bounds at odd and even entries, parity case bounds, and
  consecutive interval characterizations.
- **Free complement pool `W = [2n] \ (a ∪ s(a))`**: `freePool`, `freePoolPairs`,
  `freePool_eq_flatMap_pairs`, `mem_freePoolPairs_spec`, `length_freePool_eq_two_mul_pairs`,
  `even_length_freePool`, `mem_freePool_paritySwap_iff`,
  `mem_take_two_mul_freePool_paritySwap_iff`, `length_freePool_eq_general`,
  `two_mul_sub_two_mul_le_length_freePool`, `length_freePool_eq_of_noOddEvenPair`, and
  `freePool_witness_one_three`.
-/

@[expose] public section

namespace Papers.arxiv_2606_24840

open TauCeti Young

/-- Involutivity of `Nat.paritySwap` on arbitrary natural numbers (fixing `0` as `0`). -/
theorem paritySwap_involutive_nat (x : ℕ) :
    Nat.paritySwap (Nat.paritySwap x) = x := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  · exact Nat.paritySwap_involutive_of_pos hx

private theorem pairwise_lt_range'_one (m : ℕ) :
    (List.range' 1 m).Pairwise (· < ·) :=
  List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ by simp; omega

/-! ### 1. The parity-swapping equivalence (`lem:swapping`) -/

/-- A column list `a` avoids parity-swap pairs (`NoOddEvenPair a`) when no element `x ∈ a` has
its parity-swapped partner `Nat.paritySwap x` also in `a`. -/
def NoOddEvenPair (a : List ℕ) : Prop :=
  ∀ x ∈ a, Nat.paritySwap x ∉ a

/-- Definitional characterization of `NoOddEvenPair`. -/
theorem noOddEvenPair_def (a : List ℕ) :
    NoOddEvenPair a ↔ ∀ x ∈ a, Nat.paritySwap x ∉ a := Iff.rfl

/-- Characterization of `NoOddEvenPair`. -/
@[simp, grind =]
theorem noOddEvenPair_iff {a : List ℕ} :
    NoOddEvenPair a ↔ ∀ x ∈ a, Nat.paritySwap x ∉ a := Iff.rfl

/-- Decidability of `NoOddEvenPair`. -/
instance instDecidablePredNoOddEvenPair : DecidablePred NoOddEvenPair :=
  fun a ↦ inferInstanceAs (Decidable (∀ x ∈ a, Nat.paritySwap x ∉ a))

/-- The empty list satisfies `NoOddEvenPair`. -/
theorem noOddEvenPair_nil : NoOddEvenPair [] := fun _ hx ↦ absurd hx (by simp)

/-- Any singleton positive list `[x]` satisfies `NoOddEvenPair`. -/
theorem noOddEvenPair_singleton {x : ℕ} (hx : 1 ≤ x) : NoOddEvenPair [x] := by
  intro y hy hswap
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy hswap
  subst hy
  exact Nat.paritySwap_ne_self_of_pos hx hswap

/-- Any sublist of a list satisfying `NoOddEvenPair` also satisfies `NoOddEvenPair`. -/
theorem NoOddEvenPair.sublist {a b : List ℕ} (hsub : a.Sublist b) (hb : NoOddEvenPair b) :
    NoOddEvenPair a := fun x hx hswap ↦
  hb x (hsub.subset hx) (hsub.subset hswap)

/-- Equivalence of `NoOddEvenPair a` with indexed parity-swap non-membership. -/
theorem noOddEvenPair_iff_forall_getElem {a : List ℕ} :
    NoOddEvenPair a ↔ ∀ i (hi : i < a.length), Nat.paritySwap a[i] ∉ a := by
  constructor
  · intro h i hi; exact h a[i] (List.getElem_mem hi)
  · intro h x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    exact h i hi

/-- Equivalence of `NoOddEvenPair a` with disjointness of `a` and `s(a)`. -/
theorem noOddEvenPair_iff_disjoint {a : List ℕ} :
    NoOddEvenPair a ↔ Disjoint a.toFinset (a.map Nat.paritySwap).toFinset := by
  rw [Finset.disjoint_left]
  constructor
  · intro h y hya hymap
    simp only [List.mem_toFinset, List.mem_map] at hya hymap
    obtain ⟨x, hxa, rfl⟩ := hymap
    exact h x hxa hya
  · intro h x hxa hswap
    exact h (by simpa using hswap) (by simpa using ⟨x, hxa, rfl⟩)

/-- Characterization of `NoOddEvenPair a` in terms of list membership disjointness. -/
theorem noOddEvenPair_iff_mem_map_disjoint {a : List ℕ} :
    NoOddEvenPair a ↔ ∀ x, ¬ (x ∈ a ∧ x ∈ a.map Nat.paritySwap) := by
  rw [noOddEvenPair_iff_disjoint, Finset.disjoint_left]
  simp only [List.mem_toFinset, not_and]

/-- For odd `x`, `y - x ≥ 2` is equivalent to `Nat.paritySwap x + 1 ≤ y`. -/
theorem odd_sub_ge_two_iff_paritySwap_add_one_le {x y : ℕ} (hx : ¬ Even x) :
    y - x ≥ 2 ↔ Nat.paritySwap x + 1 ≤ y := by
  rw [Nat.paritySwap_apply_odd hx]; omega

/-- For positive even `y`, `y - x ≥ 2` is equivalent to `x + 1 ≤ Nat.paritySwap y`. -/
theorem even_sub_ge_two_iff_add_one_le_paritySwap {x y : ℕ} (hy : Even y) (hpos : 1 ≤ y) :
    y - x ≥ 2 ↔ x + 1 ≤ Nat.paritySwap y := by
  rw [Nat.paritySwap_apply_even hy]; omega

private theorem succ_idx_of_getElem_add_one {a : List ℕ} (ha : a.Pairwise (· < ·))
    {i j : ℕ} (hi : i < a.length) (hj : j < a.length) (heq : a[i] + 1 = a[j]) :
    j = i + 1 := by
  have hij : i < j := by
    by_contra hge
    rcases eq_or_lt_of_le (show j ≤ i by omega) with rfl | hlt
    · omega
    · have := (List.pairwise_iff_getElem.mp ha) j i hj hi hlt; omega
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hij) with heq' | hlt
  · exact heq'.symm
  · have h1 := (List.pairwise_iff_getElem.mp ha) i (i + 1) hi (by omega) (Nat.lt_succ_self i)
    have h2 := (List.pairwise_iff_getElem.mp ha) (i + 1) j (by omega) hj hlt
    omega

/-- Equivalence of `NoOddEvenPair a` with step `≥ 2` after odd entries. -/
theorem noOddEvenPair_iff_odd_step {a : List ℕ} (ha : a.Pairwise (· < ·))
    (hpos : ∀ x ∈ a, 1 ≤ x) :
    NoOddEvenPair a ↔ ∀ i (hi : i + 1 < a.length), ¬ Even a[i] → a[i + 1] - a[i] ≥ 2 := by
  constructor
  · intro h i hi hodd
    have hlt := (List.pairwise_iff_getElem.mp ha) i (i + 1) (by omega) hi (Nat.lt_succ_self i)
    have hnot := h a[i] (List.getElem_mem (by omega))
    rw [Nat.paritySwap_apply_odd hodd] at hnot
    have hne : a[i + 1] ≠ a[i] + 1 := fun heq ↦ hnot (heq ▸ List.getElem_mem hi)
    omega
  · intro h x hx hswap
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem hswap
    have hxi_pos : 1 ≤ a[i] := hpos _ hx
    by_cases he : Even a[i]
    · rw [Nat.paritySwap_apply_even he] at hj_eq
      have he_j : ¬ Even a[j] := by
        intro hej
        have he_i : ¬ Even (a[j] + 1) := Nat.even_add_one.not.mpr (not_not.mpr hej)
        exact he_i (by rw [show a[j] + 1 = a[i] by omega]; exact he)
      have hisucc := succ_idx_of_getElem_add_one ha hj hi (by omega)
      subst hisucc
      have hstep := h j hi he_j
      omega
    · rw [Nat.paritySwap_apply_odd he] at hj_eq
      have hjsucc := succ_idx_of_getElem_add_one ha hi hj hj_eq.symm
      subst hjsucc
      have hstep := h i hj he
      omega

/-- Parity-swap inequality form of `noOddEvenPair_iff_odd_step`. -/
theorem noOddEvenPair_iff_odd_step_paritySwap {a : List ℕ} (ha : a.Pairwise (· < ·))
    (hpos : ∀ x ∈ a, 1 ≤ x) :
    NoOddEvenPair a ↔
      ∀ i (hi : i + 1 < a.length), ¬ Even a[i] → Nat.paritySwap a[i] + 1 ≤ a[i + 1] := by
  rw [noOddEvenPair_iff_odd_step ha hpos]
  exact forall_congr' fun i ↦ forall_congr' fun hi ↦ forall_congr' fun hodd ↦
    odd_sub_ge_two_iff_paritySwap_add_one_le hodd

/-- Equivalence of `NoOddEvenPair a` with step `≥ 2` before even entries. -/
theorem noOddEvenPair_iff_even_pred_step {a : List ℕ} (ha : a.Pairwise (· < ·))
    (hpos : ∀ x ∈ a, 1 ≤ x) :
    NoOddEvenPair a ↔
      ∀ i (hi0 : 0 < i) (hi : i < a.length), Even a[i] → a[i] - a[i - 1] ≥ 2 := by
  constructor
  · intro h i hi0 hi heven
    have hlt := (List.pairwise_iff_getElem.mp ha) (i - 1) i (by omega) hi (by omega)
    have hnot := h a[i] (List.getElem_mem hi)
    have hpos_i : 1 ≤ a[i] := hpos _ (List.getElem_mem hi)
    rw [Nat.paritySwap_apply_even heven] at hnot
    have hne : a[i - 1]'(by omega) ≠ a[i] - 1 :=
      fun heq ↦ hnot (heq ▸ List.getElem_mem (by omega))
    omega
  · intro h x hx hswap
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem hswap
    have hpos_i : 1 ≤ a[i] := hpos _ hx
    by_cases he : Even a[i]
    · rw [Nat.paritySwap_apply_even he] at hj_eq
      have hisucc := succ_idx_of_getElem_add_one ha hj hi (by omega)
      subst hisucc
      have hstep := h (j + 1) (Nat.succ_pos j) hi he
      simp only [Nat.add_sub_cancel] at hstep
      omega
    · rw [Nat.paritySwap_apply_odd he] at hj_eq
      have he_j : Even a[j] := by rw [hj_eq, Nat.even_add_one]; exact he
      have hjsucc := succ_idx_of_getElem_add_one ha hi hj hj_eq.symm
      subst hjsucc
      have hstep := h (i + 1) (Nat.succ_pos i) hj he_j
      simp only [Nat.add_sub_cancel] at hstep
      omega

/-- Parity-swap inequality form of `noOddEvenPair_iff_even_pred_step`. -/
theorem noOddEvenPair_iff_even_pred_step_paritySwap {a : List ℕ} (ha : a.Pairwise (· < ·))
    (hpos : ∀ x ∈ a, 1 ≤ x) :
    NoOddEvenPair a ↔
      ∀ i (hi0 : 0 < i) (hi : i < a.length), Even a[i] →
        a[i - 1] + 1 ≤ Nat.paritySwap a[i] := by
  rw [noOddEvenPair_iff_even_pred_step ha hpos]
  exact forall_congr' fun i ↦ forall_congr' fun hi0 ↦ forall_congr' fun hi ↦
    forall_congr' fun heven ↦
      even_sub_ge_two_iff_add_one_le_paritySwap heven (hpos _ (List.getElem_mem hi))

/-- Equivalence of `NoOddEvenPair a` with the three-way parity gap condition. -/
theorem noOddEvenPair_iff_parity_cases {a : List ℕ} (ha : a.Pairwise (· < ·))
    (hpos : ∀ x ∈ a, 1 ≤ x) :
    NoOddEvenPair a ↔
      ∀ i (hi : i + 1 < a.length),
        (¬ Even a[i] → Even a[i + 1] → a[i + 1] - a[i] ≥ 3) ∧
        ((¬ Even a[i] ∧ ¬ Even a[i + 1] ∨ Even a[i] ∧ Even a[i + 1]) →
          a[i + 1] - a[i] ≥ 2) ∧
        (Even a[i] → ¬ Even a[i + 1] → a[i + 1] - a[i] ≥ 1) := by
  rw [noOddEvenPair_iff_odd_step ha hpos]
  constructor
  · intro h i hi
    have hlt := (List.pairwise_iff_getElem.mp ha) i (i + 1) (by omega) hi (Nat.lt_succ_self i)
    refine ⟨fun hodd heven ↦ ?_, fun hsame ↦ ?_, fun _ _ ↦ by omega⟩
    · have h2 := h i hi hodd
      have hne : a[i + 1] ≠ a[i] + 2 := fun heq ↦ by
        rw [heq, Nat.even_add] at heven
        exact hodd (heven.mpr (by decide))
      omega
    · rcases hsame with ⟨ho1, ho2⟩ | ⟨he1, he2⟩
      · have hne : a[i + 1] ≠ a[i] + 1 :=
          fun heq ↦ ho2 (heq ▸ Nat.even_add_one.mpr ho1)
        omega
      · have hne : a[i + 1] ≠ a[i] + 1 :=
          fun heq ↦ (Nat.even_add_one.mp (heq ▸ he2)) he1
        omega
  · intro h i hi hodd
    rcases h i hi with ⟨h1, h2, _⟩
    by_cases he : Even a[i + 1]
    · have := h1 hodd he; omega
    · exact h2 (Or.inl ⟨hodd, he⟩)

private theorem range'_sublist_of_noOddEvenPair {a : List ℕ} (hno : NoOddEvenPair a) :
    ∀ x y : ℕ, x ≤ y → (List.range' x (y - x + 1)).Sublist a →
      x = y ∨ (Even x ∧ y = x + 1 ∧ ¬ Even y) := by
  intro x y hxy hsub
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact Or.inl rfl
  · right
    have hx_mem : x ∈ a := hsub.subset (List.mem_range'.mpr ⟨0, by omega, by simp⟩)
    have hx1_mem : x + 1 ∈ a := hsub.subset (List.mem_range'.mpr ⟨1, by omega, by omega⟩)
    by_cases hxe : Even x
    · have hy : y = x + 1 := by
        by_contra hne
        have hx2_mem : x + 2 ∈ a := hsub.subset (List.mem_range'.mpr ⟨2, by omega, by omega⟩)
        have hx1_odd : ¬ Even (x + 1) := by rwa [Nat.even_add_one, not_not]
        have hswap := hno (x + 1) hx1_mem
        rw [Nat.paritySwap_apply_odd hx1_odd] at hswap
        exact hswap hx2_mem
      exact ⟨hxe, hy, fun he1 ↦ (Nat.even_add_one.mp (hy ▸ he1)) hxe⟩
    · exfalso
      have hswap := hno x hx_mem
      rw [Nat.paritySwap_apply_odd hxe] at hswap
      exact hswap hx1_mem

private theorem odd_step_of_range'_isInfix {a : List ℕ} (ha : a.Pairwise (· < ·))
    (h : ∀ x y : ℕ, x ≤ y → (List.range' x (y - x + 1)).IsInfix a →
      x = y ∨ (Even x ∧ y = x + 1 ∧ ¬ Even y)) :
    ∀ i (hi : i + 1 < a.length), ¬ Even a[i] → a[i + 1] - a[i] ≥ 2 := by
  intro i hi hodd
  have hlt := (List.pairwise_iff_getElem.mp ha) i (i + 1) (by omega) hi (Nat.lt_succ_self i)
  by_contra hstep
  have hsucc : a[i + 1] = a[i] + 1 := by omega
  have hrange : List.range' a[i] (a[i + 1] - a[i] + 1) = [a[i], a[i + 1]] := by
    rw [hsucc, show a[i] + 1 - a[i] + 1 = 2 by omega]; simp [List.range']
  have hinf : [a[i], a[i + 1]].IsInfix a := by
    refine ⟨a.take i, a.drop (i + 2), ?_⟩
    have h1 : a.take (i + 2) = a.take i ++ [a[i], a[i + 1]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some,
        List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some,
        List.append_assoc, List.singleton_append]
    rw [← h1, List.take_append_drop]
  rw [← hrange] at hinf
  rcases h a[i] a[i + 1] hlt.le hinf with heq | ⟨heven, _⟩
  · omega
  · exact hodd heven

/-- Equivalence of `NoOddEvenPair a` with the interval-sublist condition. -/
theorem noOddEvenPair_iff_range'_sublist {a : List ℕ} (ha : a.Pairwise (· < ·))
    (hpos : ∀ x ∈ a, 1 ≤ x) :
    NoOddEvenPair a ↔
      ∀ x y : ℕ, x ≤ y → (List.range' x (y - x + 1)).Sublist a →
        x = y ∨ (Even x ∧ y = x + 1 ∧ ¬ Even y) :=
  ⟨range'_sublist_of_noOddEvenPair,
    fun h ↦ (noOddEvenPair_iff_odd_step ha hpos).mpr
      (odd_step_of_range'_isInfix ha fun x y hxy hinf ↦ h x y hxy hinf.sublist)⟩

/-- Equivalence of `NoOddEvenPair a` with the interval-factor condition. -/
theorem noOddEvenPair_iff_range'_isInfix {a : List ℕ} (ha : a.Pairwise (· < ·))
    (hpos : ∀ x ∈ a, 1 ≤ x) :
    NoOddEvenPair a ↔
      ∀ x y : ℕ, x ≤ y → (List.range' x (y - x + 1)).IsInfix a →
        x = y ∨ (Even x ∧ y = x + 1 ∧ ¬ Even y) :=
  ⟨fun hno x y hxy hinf ↦ range'_sublist_of_noOddEvenPair hno x y hxy hinf.sublist,
    fun h ↦ (noOddEvenPair_iff_odd_step ha hpos).mpr (odd_step_of_range'_isInfix ha h)⟩

/-- **Swapping equivalence**: all six characterizations of avoiding parity-swap pairs are
pairwise equivalent for every strictly increasing positive column `a`. -/
theorem lem_swapping_tfae {a : List ℕ} (ha : a.Pairwise (· < ·)) (hpos : ∀ x ∈ a, 1 ≤ x) :
    List.TFAE
      [ ∀ i (hi : i < a.length), Nat.paritySwap a[i] ∉ a,
        Disjoint a.toFinset (a.map Nat.paritySwap).toFinset,
        ∀ i (hi : i + 1 < a.length), ¬ Even a[i] → a[i + 1] - a[i] ≥ 2,
        ∀ i (hi0 : 0 < i) (hi : i < a.length), Even a[i] → a[i] - a[i - 1] ≥ 2,
        ∀ i (hi : i + 1 < a.length),
          (¬ Even a[i] → Even a[i + 1] → a[i + 1] - a[i] ≥ 3) ∧
          ((¬ Even a[i] ∧ ¬ Even a[i + 1] ∨ Even a[i] ∧ Even a[i + 1]) →
            a[i + 1] - a[i] ≥ 2) ∧
          (Even a[i] → ¬ Even a[i + 1] → a[i + 1] - a[i] ≥ 1),
        ∀ x y : ℕ, x ≤ y → (List.range' x (y - x + 1)).IsInfix a →
          x = y ∨ (Even x ∧ y = x + 1 ∧ ¬ Even y) ] := by
  tfae_have 1 ↔ 2 := noOddEvenPair_iff_forall_getElem.symm.trans noOddEvenPair_iff_disjoint
  tfae_have 1 ↔ 3 :=
    noOddEvenPair_iff_forall_getElem.symm.trans (noOddEvenPair_iff_odd_step ha hpos)
  tfae_have 1 ↔ 4 :=
    noOddEvenPair_iff_forall_getElem.symm.trans (noOddEvenPair_iff_even_pred_step ha hpos)
  tfae_have 1 ↔ 5 :=
    noOddEvenPair_iff_forall_getElem.symm.trans (noOddEvenPair_iff_parity_cases ha hpos)
  tfae_have 1 ↔ 6 :=
    noOddEvenPair_iff_forall_getElem.symm.trans (noOddEvenPair_iff_range'_isInfix ha hpos)
  tfae_finish

/-- Specialization of `lem_swapping_tfae` to the 1-based column list `T.colList` of a
single-column bounded semistandard Young tableau `T : BoundedSSYT (2 * n)
(YoungDiagram.vertical t)`. -/
theorem lem_swapping_colList_tfae {n t : ℕ}
    (T : BoundedSSYT (2 * n) (YoungDiagram.vertical t)) :
    List.TFAE
      [ ∀ i (hi : i < T.colList.length), Nat.paritySwap T.colList[i] ∉ T.colList,
        Disjoint T.colList.toFinset (T.colList.map Nat.paritySwap).toFinset,
        ∀ i (hi : i + 1 < T.colList.length), ¬ Even T.colList[i] →
          T.colList[i + 1] - T.colList[i] ≥ 2,
        ∀ i (hi0 : 0 < i) (hi : i < T.colList.length), Even T.colList[i] →
          T.colList[i] - T.colList[i - 1] ≥ 2,
        ∀ i (hi : i + 1 < T.colList.length),
          (¬ Even T.colList[i] → Even T.colList[i + 1] →
            T.colList[i + 1] - T.colList[i] ≥ 3) ∧
          ((¬ Even T.colList[i] ∧ ¬ Even T.colList[i + 1] ∨
            Even T.colList[i] ∧ Even T.colList[i + 1]) →
            T.colList[i + 1] - T.colList[i] ≥ 2) ∧
          (Even T.colList[i] → ¬ Even T.colList[i + 1] →
            T.colList[i + 1] - T.colList[i] ≥ 1),
        ∀ x y : ℕ, x ≤ y → (List.range' x (y - x + 1)).IsInfix T.colList →
          x = y ∨ (Even x ∧ y = x + 1 ∧ ¬ Even y) ] :=
  lem_swapping_tfae T.pairwise_lt_colList fun x hx ↦ (T.mem_colList_bounds x hx).1

/-! ### 2. The free complement pool `W = [2n] \ (a ∪ s(a))` -/

/-- The **free complement pool** `freePool n a`, consisting of all `x ∈ {1, …, 2n}` such that
neither `x` nor `Nat.paritySwap x` appears in `a`. -/
def freePool (n : ℕ) (a : List ℕ) : List ℕ :=
  (List.range' 1 (2 * n)).filter fun x ↦ decide (x ∉ a ∧ Nat.paritySwap x ∉ a)

/-- Definitional formula for `freePool`. -/
theorem freePool_def (n : ℕ) (a : List ℕ) :
    freePool n a =
      (List.range' 1 (2 * n)).filter fun x ↦ decide (x ∉ a ∧ Nat.paritySwap x ∉ a) := rfl

/-- Evaluation of `freePool` at `n = 0`. -/
@[simp]
theorem freePool_zero (a : List ℕ) : freePool 0 a = [] := rfl

/-- Membership characterization for `freePool n a`. -/
@[simp, grind =]
theorem mem_freePool_iff {n : ℕ} {a : List ℕ} {x : ℕ} :
    x ∈ freePool n a ↔ 1 ≤ x ∧ x ≤ 2 * n ∧ x ∉ a ∧ Nat.paritySwap x ∉ a := by
  simp only [freePool, List.mem_filter, List.mem_range', decide_eq_true_eq]
  constructor
  · rintro ⟨⟨i, hi, rfl⟩, hna, hns⟩
    exact ⟨by omega, by omega, hna, hns⟩
  · rintro ⟨hx1, hx2, hna, hns⟩
    exact ⟨⟨x - 1, by omega, by omega⟩, hna, hns⟩

/-- `freePool n a` is strictly increasing. -/
theorem pairwise_lt_freePool (n : ℕ) (a : List ℕ) : (freePool n a).Pairwise (· < ·) :=
  (pairwise_lt_range'_one (2 * n)).filter _

/-- `freePool n a` has no duplicate entries. -/
theorem nodup_freePool (n : ℕ) (a : List ℕ) : (freePool n a).Nodup :=
  (pairwise_lt_freePool n a).nodup

/-- Every element of `freePool n a` lies in `{1, …, 2n}`. -/
theorem mem_freePool_bounds {n : ℕ} {a : List ℕ} {x : ℕ} (hx : x ∈ freePool n a) :
    1 ≤ x ∧ x ≤ 2 * n :=
  ⟨(mem_freePool_iff.mp hx).1, (mem_freePool_iff.mp hx).2.1⟩

/-- Membership in `freePool n a` is invariant under `Nat.paritySwap`. -/
theorem mem_freePool_paritySwap_iff {n : ℕ} {a : List ℕ} {x : ℕ} :
    x ∈ freePool n a ↔ Nat.paritySwap x ∈ freePool n a := by
  simp only [mem_freePool_iff, paritySwap_involutive_nat]
  constructor
  · rintro ⟨hx1, hx2, hna, hns⟩
    exact ⟨Nat.paritySwap_pos hx1, Nat.paritySwap_le_two_mul hx2, hns, hna⟩
  · rintro ⟨hs1, hs2, hns, hna⟩
    have hx1 : 1 ≤ x := by
      rcases Nat.eq_zero_or_pos x with rfl | hp
      · simp at hs1
      · exact hp
    exact ⟨hx1, by simpa [paritySwap_involutive_nat x] using Nat.paritySwap_le_two_mul hs2,
      hna, hns⟩

/-- Ordered list of free adjacent pairs `(2m + 1, 2m + 2)` in `{1, …, 2n}` disjoint from `a`. -/
def freePoolPairs (n : ℕ) (a : List ℕ) : List (ℕ × ℕ) :=
  (List.range n).filterMap fun m ↦
    if 2 * m + 1 ∉ a ∧ 2 * m + 2 ∉ a then some (2 * m + 1, 2 * m + 2) else none

/-- Definitional formula for `freePoolPairs`. -/
theorem freePoolPairs_def (n : ℕ) (a : List ℕ) :
    freePoolPairs n a =
      (List.range n).filterMap fun m ↦
        if 2 * m + 1 ∉ a ∧ 2 * m + 2 ∉ a then some (2 * m + 1, 2 * m + 2) else none := rfl

/-- Evaluation of `freePoolPairs` at `n = 0`. -/
@[simp]
theorem freePoolPairs_zero (a : List ℕ) : freePoolPairs 0 a = [] := rfl

/-- `freePool n a` is the flattening of the adjacent pairs in `freePoolPairs n a`. -/
theorem freePool_eq_flatMap_pairs (n : ℕ) (a : List ℕ) :
    freePool n a = (freePoolPairs n a).flatMap fun p ↦ [p.1, p.2] := by
  induction n with
  | zero => simp [freePool, freePoolPairs]
  | succ n ih =>
    have hrange : List.range' 1 (2 * (n + 1)) =
        List.range' 1 (2 * n) ++ [2 * n + 1, 2 * n + 2] := by
      rw [show 2 * (n + 1) = 2 * n + 2 by omega, ← List.range'_append, Nat.one_mul]
      congr 1; simp [List.range', show 1 + 2 * n = 2 * n + 1 by omega]
    rw [freePool_def, hrange, List.filter_append, ← freePool_def, ih]
    simp only [freePoolPairs_def, List.range_succ, List.filterMap_append, List.flatMap_append]
    congr 1
    have hs1 : Nat.paritySwap (2 * n + 1) = 2 * n + 2 :=
      Nat.paritySwap_apply_odd fun ⟨k, hk⟩ ↦ by omega
    have hs2 : Nat.paritySwap (2 * n + 2) = 2 * n + 1 :=
      Nat.paritySwap_apply_even ⟨n + 1, by omega⟩
    by_cases hmem : 2 * n + 1 ∉ a ∧ 2 * n + 2 ∉ a
    · simp [hmem, hs2]
    · have h1 : ¬ (2 * n + 1 ∉ a ∧ Nat.paritySwap (2 * n + 1) ∉ a) := by simpa [hs1] using hmem
      have h2 : ¬ (2 * n + 2 ∉ a ∧ Nat.paritySwap (2 * n + 2) ∉ a) := by
        simpa [hs2, and_comm] using hmem
      simp [hmem, h2]

/-- Properties of each pair `p ∈ freePoolPairs n a`. -/
theorem mem_freePoolPairs_spec {n : ℕ} {a : List ℕ} {p : ℕ × ℕ} (hp : p ∈ freePoolPairs n a) :
    p.2 = p.1 + 1 ∧ ¬ Even p.1 ∧ Even p.2 ∧ 1 ≤ p.1 ∧ p.2 ≤ 2 * n ∧
      p.1 ∈ freePool n a ∧ p.2 ∈ freePool n a := by
  rw [freePoolPairs_def, List.mem_filterMap] at hp
  rcases hp with ⟨m, hm, hsome⟩
  rw [List.mem_range] at hm
  split_ifs at hsome with hcond
  · cases hsome
    have hs1 : Nat.paritySwap (2 * m + 1) = 2 * m + 2 :=
      Nat.paritySwap_apply_odd fun ⟨k, hk⟩ ↦ by omega
    have hs2 : Nat.paritySwap (2 * m + 2) = 2 * m + 1 :=
      Nat.paritySwap_apply_even ⟨m + 1, by omega⟩
    exact ⟨rfl, fun ⟨k, hk⟩ ↦ by omega, ⟨m + 1, by omega⟩, by omega, by omega,
      mem_freePool_iff.mpr ⟨by omega, by omega, hcond.1, hs1 ▸ hcond.2⟩,
      mem_freePool_iff.mpr ⟨by omega, by omega, hcond.2, hs2 ▸ hcond.1⟩⟩

/-- `(freePool n a).length` equals twice `(freePoolPairs n a).length`. -/
theorem length_freePool_eq_two_mul_pairs (n : ℕ) (a : List ℕ) :
    (freePool n a).length = 2 * (freePoolPairs n a).length := by
  rw [freePool_eq_flatMap_pairs, List.length_flatMap]
  induction freePoolPairs n a with
  | nil => simp
  | cons p ps ih => simp [List.map_cons, List.sum_cons]; omega

/-- The length of `freePool n a` is always even. -/
theorem even_length_freePool (n : ℕ) (a : List ℕ) : Even (freePool n a).length :=
  ⟨(freePoolPairs n a).length, by rw [length_freePool_eq_two_mul_pairs]; omega⟩

private theorem take_two_mul_flatMap_pair (ps : List (ℕ × ℕ)) (r : ℕ) :
    (ps.flatMap fun p ↦ [p.1, p.2]).take (2 * r) =
      (ps.take r).flatMap fun p ↦ [p.1, p.2] := by
  induction r generalizing ps with
  | zero => simp
  | succ r ih =>
    cases ps with
    | nil => simp
    | cons p ps =>
      rw [List.flatMap_cons, List.take_succ_cons, show [p.1, p.2] ++
        ps.flatMap (fun q ↦ [q.1, q.2]) = p.1 :: p.2 :: ps.flatMap (fun q ↦ [q.1, q.2]) by rfl,
        show 2 * (r + 1) = (2 * r + 1) + 1 by omega, List.take_succ_cons, List.take_succ_cons,
        ih, List.flatMap_cons]
      rfl

/-- Any even-length prefix `(freePool n a).take (2 * r)` flattens the first `r` free pairs. -/
theorem take_two_mul_freePool_eq_flatMap (n r : ℕ) (a : List ℕ) :
    (freePool n a).take (2 * r) = ((freePoolPairs n a).take r).flatMap fun p ↦ [p.1, p.2] := by
  rw [freePool_eq_flatMap_pairs, take_two_mul_flatMap_pair]

/-- Any even-length prefix `(freePool n a).take (2 * r)` is closed under `Nat.paritySwap`. -/
theorem mem_take_two_mul_freePool_paritySwap_iff {n r : ℕ} {a : List ℕ} {x : ℕ} :
    x ∈ (freePool n a).take (2 * r) ↔ Nat.paritySwap x ∈ (freePool n a).take (2 * r) := by
  have hiff : ∀ z, z ∈ (freePool n a).take (2 * r) →
      Nat.paritySwap z ∈ (freePool n a).take (2 * r) := by
    intro z hz
    rw [take_two_mul_freePool_eq_flatMap, List.mem_flatMap] at hz ⊢
    rcases hz with ⟨p, hp, hzp⟩
    have hspec := mem_freePoolPairs_spec (List.mem_of_mem_take hp)
    refine ⟨p, hp, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hzp ⊢
    rcases hzp with rfl | rfl
    · right; rw [Nat.paritySwap_apply_odd hspec.2.1, hspec.1]
    · left; rw [Nat.paritySwap_apply_even hspec.2.2.1, hspec.1]; omega
  exact ⟨hiff x, fun hx ↦ by simpa [paritySwap_involutive_nat x] using hiff (Nat.paritySwap x) hx⟩

/-- Subset inclusion `(a ∪ s(a)) ⊆ {1, …, 2n}` for any strict bounded column `a` of length `t`. -/
theorem union_paritySwap_subset_range {n t : ℕ} {a : List ℕ}
    (ha : IsStrictBoundedColumn n t a) :
    a.toFinset ∪ (a.map Nat.paritySwap).toFinset ⊆ (List.range' 1 (2 * n)).toFinset := by
  intro y hy
  simp only [Finset.mem_union, List.mem_toFinset, List.mem_map, List.mem_range'] at hy ⊢
  rcases hy with hya | ⟨x, hxa, rfl⟩
  · have hb := ha.2.2 y hya; exact ⟨y - 1, by omega, by omega⟩
  · have hb := ha.2.2 x hxa
    have hpos := Nat.paritySwap_pos hb.1
    have hle := Nat.paritySwap_le_two_mul hb.2
    exact ⟨Nat.paritySwap x - 1, by omega, by omega⟩

/-- Cardinality formula for `freePool n a` on any strict bounded column `a` of length `t`. -/
theorem length_freePool_eq_general {n t : ℕ} {a : List ℕ} (ha : IsStrictBoundedColumn n t a) :
    (freePool n a).length =
      2 * n - (a.toFinset ∪ (a.map Nat.paritySwap).toFinset).card := by
  classical
  let U : Finset ℕ := (List.range' 1 (2 * n)).toFinset
  let S : Finset ℕ := a.toFinset ∪ (a.map Nat.paritySwap).toFinset
  have hpool_eq : (freePool n a).toFinset = U \ S := by
    ext x
    simp only [List.mem_toFinset, mem_freePool_iff, Finset.mem_sdiff, U, S, Finset.mem_union,
      List.mem_map, not_or, not_exists, not_and, List.mem_range']
    constructor
    · rintro ⟨hx1, hx2, hna, hns⟩
      refine ⟨⟨x - 1, by omega, by omega⟩, hna, fun y hy hswap ↦ hns ?_⟩
      exact (show y = Nat.paritySwap x by rw [← hswap, paritySwap_involutive_nat]) ▸ hy
    · rintro ⟨⟨k, hk, rfl⟩, hna, hny⟩
      exact ⟨by omega, by omega, hna, fun hs ↦ hny _ hs (paritySwap_involutive_nat _)⟩
  have hU_card : U.card = 2 * n := by
    rw [List.toFinset_card_of_nodup (pairwise_lt_range'_one (2 * n)).nodup, List.length_range']
  rw [← List.toFinset_card_of_nodup (nodup_freePool n a), hpool_eq,
    Finset.card_sdiff_of_subset (union_paritySwap_subset_range ha), hU_card]

/-- General lower bound `2 * n - 2 * t ≤ (freePool n a).length` on a strict bounded column of
length `t`. -/
theorem two_mul_sub_two_mul_le_length_freePool {n t : ℕ} {a : List ℕ}
    (ha : IsStrictBoundedColumn n t a) : 2 * n - 2 * t ≤ (freePool n a).length := by
  rw [length_freePool_eq_general ha]
  have hcard1 : a.toFinset.card ≤ t := by
    rw [List.toFinset_card_of_nodup ha.2.1.nodup, ha.1]
  have hcard2 : (a.map Nat.paritySwap).toFinset.card ≤ t :=
    (List.toFinset_card_le _).trans (by rw [List.length_map, ha.1])
  have hunion := (Finset.card_union_le _ _).trans (Nat.add_le_add hcard1 hcard2)
  omega

/-- When `NoOddEvenPair a` holds on a strict bounded column of length `t`, `(freePool n
a).length` equals `2 * n - 2 * t`. -/
theorem length_freePool_eq_of_noOddEvenPair {n t : ℕ} {a : List ℕ}
    (ha : IsStrictBoundedColumn n t a) (hno : NoOddEvenPair a) :
    (freePool n a).length = 2 * n - 2 * t := by
  rw [length_freePool_eq_general ha]
  have hdisj : Disjoint a.toFinset (a.map Nat.paritySwap).toFinset :=
    noOddEvenPair_iff_disjoint.mp hno
  have hnodup_map : (a.map Nat.paritySwap).Nodup := ha.2.1.nodup.map_on fun x _ y _ heq ↦ by
    simpa [paritySwap_involutive_nat] using congrArg Nat.paritySwap heq
  rw [Finset.card_union_of_disjoint hdisj, List.toFinset_card_of_nodup ha.2.1.nodup,
    List.toFinset_card_of_nodup hnodup_map, List.length_map, ha.1]
  congr 1; omega

/-- For `G = [1, 3]` at `n = 2`, the free complement pool `freePool 2 [1, 3]` is empty. -/
theorem freePool_witness_one_three : freePool 2 [1, 3] = [] := by
  decide

end Papers.arxiv_2606_24840
