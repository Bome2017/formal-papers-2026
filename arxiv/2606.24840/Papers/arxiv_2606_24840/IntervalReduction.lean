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

public import Papers.arxiv_2606_24840.CombinatorialRMatrix

/-!
# 0-Based Parity Swap, Finset Reduction Bridge, and Interval Reduction Laws

This module bridges Watanabe's 1-based removal and reduction maps `Young.remCol` / `Young.redCol`
to 0-based entry finsets `remFinset` / `redFinset` on `Finset ℕ`, defines the 0-based parity swap
`paritySwap0`, and proves the closed-form contiguous-interval reduction laws `remFinset_union_Icc`
and `redFinset_union_Icc` under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2606_24840

open Finset
open TauCeti (BoundedSSYT)
open Young (IsStrictBoundedColumn redCol remCol)
open YoungDiagram (vertical)

/-! ### 1. 0-based parity-swapping involution `paritySwap0` -/

/-- 0-based parity-swapping involution `0 ↔ 1`, `2 ↔ 3`, …, corresponding to 1-based
`Nat.paritySwap (x + 1) - 1`. -/
def paritySwap0 (x : ℕ) : ℕ :=
  if Even x then x + 1 else x - 1

/-- Definitional formula for `paritySwap0`. -/
theorem paritySwap0_def (x : ℕ) : paritySwap0 x = if Even x then x + 1 else x - 1 := by rfl

/-- Evaluation of `paritySwap0` on even natural numbers. -/
@[simp]
theorem paritySwap0_of_even {x : ℕ} (hx : Even x) : paritySwap0 x = x + 1 := by
  rw [paritySwap0_def, ite_eq_left_iff.mpr fun h ↦ absurd hx h]

/-- Evaluation of `paritySwap0` on odd natural numbers. -/
@[simp]
theorem paritySwap0_of_odd {x : ℕ} (hx : ¬ Even x) : paritySwap0 x = x - 1 := by
  rw [paritySwap0_def, ite_eq_right_iff.mpr fun h ↦ absurd h hx]

/-- `paritySwap0` agrees with 1-based `Nat.paritySwap` shifted by `1`. -/
theorem paritySwap0_eq_natParitySwap (x : ℕ) : paritySwap0 x = Nat.paritySwap (x + 1) - 1 := by
  by_cases hx : Even x
  · have hodd : ¬ Even (x + 1) := by rw [Nat.even_add_one, not_not]; exact hx
    rw [paritySwap0_of_even hx, Nat.paritySwap_apply_odd hodd]; omega
  · have hev : Even (x + 1) := by rw [Nat.even_add_one]; exact hx
    rw [paritySwap0_of_odd hx, Nat.paritySwap_apply_even hev]; omega

/-- `paritySwap0` is an involution on `ℕ`. -/
@[simp, grind =]
theorem paritySwap0_involutive (x : ℕ) : paritySwap0 (paritySwap0 x) = x := by
  by_cases hx : Even x
  · have hodd : ¬ Even (x + 1) := by rw [Nat.even_add_one, not_not]; exact hx
    rw [paritySwap0_of_even hx, paritySwap0_of_odd hodd]; omega
  · have hpos : 1 ≤ x := Nat.pos_of_ne_zero fun h0 ↦ hx (h0 ▸ Even.zero)
    have hev : Even (x - 1) := by rw [Nat.even_iff] at hx ⊢; omega
    rw [paritySwap0_of_odd hx, paritySwap0_of_even hev]; omega

/-- `paritySwap0` preserves membership in `Finset.range (2 * n)`. -/
theorem paritySwap0_lt_two_mul_iff (n x : ℕ) : paritySwap0 x < 2 * n ↔ x < 2 * n := by
  by_cases hx : Even x
  · rw [paritySwap0_of_even hx]; rcases hx with ⟨k, rfl⟩; omega
  · rw [paritySwap0_of_odd hx]; rcases Nat.not_even_iff_odd.mp hx with ⟨k, rfl⟩; omega

/-! ### 2. 0-based `remFinset` and `redFinset` bridged to `Young.remCol` / `Young.redCol` -/

private def shift1 (s : Finset ℕ) : List ℕ :=
  (s.sort (· ≤ ·)).map (· + 1)

private theorem length_shift1 (s : Finset ℕ) : (shift1 s).length = s.card := by
  simp [shift1]

private theorem pairwise_lt_shift1 (s : Finset ℕ) : (shift1 s).Pairwise (· < ·) := by
  rw [shift1, List.pairwise_map]
  exact ((s.pairwise_sort (· ≤ ·)).and (s.sort_nodup (· ≤ ·))).imp fun h ↦
    Nat.succ_lt_succ (lt_of_le_of_ne h.1 h.2)

private theorem mem_shift1_pos {s : Finset ℕ} {x : ℕ} (hx : x ∈ shift1 s) : 1 ≤ x := by
  rw [shift1, List.mem_map] at hx
  rcases hx with ⟨y, _, rfl⟩
  omega

private theorem succ_mem_shift1_iff {s : Finset ℕ} {y : ℕ} : y + 1 ∈ shift1 s ↔ y ∈ s := by
  rw [shift1, List.mem_map]
  constructor
  · rintro ⟨z, hz, heq⟩
    have hzy : z = y := by omega
    subst hzy; exact (mem_sort _).mp hz
  · intro hy; exact ⟨y, (mem_sort _).mpr hy, rfl⟩

private theorem isStrictBoundedColumn_shift1 {n : ℕ} {s : Finset ℕ} (hs : s ⊆ range (2 * n)) :
    IsStrictBoundedColumn n s.card (shift1 s) := by
  refine ⟨length_shift1 s, pairwise_lt_shift1 s, fun x hx ↦ ?_⟩
  rw [shift1, List.mem_map] at hx
  rcases hx with ⟨y, hy, rfl⟩
  have := mem_range.mp (hs ((mem_sort _).mp hy))
  omega

private theorem shift1_toColFinset {n k : ℕ} (T : BoundedSSYT (2 * n) (vertical k)) :
    shift1 (toColFinset T) = T.colList :=
  (colList_eq_map_sort_toColFinset T).symm

/-- 0-based Watanabe removal finset, obtained by shifting `Young.remCol` down by `1`. -/
def remFinset (s : Finset ℕ) : Finset ℕ :=
  ((remCol (shift1 s)).map (· - 1)).toFinset

/-- 0-based Watanabe reduction finset `s \ remFinset s`. -/
def redFinset (s : Finset ℕ) : Finset ℕ :=
  s \ remFinset s

/-- Definitional formula for `remFinset`. -/
theorem remFinset_def (s : Finset ℕ) :
    remFinset s = ((remCol ((s.sort (· ≤ ·)).map (· + 1))).map (· - 1)).toFinset := by rfl

/-- Definitional formula for `redFinset`. -/
theorem redFinset_def (s : Finset ℕ) : redFinset s = s \ remFinset s := by rfl

private theorem mem_remFinset_iff {s : Finset ℕ} {y : ℕ} :
    y ∈ remFinset s ↔ y + 1 ∈ remCol (shift1 s) := by
  rw [remFinset, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hpos := mem_shift1_pos ((Young.remCol_sublist _).subset hx)
    rwa [show x - 1 + 1 = x by omega]
  · intro hy; exact ⟨y + 1, hy, by omega⟩

/-- `remFinset s` is a subset of `s`. -/
theorem remFinset_subset (s : Finset ℕ) : remFinset s ⊆ s := fun _ hy ↦
  succ_mem_shift1_iff.mp ((Young.remCol_sublist _).subset (mem_remFinset_iff.mp hy))

/-- `redFinset s` is a subset of `s`. -/
theorem redFinset_subset (s : Finset ℕ) : redFinset s ⊆ s := by
  rw [redFinset_def]; exact sdiff_subset

private theorem card_remFinset_eq_length (s : Finset ℕ) :
    (remFinset s).card = (remCol (shift1 s)).length := by
  have hnd : ((remCol (shift1 s)).map (· - 1)).Nodup := by
    refine (Young.pairwise_lt_remCol (pairwise_lt_shift1 s)).nodup.map_on fun x hx y hy hxy ↦ ?_
    have hx1 := mem_shift1_pos ((Young.remCol_sublist _).subset hx)
    have hy1 := mem_shift1_pos ((Young.remCol_sublist _).subset hy)
    omega
  rw [remFinset, List.toFinset_card_of_nodup hnd, List.length_map]

/-- Cardinality of `redFinset s`. -/
theorem card_redFinset (s : Finset ℕ) : (redFinset s).card = s.card - (remFinset s).card := by
  rw [redFinset_def, card_sdiff_of_subset (remFinset_subset s)]

/-- `(remFinset s).card` is always even. -/
theorem even_card_remFinset (s : Finset ℕ) : Even (remFinset s).card := by
  rw [card_remFinset_eq_length]; exact Young.even_length_remCol _

/-- `(redFinset u).card + u.card` is always even. -/
theorem even_card_redFinset_add_card (u : Finset ℕ) : Even ((redFinset u).card + u.card) := by
  rw [card_redFinset]
  have hle : (remFinset u).card ≤ u.card := card_le_card (remFinset_subset u)
  rcases even_card_remFinset u with ⟨k, hk⟩
  exact ⟨u.card - k, by omega⟩

/-- Expresses `(redFinset u).card + u.card` as `2 * u.card - (remFinset u).card`. -/
theorem redFinset_add_card_eq_two_mul_sub {u : Finset ℕ} :
    (redFinset u).card + u.card = 2 * u.card - (remFinset u).card := by
  rw [card_redFinset]
  have hle : (remFinset u).card ≤ u.card := card_le_card (remFinset_subset u)
  omega

/-- Bridge between `redFinset (toColFinset T)` and `toColFinset T.red.1`. -/
@[simp, grind =]
theorem redFinset_toColFinset {n k : ℕ} (T : BoundedSSYT (2 * n) (vertical k)) :
    redFinset (toColFinset T) = toColFinset T.red.1 := by
  ext y
  rw [redFinset_def, mem_sdiff, mem_remFinset_iff, shift1_toColFinset,
    mem_toColFinset_iff_mem_colList, mem_toColFinset_iff_mem_colList,
    TauCeti.BoundedSSYT.colList_red, Young.mem_redCol_iff]

/-- If `u ⊆ Finset.range L` and `Even L`, then `(redFinset u).card + u.card ≤ L`. -/
theorem redFinset_add_card_le_of_subset_range_even {u : Finset ℕ} {L : ℕ}
    (hu : u ⊆ range L) (hL : Even L) : (redFinset u).card + u.card ≤ L := by
  rcases hL with ⟨k, rfl⟩
  have hu2 : u ⊆ range (2 * k) := hu.trans (range_mono (by omega : k + k ≤ 2 * k))
  have hu_le : u.card ≤ 2 * k := by simpa [card_range] using card_le_card hu2
  have hcol := isStrictBoundedColumn_shift1 hu2
  have hmin := (Young.length_redCol_le_min hcol).trans (min_le_right _ _)
  rw [Young.length_redCol (pairwise_lt_shift1 u).nodup, length_shift1,
    ← card_remFinset_eq_length, ← card_redFinset] at hmin
  omega

/-- If `u ⊆ Finset.range L` and `¬ Even L`, then `(redFinset u).card + u.card ≤ L + 1`. -/
theorem redFinset_add_card_le_of_subset_range_odd {u : Finset ℕ} {L : ℕ}
    (hu : u ⊆ range L) (hL : ¬ Even L) : (redFinset u).card + u.card ≤ L + 1 := by
  have hev : Even (L + 1) := by rw [Nat.even_add_one]; exact hL
  exact redFinset_add_card_le_of_subset_range_even (hu.trans (range_mono (Nat.le_succ L))) hev

/-- `remFinset` is invariant under `paritySwap0`. -/
theorem paritySwap0_mem_remFinset_iff {s : Finset ℕ} {x : ℕ} :
    paritySwap0 x ∈ remFinset s ↔ x ∈ remFinset s := by
  rw [mem_remFinset_iff, mem_remFinset_iff, paritySwap0_eq_natParitySwap]
  have hpos : 0 < Nat.paritySwap (x + 1) := Nat.paritySwap_pos (Nat.succ_pos x)
  rw [show Nat.paritySwap (x + 1) - 1 + 1 = Nat.paritySwap (x + 1) by omega]
  exact (Young.mem_remCol_iff_paritySwap_mem _ _).symm

private theorem eq_of_pairwise_lt_iff {xs ys : List ℕ} (hx : xs.Pairwise (· < ·))
    (hy : ys.Pairwise (· < ·)) (hmem : ∀ z, z ∈ xs ↔ z ∈ ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => exact absurd ((hmem y).mpr List.mem_cons_self) (by simp)
  | cons x xs ih =>
    cases ys with
    | nil => exact absurd ((hmem x).mp List.mem_cons_self) (by simp)
    | cons y ys =>
      rcases List.pairwise_cons.mp hx with ⟨hxl, hxs⟩
      rcases List.pairwise_cons.mp hy with ⟨hyl, hys⟩
      have hxy : x = y := by
        rcases List.mem_cons.mp ((hmem x).mp List.mem_cons_self) with rfl | h1
        · rfl
        · rcases List.mem_cons.mp ((hmem y).mpr List.mem_cons_self) with rfl | h2
          · rfl
          · exact absurd ((hxl y h2).trans (hyl x h1)) (lt_irrefl x)
      subst hxy; congr 1
      refine ih hxs hys fun z ↦ ?_
      have hz := hmem z; simp only [List.mem_cons] at hz
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · rcases hz.mp (Or.inr h) with rfl | h'
        · exact absurd (hxl z h) (lt_irrefl z)
        · exact h'
      · rcases hz.mpr (Or.inr h) with rfl | h'
        · exact absurd (hyl z h) (lt_irrefl z)
        · exact h'

private theorem shift1_range (k : ℕ) : shift1 (range k) = List.range' 1 k := by
  refine eq_of_pairwise_lt_iff (pairwise_lt_shift1 _) (List.pairwise_lt_range' (s := 1) (n := k))
    fun z ↦ ?_
  rw [List.mem_range'_1]
  constructor
  · intro hz
    have hpos := mem_shift1_pos hz
    have hmem := succ_mem_shift1_iff.mp (by rwa [show z - 1 + 1 = z by omega])
    rw [mem_range] at hmem; omega
  · rintro ⟨h1, h2⟩
    have := succ_mem_shift1_iff.mpr (mem_range.mpr (show z - 1 < k by omega))
    rwa [show z - 1 + 1 = z by omega] at this

/-- For even `k`, `remFinset (range k) = range k`. -/
theorem remFinset_range_of_even {k : ℕ} (hk : Even k) : remFinset (range k) = range k := by
  ext y
  rw [mem_remFinset_iff, shift1_range, Young.remCol_range'_one_even hk, List.mem_range'_1,
    mem_range]
  omega

/-- `redFinset s = ∅` if and only if `s.card` is even and `s = range s.card`. -/
theorem redFinset_eq_empty_iff (s : Finset ℕ) :
    redFinset s = ∅ ↔ Even s.card ∧ s = range s.card := by
  have hnil : redFinset s = ∅ ↔ redCol (shift1 s) = [] := by
    constructor
    · intro h
      rw [List.eq_nil_iff_forall_not_mem]
      intro x hx
      have hpos := mem_shift1_pos ((Young.redCol_sublist _).subset hx)
      have hm := Young.mem_redCol_iff.mp hx
      have hsub : x - 1 ∈ redFinset s := by
        rw [redFinset_def, mem_sdiff, mem_remFinset_iff, ← succ_mem_shift1_iff,
          show x - 1 + 1 = x by omega]
        exact hm
      rw [h] at hsub; exact notMem_empty _ hsub
    · intro h
      ext y; simp only [notMem_empty, iff_false]
      rw [redFinset_def, mem_sdiff, mem_remFinset_iff]
      rintro ⟨hy, hnr⟩
      have hmem : y + 1 ∈ redCol (shift1 s) :=
        Young.mem_redCol_iff.mpr ⟨succ_mem_shift1_iff.mpr hy, hnr⟩
      rw [h] at hmem; simp at hmem
  rw [hnil, Young.redCol_eq_nil_iff (pairwise_lt_shift1 s) (fun _ hx ↦ mem_shift1_pos hx),
    length_shift1]
  refine and_congr Iff.rfl ⟨fun h ↦ ?_, fun h ↦ by rw [h, shift1_range, card_range]⟩
  ext y
  rw [← succ_mem_shift1_iff, h, List.mem_range'_1, mem_range]; omega

/-- `redFinset s` can never equal the non-symplectic pair `{0, 1}`. -/
theorem not_redFinset_eq_zero_one (s : Finset ℕ) : redFinset s ≠ {0, 1} := by
  intro h
  have hsym := Young.isSymplecticCol_redCol (pairwise_lt_shift1 s) (fun _ hx ↦ mem_shift1_pos hx)
  have hred : redCol (shift1 s) = [1, 2] := by
    refine eq_of_pairwise_lt_iff ((pairwise_lt_shift1 s).sublist (Young.redCol_sublist _))
      (by decide) fun z ↦ ?_
    constructor
    · intro hz
      have hpos := mem_shift1_pos ((Young.redCol_sublist _).subset hz)
      have hm := Young.mem_redCol_iff.mp hz
      have hmem : z - 1 ∈ redFinset s := by
        rw [redFinset_def, mem_sdiff, mem_remFinset_iff, ← succ_mem_shift1_iff,
          show z - 1 + 1 = z by omega]
        exact hm
      rw [h] at hmem; simp only [mem_insert, mem_singleton] at hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
    · intro hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      have hmem : z - 1 ∈ redFinset s := by rw [h]; rcases hz with rfl | rfl <;> decide
      rw [redFinset_def, mem_sdiff, mem_remFinset_iff] at hmem
      have h1 : z - 1 + 1 = z := by omega
      rw [Young.mem_redCol_iff, ← h1]
      exact ⟨succ_mem_shift1_iff.mpr hmem.1, hmem.2⟩
  rw [hred] at hsym
  have h1 := hsym 1 (by decide)
  simp at h1

/-! ### 3. Top-element insertion rules and closed-form interval reduction -/

private theorem shift1_insert_of_gt {a : ℕ} {u : Finset ℕ} (hu : ∀ z ∈ u, z < a) :
    shift1 (insert a u) = shift1 u ++ [a + 1] := by
  have hpw : (shift1 u ++ [a + 1]).Pairwise (· < ·) :=
    List.pairwise_append.mpr ⟨pairwise_lt_shift1 u, List.pairwise_singleton _ _, fun x hx y hy ↦ by
      rw [List.mem_singleton] at hy; subst hy
      have hpos := mem_shift1_pos hx
      have hm := succ_mem_shift1_iff.mp (by rwa [show x - 1 + 1 = x by omega])
      have := hu (x - 1) hm; omega⟩
  refine eq_of_pairwise_lt_iff (pairwise_lt_shift1 _) hpw fun z ↦ ?_
  simp only [List.mem_append, List.mem_singleton]
  constructor
  · intro hz
    have hpos := mem_shift1_pos hz
    have hm := succ_mem_shift1_iff.mp (by rwa [show z - 1 + 1 = z by omega])
    rcases mem_insert.mp hm with heq | hzu
    · exact Or.inr (by omega)
    · exact Or.inl (by simpa [show z - 1 + 1 = z by omega] using succ_mem_shift1_iff.mpr hzu)
  · rintro (hzu | rfl)
    · have hpos := mem_shift1_pos hzu
      have hm := succ_mem_shift1_iff.mp (by rwa [show z - 1 + 1 = z by omega])
      simpa [show z - 1 + 1 = z by omega] using succ_mem_shift1_iff.mpr (mem_insert_of_mem hm)
    · exact succ_mem_shift1_iff.mpr (mem_insert_self _ _)

/-- Inserting an even top element strictly above `u` leaves `remFinset` unchanged. -/
theorem remFinset_insert_gt_even {a : ℕ} {u : Finset ℕ} (hu : ∀ z ∈ u, z < a) (ha : Even a) :
    remFinset (insert a u) = remFinset u := by
  have hodd : ¬ Even (a + 1) := by rw [Nat.even_add_one, not_not]; exact ha
  ext y
  rw [mem_remFinset_iff, mem_remFinset_iff, shift1_insert_of_gt hu,
    Young.remCol_append_singleton_eq_of_odd hodd]

/-- Inserting a top element `a` strictly above `u` leaves `remFinset` unchanged when `a - 1 ∉ u`. -/
theorem remFinset_insert_gt_not_pred {a : ℕ} {u : Finset ℕ} (hu : ∀ z ∈ u, z < a)
    (hpred : a - 1 ∉ u) : remFinset (insert a u) = remFinset u := by
  ext y
  rw [mem_remFinset_iff, mem_remFinset_iff, shift1_insert_of_gt hu]
  rcases List.eq_nil_or_concat (shift1 u) with hnil | ⟨pref, b, heq⟩
  · rw [hnil, List.nil_append, Young.remCol_singleton, Young.remCol_nil]
  · rw [heq, List.concat_eq_append, List.append_assoc, List.singleton_append,
      Young.remCol_append_pair]
    have hb_mem : b ∈ shift1 u := by rw [heq]; simp
    have hb1 := mem_shift1_pos hb_mem
    have hbu : b - 1 ∈ u := succ_mem_shift1_iff.mp (by rwa [show b - 1 + 1 = b by omega])
    have hlt := hu (b - 1) hbu
    have hne : b + 1 ≠ a + 1 := fun h ↦ hpred (by rwa [show a - 1 = b - 1 by omega])
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2.1 hne]

/-- Inserting a consecutive pair `(y, x)` (`x` odd, `y + 1 = x`) strictly above `u`. -/
theorem remFinset_insert_pair {x y : ℕ} {u : Finset ℕ} (hu : ∀ z ∈ u, z < y)
    (hx : ¬ Even x) (hyx : y + 1 = x) :
    remFinset (insert x (insert y u)) =
      if x < 2 * (u.card + 1) - (remFinset u).card then
        insert y (insert x (remFinset u))
      else
        remFinset u := by
  have hux : ∀ z ∈ insert y u, z < x := fun z hz ↦ by
    rcases mem_insert.mp hz with rfl | hzu
    · omega
    · exact (hu z hzu).trans (by omega)
  have hy_odd : ¬ Even (y + 1) := by rw [hyx]; exact hx
  have hx_even : Even (x + 1) := by rw [Nat.even_add_one]; exact hx
  have hshift : shift1 (insert x (insert y u)) = shift1 u ++ [y + 1, x + 1] := by
    rw [shift1_insert_of_gt hux, shift1_insert_of_gt hu, List.append_assoc]; rfl
  have hcond_iff :
      x + 1 < 2 * ((shift1 u).length + 2) - (remCol (shift1 u)).length - 1 ↔
        x < 2 * (u.card + 1) - (remFinset u).card := by
    rw [length_shift1, ← card_remFinset_eq_length]
    have hle : (remFinset u).card ≤ u.card := card_le_card (remFinset_subset u)
    omega
  by_cases hcond : x < 2 * (u.card + 1) - (remFinset u).card
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
    ext z
    rw [mem_remFinset_iff, hshift, Young.remCol_append_pair,
      ite_eq_left_iff.mpr fun h ↦ absurd ⟨hx_even, by omega, hcond_iff.mpr hcond⟩ h,
      List.mem_append, List.mem_cons, List.mem_singleton, mem_insert, mem_insert,
      mem_remFinset_iff]
    have h1 : z + 1 = y + 1 ↔ z = y := by omega
    have h2 : z + 1 = x + 1 ↔ z = x := by omega
    rw [h1, h2]; tauto
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond]
    ext z
    rw [mem_remFinset_iff, hshift, Young.remCol_append_pair,
      ite_eq_right_iff.mpr fun h ↦ absurd (hcond_iff.mp h.2.2) hcond,
      Young.remCol_append_singleton_eq_of_odd hy_odd, mem_remFinset_iff]

private theorem remFinset_union_Icc_step {u : Finset ℕ} {L R' R : ℕ}
    (hu : u ⊆ range L) (hLR' : L ≤ R') (hR' : ¬ Even R') (hstep : R = R' + 2)
    (hd : (redFinset u).card + u.card ≤ L + 1)
    (ih : remFinset (u ∪ Icc L R') =
      remFinset u ∪ Icc (2 * L - ((redFinset u).card + u.card)) R') :
    remFinset (u ∪ Icc L R) =
      remFinset u ∪ Icc (2 * L - ((redFinset u).card + u.card)) R := by
  let d := (redFinset u).card + u.card
  let K := 2 * L - d
  have hd_even : Even d := even_card_redFinset_add_card u
  have hd_2L : d ≤ 2 * L := by rcases hd_even with ⟨c, hc⟩; omega
  have hK_even : Even K := by rcases hd_even with ⟨c, hc⟩; exact ⟨L - c, by omega⟩
  have hR_odd : ¬ Even R := by rw [hstep, Nat.even_iff]; rw [Nat.even_iff] at hR'; omega
  have hsub : u ∪ Icc L R = insert R (insert (R - 1) (u ∪ Icc L R')) := by
    ext z; by_cases hzu : z ∈ u
    · simp [mem_union, mem_insert, hzu]
    · simp only [mem_union, mem_Icc, mem_insert, hzu, false_or]; omega
  have hu_lt : ∀ z ∈ u ∪ Icc L R', z < R - 1 := fun z hz ↦ by
    rcases mem_union.mp hz with hzu | hzI
    · have := mem_range.mp (hu hzu); omega
    · have := mem_Icc.mp hzI; omega
  have hcard_uI : (u ∪ Icc L R').card = u.card + (R' + 1 - L) := by
    rw [card_union_of_disjoint (disjoint_left.mpr fun z hzu hzI ↦ by
      have := mem_range.mp (hu hzu); have := mem_Icc.mp hzI; omega), Nat.card_Icc]
  have hrem_disj : Disjoint (remFinset u) (Icc K R') := disjoint_left.mpr fun z hzr hzI ↦ by
    have hzu := remFinset_subset u hzr
    have hzL : z < L := mem_range.mp (hu hzu)
    have hzK : K ≤ z := (mem_Icc.mp hzI).1
    have hzeq : z = L - 1 := by omega
    have hL_odd : ¬ Even L := fun hLe ↦ by
      have := redFinset_add_card_le_of_subset_range_even hu hLe; omega
    have hz_even : Even z := by rw [Nat.even_iff] at hL_odd ⊢; omega
    have hmax : ∀ w ∈ u.erase z, w < z := fun w hw ↦ by
      have := mem_range.mp (hu (mem_of_mem_erase hw))
      have := (mem_erase.mp hw).1; omega
    have hrem_er : remFinset u = remFinset (u.erase z) := by
      have := remFinset_insert_gt_even hmax hz_even
      rwa [insert_erase hzu] at this
    rw [hrem_er] at hzr
    exact (mem_erase.mp (remFinset_subset _ hzr)).1 rfl
  rw [hsub, remFinset_insert_pair hu_lt hR_odd (by omega), ih]
  rw [card_union_of_disjoint hrem_disj, hcard_uI, Nat.card_Icc]
  have hd_eq : d = 2 * u.card - (remFinset u).card := redFinset_add_card_eq_two_mul_sub
  have hle_rem : (remFinset u).card ≤ u.card := card_le_card (remFinset_subset u)
  have hthresh : ∀ k,
      2 * (u.card + (R' + 1 - L) + 1) - ((remFinset u).card + k) =
        2 * R' + 4 - (K + k) := fun k ↦ by
    change 2 * (u.card + (R' + 1 - L) + 1) - ((remFinset u).card + k) =
      2 * R' + 4 - (2 * L - d + k)
    omega
  by_cases hKR' : K ≤ R'
  · have hcond :
        R < 2 * (u.card + (R' + 1 - L) + 1) - ((remFinset u).card + (R' + 1 - K)) := by
      rw [hthresh (R' + 1 - K)]; omega
    split_ifs
    ext z; by_cases hzr : z ∈ remFinset u
    · simp [mem_insert, mem_union, hzr]
    · simp only [mem_insert, mem_union, mem_Icc, hzr, false_or]; omega
  · have hI0 : R' + 1 - K = 0 := by omega
    rw [hI0]; simp only [Nat.add_zero]
    by_cases hKR : K ≤ R
    · have hK_eq : K = R - 1 := by rw [Nat.even_iff] at hK_even hR'; omega
      have hcond : R < 2 * (u.card + (R' + 1 - L) + 1) - (remFinset u).card := by
        have := hthresh 0; rw [Nat.add_zero] at this; omega
      split_ifs
      ext z; by_cases hzr : z ∈ remFinset u
      · simp [mem_insert, mem_union, hzr]
      · simp only [mem_insert, mem_union, mem_Icc, hzr, false_or]; omega
    · have hcond : ¬ R < 2 * (u.card + (R' + 1 - L) + 1) - (remFinset u).card := by
        have := hthresh 0; rw [Nat.add_zero] at this; omega
      split_ifs
      have hI1 : Icc K R' = ∅ := Icc_eq_empty (by omega)
      have hI2 : Icc K R = ∅ := Icc_eq_empty (by omega)
      change remFinset u ∪ Icc K R' = remFinset u ∪ Icc K R
      rw [hI1, hI2]

private theorem remFinset_union_Icc_even_aux {u : Finset ℕ} {L : ℕ} (hu : u ⊆ range L)
    (hL : Even L) :
    ∀ k : ℕ, remFinset (u ∪ Icc L (L + 2 * k + 1)) =
      remFinset u ∪ Icc (2 * L - ((redFinset u).card + u.card)) (L + 2 * k + 1)
  | 0 => by
    let R := L + 2 * 0 + 1
    let d := (redFinset u).card + u.card
    have hd_le : d ≤ L := redFinset_add_card_le_of_subset_range_even hu hL
    have hd_even : Even d := even_card_redFinset_add_card u
    have hsub : u ∪ Icc L R = insert R (insert L u) := by
      ext z; by_cases hzu : z ∈ u
      · simp [mem_union, mem_insert, hzu]
      · simp only [mem_union, mem_Icc, mem_insert, hzu, false_or, or_false, R]; omega
    have hu_lt : ∀ z ∈ u, z < L := fun z hz ↦ mem_range.mp (hu hz)
    have hR_odd : ¬ Even R := by rw [Nat.even_iff] at hL ⊢; omega
    rw [hsub, remFinset_insert_pair hu_lt hR_odd (by omega)]
    have hd_eq : d = 2 * u.card - (remFinset u).card := redFinset_add_card_eq_two_mul_sub
    have hrem_le : (remFinset u).card ≤ u.card := card_le_card (remFinset_subset u)
    have h2u : 2 * (u.card + 1) - (remFinset u).card = d + 2 := by omega
    rw [h2u]
    by_cases hLd : d = L
    · have hcond : R < d + 2 := by omega
      split_ifs
      ext z; by_cases hzr : z ∈ remFinset u
      · simp [mem_insert, mem_union, hzr]
      · simp only [mem_insert, mem_union, mem_Icc, hzr, false_or, or_false, R]
        change z = L ∨ z = L + 2 * 0 + 1 ↔ 2 * L - d ≤ z ∧ z ≤ L + 2 * 0 + 1; omega
    · have hd2 : d + 2 ≤ L := by rw [Nat.even_iff] at hd_even hL; omega
      have hcond : ¬ R < d + 2 := by omega
      split_ifs
      have hI : Icc (2 * L - ((redFinset u).card + u.card)) (L + 2 * 0 + 1) = ∅ :=
        Icc_eq_empty_of_lt (by change L + 2 * 0 + 1 < 2 * L - d; omega)
      rw [hI, union_empty]
  | k + 1 => by
    have ih := remFinset_union_Icc_even_aux hu hL k
    have hR' : ¬ Even (L + 2 * k + 1) := by rw [Nat.even_iff] at hL ⊢; omega
    exact remFinset_union_Icc_step hu (by omega) hR' (by omega)
      ((redFinset_add_card_le_of_subset_range_even hu hL).trans (by omega)) ih

private theorem remFinset_union_Icc_odd_aux {u : Finset ℕ} {L : ℕ} (hu : u ⊆ range L)
    (hL : ¬ Even L) :
    ∀ k : ℕ, remFinset (u ∪ Icc L (L + 2 * k)) =
      remFinset u ∪ Icc (2 * L - ((redFinset u).card + u.card)) (L + 2 * k)
  | 0 => by
    let d := (redFinset u).card + u.card
    have hd_le : d ≤ L + 1 := redFinset_add_card_le_of_subset_range_odd hu hL
    have hd_even : Even d := even_card_redFinset_add_card u
    have hL_pos : 1 ≤ L := Nat.pos_of_ne_zero fun h0 ↦ hL (h0 ▸ Even.zero)
    have hu_lt : ∀ z ∈ u, z < L := fun z hz ↦ mem_range.mp (hu hz)
    have hsub : u ∪ Icc L (L + 2 * 0) = insert L u := by
      ext z; by_cases hzu : z ∈ u
      · simp [mem_insert, hzu]
      · simp only [mem_union, mem_Icc, mem_insert, hzu, false_or, or_false]; omega
    rw [hsub]
    by_cases hpred : L - 1 ∈ u
    · have hu'_lt : ∀ z ∈ u.erase (L - 1), z < L - 1 := fun z hz ↦ by
        have := mem_range.mp (hu (mem_of_mem_erase hz)); have := (mem_erase.mp hz).1; omega
      have hcard_er : (u.erase (L - 1)).card + 1 = u.card := card_erase_add_one hpred
      have hL1_even : Even (L - 1) := by rw [Nat.even_iff] at hL ⊢; omega
      have hrem_er : remFinset u = remFinset (u.erase (L - 1)) := by
        have := remFinset_insert_gt_even hu'_lt hL1_even; rwa [insert_erase hpred] at this
      have hins : insert L u = insert L (insert (L - 1) (u.erase (L - 1))) :=
        congrArg (insert L) (insert_erase hpred).symm
      rw [hins, remFinset_insert_pair hu'_lt hL (by omega), ← hrem_er]
      have hd_eq : d = 2 * u.card - (remFinset u).card := redFinset_add_card_eq_two_mul_sub
      have hrem_le : (remFinset u).card ≤ u.card := card_le_card (remFinset_subset u)
      have h2u : 2 * ((u.erase (L - 1)).card + 1) - (remFinset u).card = d := by omega
      rw [h2u]
      by_cases hdl : d = L + 1
      · have hcond : L < d := by omega
        split_ifs
        ext z; by_cases hzr : z ∈ remFinset u
        · simp [mem_insert, mem_union, hzr]
        · simp only [mem_insert, mem_union, mem_Icc, hzr, false_or, or_false]
          change z = L - 1 ∨ z = L ↔ 2 * L - d ≤ z ∧ z ≤ L + 2 * 0; omega
      · have hd1 : d + 1 ≤ L := by rw [Nat.even_iff] at hd_even hL; omega
        have hcond : ¬ L < d := by omega
        split_ifs
        have hI : Icc (2 * L - ((redFinset u).card + u.card)) (L + 2 * 0) = ∅ :=
          Icc_eq_empty_of_lt (by change L + 2 * 0 < 2 * L - d; omega)
        rw [hI, union_empty]
    · have hu_sub' : u ⊆ range (L - 1) := fun z hz ↦ by
        have := mem_range.mp (hu hz); have hne : z ≠ L - 1 := fun h ↦ hpred (h ▸ hz)
        exact mem_range.mpr (by omega)
      have hL1_even : Even (L - 1) := by rw [Nat.even_iff] at hL ⊢; omega
      have hd_le' : d ≤ L - 1 := redFinset_add_card_le_of_subset_range_even hu_sub' hL1_even
      rw [remFinset_insert_gt_not_pred hu_lt hpred]
      have hI : Icc (2 * L - ((redFinset u).card + u.card)) (L + 2 * 0) = ∅ :=
        Icc_eq_empty_of_lt (by change L + 2 * 0 < 2 * L - d; omega)
      rw [hI, union_empty]
  | k + 1 => by
    have ih := remFinset_union_Icc_odd_aux hu hL k
    have hR' : ¬ Even (L + 2 * k) := by rw [Nat.even_iff] at hL ⊢; omega
    exact remFinset_union_Icc_step hu (by omega) hR' (by omega)
      (redFinset_add_card_le_of_subset_range_odd hu hL) ih

/-- Closed-form removal law on `u ∪ Icc L R`: whenever `u ⊆ Finset.range L`, `L ≤ R`, and
`R` is odd (`¬ Even R`), `remFinset (u ∪ Icc L R)` equals
`remFinset u ∪ Icc (2 * L - ((redFinset u).card + u.card)) R`. -/
theorem remFinset_union_Icc {u : Finset ℕ} {L R : ℕ} (hu : u ⊆ range L) (hLR : L ≤ R)
    (hR : ¬ Even R) :
    remFinset (u ∪ Icc L R) =
      remFinset u ∪ Icc (2 * L - ((redFinset u).card + u.card)) R := by
  by_cases hL : Even L
  · have hlt : L < R := lt_of_le_of_ne hLR fun h ↦ hR (h ▸ hL)
    have hdiv : (R - L - 1) % 2 = 0 := by rw [Nat.even_iff] at hL hR; omega
    obtain ⟨k, hk⟩ : ∃ k, R = L + 2 * k + 1 := ⟨(R - L - 1) / 2, by omega⟩
    subst hk; exact remFinset_union_Icc_even_aux hu hL k
  · have hdiv : (R - L) % 2 = 0 := by rw [Nat.even_iff] at hL hR; omega
    obtain ⟨k, hk⟩ : ∃ k, R = L + 2 * k := ⟨(R - L) / 2, by omega⟩
    subst hk; exact remFinset_union_Icc_odd_aux hu hL k

/-- Closed-form reduction law on `u ∪ Icc L R` for `u ⊆ Finset.range L`, `L ≤ R`, and `¬ Even R`. -/
theorem redFinset_union_Icc {u : Finset ℕ} {L R : ℕ} (hu : u ⊆ range L) (hLR : L ≤ R)
    (hR : ¬ Even R) :
    redFinset (u ∪ Icc L R) =
      (redFinset u ∪ Icc L R) \ Icc (2 * L - ((redFinset u).card + u.card)) R := by
  rw [redFinset_def, remFinset_union_Icc hu hLR hR, redFinset_def]
  have hdisj1 : Disjoint (remFinset u) (Icc L R) := disjoint_left.mpr fun z hzr hzI ↦ by
    have := mem_range.mp (hu (remFinset_subset u hzr)); have := (mem_Icc.mp hzI).1; omega
  ext z; simp only [mem_sdiff, mem_union]
  by_cases hzr : z ∈ remFinset u
  · simp [hzr, remFinset_subset u hzr, disjoint_left.mp hdisj1 hzr]
  · simp [hzr]

end Papers.arxiv_2606_24840
