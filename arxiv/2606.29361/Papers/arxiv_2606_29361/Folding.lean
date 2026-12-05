module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ricky Cipollini, "A sharp 5/8 bound for an
   Erdős–Sós pairwise-sums problem", arXiv:2606.29361, https://arxiv.org/abs/2606.29361.
   Original paper copyright (c) 2026 Ricky Cipollini, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2606_29361.Defs
public import Mathlib.Basic.Real.Basic

import Papers.arxiv_2606_29361.FoldedAdditive
import Mathlib.Tactic.Linarith

/-!
# The Folding Lemma

This module formalizes Section 3 ("Folding a triple-free set around a pivot", Lemma `lem:folding`)
of Ricky Cipollini's proof of the `5/8` bound on Erdős Problem 865 (`arXiv:2606.29361`), showing
that folding a triple-free set `A` around a pivot `h ∈ A` produces a folded-sum-free set `B_h`
modulo `h` whose collisions lie in the exterior `E` and yielding the bound
`|X| + |Y| ≤ (5 / 4) * h - |E \ C(B_h)| + 1`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_29361.add_notMem_of_mem_pivotBoth`: distinct elements `x, y ∈ B_h`
  cannot have `x + y ∈ A`.
* `Papers.arxiv_2606_29361.isFoldedSumFree_pivotBoth`: `B_h` is folded-sum-free modulo `h`.
* `Papers.arxiv_2606_29361.foldedCollisions_pivotBoth_subset_pivotExterior`: collision inclusion
  `C(B_h) ⊆ E`.
* `Papers.arxiv_2606_29361.four_mul_card_pivotLeft_add_card_pivotRight_le`: integer form
  `4 * (|X| + |Y|) + 4 * |E \ C(B_h)| ≤ 5 * h + 4` of the folding bound.
* `Papers.arxiv_2606_29361.card_pivotLeft_add_card_pivotRight_le` and
  `Papers.arxiv_2606_29361.card_pivotLeft_add_card_pivotRight_le_simple`: the two real-valued
  inequalities of Lemma `lem:folding`.
* `Papers.arxiv_2606_29361.isFoldedSumFree_pivotBoth_benchmark_eight_six` and
  `Papers.arxiv_2606_29361.folding_benchmark_eight_six`: concrete sanity checks on the
  `7`-element triple-free set `{1, 2, 4, 5, 6, 7, 8}` with `N = 8` and `h = 6`.

## Source correspondence

* Section 3 (`Erdos865.tex`, lines 241–292, `\eqref{eq:collisions-empty}`, Lemma
  `\label{lem:folding}`): `isFoldedSumFree_pivotBoth`,
  `foldedCollisions_pivotBoth_subset_pivotExterior`,
  `four_mul_card_pivotLeft_add_card_pivotRight_le`,
  `card_pivotLeft_add_card_pivotRight_le`, and
  `card_pivotLeft_add_card_pivotRight_le_simple`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_29361

/-! ### Section 3: Folded sum-freeness and collisions around a pivot -/

/-- For a triple-free set `A` with pivot `h ∈ A`, no two distinct elements `x, y ∈ B_h` have
`x + y ∈ A`, because `x, y, h` would otherwise form a pairwise-sum triple. -/
theorem add_notMem_of_mem_pivotBoth {N h x y : ℕ} {A : Finset ℕ}
    (hTF : IsTripleFree A) (hh : h ∈ A)
    (hx : x ∈ pivotBoth N A h) (hy : y ∈ pivotBoth N A h) (hxy : x ≠ y) :
    x + y ∉ A := by
  intro hxyA
  rcases mem_pivotBoth_iff.mp hx with ⟨-, hxh_lt, hxA, -, hhxA⟩
  rcases mem_pivotBoth_iff.mp hy with ⟨-, hyh_lt, hyA, -, hhyA⟩
  have hxh : x ≠ h := Nat.ne_of_lt hxh_lt
  have hyh : y ≠ h := Nat.ne_of_lt hyh_lt
  have hxhA : x + h ∈ A := by
    rw [add_comm]
    exact hhxA
  have hyhA : y + h ∈ A := by
    rw [add_comm]
    exact hhyA
  exact (isTripleFree_iff.mp hTF) x hxA y hyA h hh hxy hxh hyh hxyA hxhA hyhA

/-- Folding a triple-free set `A` around a pivot `h ∈ A` produces a folded-sum-free set `B_h`
modulo `h`. -/
theorem isFoldedSumFree_pivotBoth {N h : ℕ} {A : Finset ℕ}
    (hTF : IsTripleFree A) (hh : h ∈ A) :
    IsFoldedSumFree h (pivotBoth N A h) := by
  rw [isFoldedSumFree_iff_mod_notMem (pivotBoth_subset_Icc N A h)]
  intro x hx y hy hxy
  have hnot : x + y ∉ A := add_notMem_of_mem_pivotBoth hTF hh hx hy hxy
  constructor
  · intro heq
    exact hnot (heq ▸ hh)
  · intro hmod
    rcases mem_pivotBoth_iff.mp hx with ⟨-, hxh_lt, -, -, -⟩
    rcases mem_pivotBoth_iff.mp hy with ⟨-, hyh_lt, -, -, -⟩
    rcases mem_pivotBoth_iff.mp hmod with ⟨-, -, hmodA, -, hhmodA⟩
    by_cases hlt : x + y < h
    · rw [Nat.mod_eq_of_lt hlt] at hmodA
      exact hnot hmodA
    · have hle : h ≤ x + y := Nat.le_of_not_lt hlt
      have hmod_sub : (x + y) % h = x + y - h := by
        rw [Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt (by omega)]
      rw [hmod_sub] at hhmodA
      have hsum : h + (x + y - h) = x + y := by omega
      rw [hsum] at hhmodA
      exact hnot hhmodA

/-- Every folded collision of `B_h` around a pivot `h ∈ A` in a triple-free set `A` lies in the
exterior coordinate set `E = [1, h - 1] \ (X ∪ Y)`. -/
theorem foldedCollisions_pivotBoth_subset_pivotExterior {N h : ℕ} {A : Finset ℕ}
    (hTF : IsTripleFree A) (hh : h ∈ A) :
    foldedCollisions h (pivotBoth N A h) ⊆ pivotExterior N A h := by
  intro r hr
  have hrIcc : r ∈ Finset.Icc 1 (h - 1) :=
    foldedCollisions_subset_Icc (pivotBoth_subset_Icc N A h) hr
  rcases Finset.mem_Icc.mp hrIcc with ⟨hr1, hrh_le⟩
  have hrh : r < h := by omega
  rcases mem_foldedCollisions.mp hr with ⟨hr_low, hr_high⟩
  have hr_notL : r ∉ pivotLeft A h := by
    intro hrL
    rcases mem_foldedLowSums.mp hr_low with ⟨x, hx, y, hy, hxy, -, hsum⟩
    have hrA : r ∈ A := (mem_pivotLeft.mp hrL).2.2
    rw [← hsum] at hrA
    exact add_notMem_of_mem_pivotBoth hTF hh hx hy hxy hrA
  have hr_notR : r ∉ pivotRight N A h := by
    intro hrR
    rcases mem_foldedHighSums.mp hr_high with ⟨u, hu, v, hv, huv, hgt, hdiff⟩
    have hhrA : h + r ∈ A := (mem_pivotRight.mp hrR).2.2.2
    have huv_eq : u + v = h + r := by omega
    rw [← huv_eq] at hhrA
    exact add_notMem_of_mem_pivotBoth hTF hh hu hv huv hhrA
  exact mem_pivotExterior.mpr ⟨hr1, hrh, hr_notL, hr_notR⟩

/-! ### Section 3: Cardinality decomposition and the folding lemma -/

/-- The collision set `C(B_h)` and its exterior complement `E \ C(B_h)` partition `E`. -/
theorem card_pivotExterior_sdiff_foldedCollisions {N h : ℕ} {A : Finset ℕ}
    (hTF : IsTripleFree A) (hh : h ∈ A) :
    (pivotExterior N A h \ foldedCollisions h (pivotBoth N A h)).card +
        (foldedCollisions h (pivotBoth N A h)).card =
      (pivotExterior N A h).card := by
  have hsub := foldedCollisions_pivotBoth_subset_pivotExterior (N := N) hTF hh
  have hsdiff :
      (pivotExterior N A h \ foldedCollisions h (pivotBoth N A h)).card =
        (pivotExterior N A h).card - (foldedCollisions h (pivotBoth N A h)).card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
  have hle := Finset.card_le_card hsub
  omega

/-- Natural-number inclusion-exclusion identity around a pivot `h ∈ A`:
`|X| + |Y| + |E \ C(B_h)| + |C(B_h)| = (h - 1) + |B_h|`. -/
theorem card_pivotLeft_add_card_pivotRight_add_card_sdiff {N h : ℕ} {A : Finset ℕ}
    (hTF : IsTripleFree A) (hh : h ∈ A) :
    (pivotLeft A h).card + (pivotRight N A h).card +
        (pivotExterior N A h \ foldedCollisions h (pivotBoth N A h)).card +
        (foldedCollisions h (pivotBoth N A h)).card =
      h - 1 + (pivotBoth N A h).card := by
  have hXY := card_pivotLeft_add_card_pivotRight N A h
  have hE := card_pivotExterior_sdiff_foldedCollisions (N := N) hTF hh
  have hEle : (pivotExterior N A h).card ≤ h - 1 := by
    have hle := Finset.card_le_card (pivotExterior_subset_Icc N A h)
    rw [Nat.card_Icc] at hle
    omega
  omega

/-- Real-valued inclusion-exclusion identity around a pivot `h ∈ A`:
`|X| + |Y| = (h - 1 : ℕ) + |B_h| - |C(B_h)| - |E \ C(B_h)|`. -/
theorem card_pivotLeft_add_card_pivotRight_eq_sub {N h : ℕ} {A : Finset ℕ}
    (hTF : IsTripleFree A) (hh : h ∈ A) :
    ((pivotLeft A h).card : ℝ) + ((pivotRight N A h).card : ℝ) =
      ((h - 1 : ℕ) : ℝ) + ((pivotBoth N A h).card : ℝ) -
        ((foldedCollisions h (pivotBoth N A h)).card : ℝ) -
        ((pivotExterior N A h \ foldedCollisions h (pivotBoth N A h)).card : ℝ) := by
  have hnat := card_pivotLeft_add_card_pivotRight_add_card_sdiff (N := N) hTF hh
  have hreal :
      (((pivotLeft A h).card + (pivotRight N A h).card +
          (pivotExterior N A h \ foldedCollisions h (pivotBoth N A h)).card +
          (foldedCollisions h (pivotBoth N A h)).card : ℕ) : ℝ) =
        ((h - 1 + (pivotBoth N A h).card : ℕ) : ℝ) := by
    exact_mod_cast hnat
  push_cast at hreal
  linarith

/-- Integer form of the folding lemma: around any pivot `h ∈ A` of a triple-free set `A`,
`4 * (|X| + |Y|) + 4 * |E \ C(B_h)| ≤ 5 * h + 4`. -/
theorem four_mul_card_pivotLeft_add_card_pivotRight_le {N h : ℕ} {A : Finset ℕ}
    (hTF : IsTripleFree A) (hh : h ∈ A) :
    4 * ((pivotLeft A h).card + (pivotRight N A h).card) +
        4 * (pivotExterior N A h \ foldedCollisions h (pivotBoth N A h)).card ≤
      5 * h + 4 := by
  by_cases hh0 : h = 0
  · subst hh0
    have hX : (pivotLeft A 0).card = 0 := by
      have hsub : pivotLeft A 0 ⊆ Finset.Icc 1 (0 - 1) := pivotLeft_subset_Icc A 0
      have hle := Finset.card_le_card hsub
      rw [Nat.card_Icc] at hle
      omega
    have hY : (pivotRight N A 0).card = 0 := by
      have hsub : pivotRight N A 0 ⊆ Finset.Icc 1 (0 - 1) := pivotRight_subset_Icc N A 0
      have hle := Finset.card_le_card hsub
      rw [Nat.card_Icc] at hle
      omega
    have hE : (pivotExterior N A 0).card = 0 := by
      have hsub : pivotExterior N A 0 ⊆ Finset.Icc 1 (0 - 1) := pivotExterior_subset_Icc N A 0
      have hle := Finset.card_le_card hsub
      rw [Nat.card_Icc] at hle
      omega
    have hEC : (pivotExterior N A 0 \ foldedCollisions 0 (pivotBoth N A 0)).card ≤
        (pivotExterior N A 0).card := Finset.card_le_card Finset.sdiff_subset
    omega
  · have hpos : 1 ≤ h := Nat.pos_of_ne_zero hh0
    have hid := card_pivotLeft_add_card_pivotRight_add_card_sdiff (N := N) hTF hh
    have hfolded :=
      four_mul_card_le_add_four_mul_foldedCollisions
        (pivotBoth_subset_Icc N A h) (isFoldedSumFree_pivotBoth hTF hh)
    omega

/-- The folding lemma: for any triple-free set `A` and pivot `h ∈ A`,
`|X| + |Y| ≤ (5 / 4) * h - |E \ C(B_h)| + 1`. -/
theorem card_pivotLeft_add_card_pivotRight_le {N h : ℕ} {A : Finset ℕ}
    (hTF : IsTripleFree A) (hh : h ∈ A) :
    ((pivotLeft A h).card : ℝ) + ((pivotRight N A h).card : ℝ) ≤
      (5 / 4 : ℝ) * (h : ℝ) -
        ((pivotExterior N A h \ foldedCollisions h (pivotBoth N A h)).card : ℝ) + 1 := by
  have hnat := four_mul_card_pivotLeft_add_card_pivotRight_le (N := N) hTF hh
  have hreal :
      ((4 * ((pivotLeft A h).card + (pivotRight N A h).card) +
          4 * (pivotExterior N A h \ foldedCollisions h (pivotBoth N A h)).card : ℕ) : ℝ) ≤
        ((5 * h + 4 : ℕ) : ℝ) := by
    exact_mod_cast hnat
  push_cast at hreal
  linarith

/-- Weakened folding lemma obtained by dropping the nonnegative exterior remainder term:
`|X| + |Y| ≤ (5 / 4) * h + 1`. -/
theorem card_pivotLeft_add_card_pivotRight_le_simple {N h : ℕ} {A : Finset ℕ}
    (hTF : IsTripleFree A) (hh : h ∈ A) :
    ((pivotLeft A h).card : ℝ) + ((pivotRight N A h).card : ℝ) ≤
      (5 / 4 : ℝ) * (h : ℝ) + 1 := by
  have hmain := card_pivotLeft_add_card_pivotRight_le (N := N) hTF hh
  have hnonneg :
      (0 : ℝ) ≤
        ((pivotExterior N A h \ foldedCollisions h (pivotBoth N A h)).card : ℝ) :=
    Nat.cast_nonneg _
  linarith

/-! ### Concrete sanity check on `{1, 2, 4, 5, 6, 7, 8}` with `N = 8`, `h = 6` -/

/-- On `A = {1, 2, 4, 5, 6, 7, 8}` with pivot `h = 6`, the left set is `{1, 2, 4, 5}`. -/
theorem pivotLeft_benchmark_eight_six :
    pivotLeft {1, 2, 4, 5, 6, 7, 8} 6 = {1, 2, 4, 5} := by
  ext r
  simp only [mem_pivotLeft, Finset.mem_insert, Finset.mem_singleton]
  omega

/-- On `A = {1, 2, 4, 5, 6, 7, 8}` with `N = 8` and `h = 6`, the right set is `{1, 2}`. -/
theorem pivotRight_benchmark_eight_six :
    pivotRight 8 {1, 2, 4, 5, 6, 7, 8} 6 = {1, 2} := by
  ext r
  simp only [mem_pivotRight, Finset.mem_insert, Finset.mem_singleton]
  omega

/-- On `A = {1, 2, 4, 5, 6, 7, 8}` with `N = 8` and `h = 6`, `B_6 = {1, 2}`. -/
theorem pivotBoth_benchmark_eight_six :
    pivotBoth 8 {1, 2, 4, 5, 6, 7, 8} 6 = {1, 2} := by
  rw [pivotBoth_def, pivotLeft_benchmark_eight_six, pivotRight_benchmark_eight_six]
  ext r
  simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
  omega

/-- On `A = {1, 2, 4, 5, 6, 7, 8}` with `N = 8` and `h = 6`, `E = {3}`. -/
theorem pivotExterior_benchmark_eight_six :
    pivotExterior 8 {1, 2, 4, 5, 6, 7, 8} 6 = {3} := by
  ext r
  simp only [mem_pivotExterior_iff, Finset.mem_insert, Finset.mem_singleton]
  omega

/-- On `A = {1, 2, 4, 5, 6, 7, 8}` with `N = 8` and `h = 6`, `B_6` has no folded collisions. -/
theorem foldedCollisions_pivotBoth_benchmark_eight_six :
    foldedCollisions 6 (pivotBoth 8 {1, 2, 4, 5, 6, 7, 8} 6) = ∅ := by
  rw [pivotBoth_benchmark_eight_six, Finset.eq_empty_iff_forall_notMem]
  intro r hr
  rcases mem_foldedHighSums.mp (mem_foldedCollisions.mp hr).2 with ⟨x, hx, y, hy, -, hgt, -⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  omega

/-- Concrete verification that `B_6 = {1, 2}` is folded-sum-free modulo `6`. -/
theorem isFoldedSumFree_pivotBoth_benchmark_eight_six :
    IsFoldedSumFree 6 (pivotBoth 8 {1, 2, 4, 5, 6, 7, 8} 6) := by
  have hmem : 6 ∈ ({1, 2, 4, 5, 6, 7, 8} : Finset ℕ) := by simp
  exact isFoldedSumFree_pivotBoth isTripleFree_benchmark_eight hmem

/-- Nontriviality and strictness check for the folding lemma on `A = {1, 2, 4, 5, 6, 7, 8}`
(`N = 8`, `h = 6`): `|B_6| = 2`, `|E \ C(B_6)| = 1`, `IsFoldedSumFree 6 B_6`, and
`|X| + |Y| = 6 < 15 / 2`. -/
theorem folding_benchmark_eight_six :
    (pivotBoth 8 {1, 2, 4, 5, 6, 7, 8} 6).card = 2 ∧
      (pivotExterior 8 {1, 2, 4, 5, 6, 7, 8} 6 \
        foldedCollisions 6 (pivotBoth 8 {1, 2, 4, 5, 6, 7, 8} 6)).card = 1 ∧
      IsFoldedSumFree 6 (pivotBoth 8 {1, 2, 4, 5, 6, 7, 8} 6) ∧
      ((pivotLeft {1, 2, 4, 5, 6, 7, 8} 6).card : ℝ) +
          ((pivotRight 8 {1, 2, 4, 5, 6, 7, 8} 6).card : ℝ) = 6 ∧
      ((pivotLeft {1, 2, 4, 5, 6, 7, 8} 6).card : ℝ) +
          ((pivotRight 8 {1, 2, 4, 5, 6, 7, 8} 6).card : ℝ) <
        (5 / 4 : ℝ) * (6 : ℝ) -
          ((pivotExterior 8 {1, 2, 4, 5, 6, 7, 8} 6 \
            foldedCollisions 6 (pivotBoth 8 {1, 2, 4, 5, 6, 7, 8} 6)).card : ℝ) + 1 := by
  have hB : pivotBoth 8 {1, 2, 4, 5, 6, 7, 8} 6 = {1, 2} := pivotBoth_benchmark_eight_six
  have hX : pivotLeft {1, 2, 4, 5, 6, 7, 8} 6 = {1, 2, 4, 5} := pivotLeft_benchmark_eight_six
  have hY : pivotRight 8 {1, 2, 4, 5, 6, 7, 8} 6 = {1, 2} := pivotRight_benchmark_eight_six
  have hE : pivotExterior 8 {1, 2, 4, 5, 6, 7, 8} 6 = {3} := pivotExterior_benchmark_eight_six
  have hC : foldedCollisions 6 (pivotBoth 8 {1, 2, 4, 5, 6, 7, 8} 6) = ∅ :=
    foldedCollisions_pivotBoth_benchmark_eight_six
  have hOK : IsFoldedSumFree 6 (pivotBoth 8 {1, 2, 4, 5, 6, 7, 8} 6) :=
    isFoldedSumFree_pivotBoth_benchmark_eight_six
  have hcardB : (pivotBoth 8 {1, 2, 4, 5, 6, 7, 8} 6).card = 2 := by
    rw [hB]
    decide
  have hcardEC :
      (pivotExterior 8 {1, 2, 4, 5, 6, 7, 8} 6 \
        foldedCollisions 6 (pivotBoth 8 {1, 2, 4, 5, 6, 7, 8} 6)).card = 1 := by
    rw [hE, hC, Finset.sdiff_empty, Finset.card_singleton]
  have hcardX : (pivotLeft {1, 2, 4, 5, 6, 7, 8} 6).card = 4 := by
    rw [hX]
    decide
  have hcardY : (pivotRight 8 {1, 2, 4, 5, 6, 7, 8} 6).card = 2 := by
    rw [hY]
    decide
  refine ⟨hcardB, hcardEC, hOK, ?_, ?_⟩
  · rw [hcardX, hcardY]
    norm_num
  · rw [hcardX, hcardY, hcardEC]
    linarith

end Papers.arxiv_2606_29361
