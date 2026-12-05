module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Takayuki Kuriyama, "Additive Bases from Primitive Dyck Words: Regular Underapproximations,
Motzkin Coding, and Digit Lifting", arXiv:2607.23521 (v1), https://arxiv.org/abs/2607.23521.
Original paper copyright (c) 2026 Takayuki Kuriyama, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2607_23521/README.md. -/

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic

/-!
# Finite Sumset Certificates for Primitive Dyck Numbers

This module provides a kernel-verified `ℕ`-bitmask sumset evaluator, a truncated dynamic-programming
sumset operator, and machine-checked proofs of all finite sumset and exceptional-set certificates
used in the additive basis classification of primitive Dyck numbers (`arXiv:2607.23521v1`). All
declarations live in `namespace Papers.arxiv_2607_23521`.

## Main declarations

- `listToSet`, `addMask`, `nsmulMask`, `boundedSumsetMask`, `allBitsSet`: bitmask representation of
  finite sets of natural numbers, iterated sumsets, bounded-order sumsets, and contiguous interval
  checks.
- `testBit_addMask`, `testBit_nsmulMask`, `testBit_boundedSumsetMask`,
  `Icc_subset_of_allBitsSet`, `Icc_subset_nsmul_of_allBitsSet`,
  `Icc_subset_add_nsmul_of_allBitsSet`: soundness and completeness theorems linking bitmask
  operations to pointwise set addition and iterated sumsets.
- `boundedSumsetStep`, `boundedSumsetDP`, `mem_boundedSumsetDP_iff`: truncated recursive dynamic
  programming for bounded sumsets and its exact characterization.
- `A0List`, `BList`, `AList`, `CList`, `A0Set`, `BSet`, `ASet`, `CSet`, `LList`, `HList`, `LSet`,
  `HSet`, `NpDSmallList`, `NpDSmallSet`, and their membership and set-equality API (`mem_A0Set`,
  `A0Set_eq`, etc.): explicit finite generator sets.
- `Icc_25_62_subset_six_A0`, `Icc_56_128_subset_B_add_five_A0`,
  `Icc_106_172_subset_two_B_add_four_A0`, `Icc_159_216_subset_three_B_add_three_A0`,
  `Icc_212_260_subset_four_B_add_two_A0`, `Icc_218_260_subset_six_A`,
  `Icc_258_524_subset_C_add_five_A`, `Icc_446_700_subset_two_C_add_four_A`,
  `Icc_648_876_subset_three_C_add_three_A`, `Icc_858_1052_subset_four_C_add_two_A`: finite interval
  certificates for the regular underapproximation.
- `Icc_215_254_subset_five_L`, `Icc_245_486_subset_H_add_four_L`,
  `Icc_439_674_subset_two_H_add_three_L`, `Icc_645_862_subset_three_H_add_two_L`,
  `Icc_855_1046_subset_four_H_add_L`, `notMem_five_L_209_210_211`: finite interval certificates and
  lower-endpoint exclusions for the five-summand covering.
- `small_multiples_of_four_fin_check`, `finite_exception_fin_check`, `finite_exception_eq`:
  exhaustive finite checks for small multiples of four and the exceptional set below `212`.

## Source correspondence

- `primitive_dyck_tkuriyama_arxiv.tex` (`arXiv:2607.23521v1`):
  -  (`\eqref{eq:E-small-certificate}`, `\eqref{eq:E-tail-certificate}`):
    `A0Set`, `BSet`, `ASet`, `CSet`, `Icc_25_62_subset_six_A0`,
    `Icc_56_128_subset_B_add_five_A0`, `Icc_106_172_subset_two_B_add_four_A0`,
    `Icc_159_216_subset_three_B_add_three_A0`, `Icc_212_260_subset_four_B_add_two_A0`,
    `Icc_218_260_subset_six_A`, `Icc_258_524_subset_C_add_five_A`,
    `Icc_446_700_subset_two_C_add_four_A`, `Icc_648_876_subset_three_C_add_three_A`,
    `Icc_858_1052_subset_four_C_add_two_A`.
  - `\eqref{eq:L-def}`, `\eqref{eq:H-def}`,
    (`\eqref{eq:finite-interval-certificate}`, `\eqref{eq:finite-five-lower-certificate}`):
    `LSet`, `HSet`, `Icc_215_254_subset_five_L`, `Icc_245_486_subset_H_add_four_L`,
    `Icc_439_674_subset_two_H_add_three_L`, `Icc_645_862_subset_three_H_add_two_L`,
    `Icc_855_1046_subset_four_H_add_L`, `notMem_five_L_209_210_211`.
  - : `NpDSmallSet`, `small_multiples_of_four_fin_check`.
  -  (`\eqref{eq:finiteexception}`): `finite_exception_fin_check`,
    `finite_exception_eq`.
  - : `boundedSumsetStep`, `boundedSumsetDP`, `mem_boundedSumsetDP_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_23521

open scoped Pointwise

/-! ### 1. Bitmask Sumset Evaluator -/

/-- Converts a list of natural numbers into the corresponding subset of `ℕ`. -/
def listToSet (xs : List ℕ) : Set ℕ :=
  {x | x ∈ xs}

/-- Membership characterization for `listToSet xs`. -/
@[simp]
theorem mem_listToSet {xs : List ℕ} {x : ℕ} : x ∈ listToSet xs ↔ x ∈ xs :=
  Iff.rfl

/-- Shifts a bitmask `mask` by every offset in `xs` and takes the bitwise OR, representing the
pointwise sum with `listToSet xs`. -/
def addMask (mask : ℕ) (xs : List ℕ) : ℕ :=
  xs.foldl (fun acc x ↦ acc ||| (mask <<< x)) 0

/-- Bitmask of the `k`-fold iterated sumset `k • listToSet xs`. -/
def nsmulMask (k : ℕ) (xs : List ℕ) : ℕ :=
  Nat.rec 1 (fun _ acc ↦ addMask acc xs) k

/-- Bitmask of the bounded-order sumset `⋃ j ≤ k, j • listToSet xs`. -/
def boundedSumsetMask (k : ℕ) (xs : List ℕ) : ℕ :=
  Nat.rec 1 (fun j acc ↦ acc ||| nsmulMask (j + 1) xs) k

/-- Checks whether every bit of `mask` in the closed interval `[lo, hi]` is `true`. -/
def allBitsSet (mask lo hi : ℕ) : Bool :=
  decide (lo ≤ hi + 1) && ((List.range (hi + 1 - lo)).all fun i ↦ mask.testBit (lo + i))

private lemma testBit_foldl_or_shiftLeft (mask init : ℕ) (xs : List ℕ) (n : ℕ) :
    (xs.foldl (fun acc x ↦ acc ||| (mask <<< x)) init).testBit n = true ↔
      init.testBit n = true ∨ ∃ a, mask.testBit a = true ∧ ∃ x ∈ xs, a + x = n := by
  induction xs generalizing init with
  | nil => simp
  | cons y ys ih =>
    rw [List.foldl_cons, ih]
    simp only [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true,
      decide_eq_true_eq, ge_iff_le, List.mem_cons, exists_eq_or_imp]
    constructor
    · rintro ((hinit | ⟨hyn, hmask⟩) | hrest)
      · exact Or.inl hinit
      · exact Or.inr ⟨n - y, hmask, Or.inl (Nat.sub_add_cancel hyn)⟩
      · exact Or.inr (hrest.imp fun a ⟨ha, h⟩ ↦ ⟨ha, Or.inr h⟩)
    · rintro (hinit | ⟨a, ha, rfl | hmem⟩)
      · exact Or.inl (Or.inl hinit)
      · exact Or.inl (Or.inr ⟨Nat.le_add_left y a, by simpa using ha⟩)
      · exact Or.inr ⟨a, ha, hmem⟩

/-- Bit `n` of `addMask mask xs` is `true` if and only if `n = a + x` for some `a` whose bit is set
in `mask` and some `x ∈ xs`. -/
theorem testBit_addMask (mask : ℕ) (xs : List ℕ) (n : ℕ) :
    (addMask mask xs).testBit n = true ↔
      ∃ a, mask.testBit a = true ∧ ∃ x ∈ xs, a + x = n := by
  rw [addMask, testBit_foldl_or_shiftLeft]
  simp

/-- Bit `n` of `nsmulMask k xs` is `true` if and only if `n ∈ k • listToSet xs`. -/
theorem testBit_nsmulMask (k : ℕ) (xs : List ℕ) (n : ℕ) :
    (nsmulMask k xs).testBit n = true ↔ n ∈ k • listToSet xs := by
  induction k generalizing n with
  | zero =>
    change (1 : ℕ).testBit n = true ↔ n ∈ 0 • listToSet xs
    rw [Nat.testBit_one_eq_true_iff_self_eq_zero, zero_nsmul, Set.mem_zero]
  | succ k ih =>
    change (addMask (nsmulMask k xs) xs).testBit n = true ↔ n ∈ (k + 1) • listToSet xs
    rw [testBit_addMask, succ_nsmul, Set.mem_add]
    simp only [ih, listToSet, Set.mem_ofPred_eq]

/-- Bit `n` of `boundedSumsetMask k xs` is `true` if and only if
`n ∈ ⋃ j ≤ k, j • listToSet xs`. -/
theorem testBit_boundedSumsetMask (k : ℕ) (xs : List ℕ) (n : ℕ) :
    (boundedSumsetMask k xs).testBit n = true ↔ n ∈ ⋃ j ≤ k, j • listToSet xs := by
  induction k with
  | zero =>
    change (1 : ℕ).testBit n = true ↔ n ∈ ⋃ j ≤ 0, j • listToSet xs
    simp [Nat.testBit_one_eq_true_iff_self_eq_zero]
  | succ k ih =>
    change (boundedSumsetMask k xs ||| nsmulMask (k + 1) xs).testBit n = true ↔
      n ∈ ⋃ j ≤ k + 1, j • listToSet xs
    rw [Nat.testBit_or, Bool.or_eq_true, ih, testBit_nsmulMask]
    simp only [Set.mem_iUnion, exists_prop]
    constructor
    · rintro (⟨j, hj, hnj⟩ | hn)
      · exact ⟨j, Nat.le_succ_of_le hj, hnj⟩
      · exact ⟨k + 1, le_rfl, hn⟩
    · rintro ⟨j, hj, hnj⟩
      rcases Nat.le_succ_iff.mp hj with hle | rfl
      · exact Or.inl ⟨j, hle, hnj⟩
      · exact Or.inr hnj

/-- If `allBitsSet mask lo hi = true`, then every integer in `Set.Icc lo hi` has its bit set in
`mask`. -/
theorem Icc_subset_of_allBitsSet (mask lo hi : ℕ)
    (h : allBitsSet mask lo hi = true) :
    Set.Icc lo hi ⊆ {n | mask.testBit n = true} := by
  intro n hn
  rw [Set.mem_Icc] at hn
  simp only [allBitsSet, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h
  have hbit := h.2 (n - lo) (by omega)
  rwa [Nat.add_sub_cancel' hn.1] at hbit

/-- Interval certificate bridge for `k • listToSet xs`: if `allBitsSet (nsmulMask k xs) lo hi`
evaluates to `true`, then `Set.Icc lo hi ⊆ k • listToSet xs`. -/
theorem Icc_subset_nsmul_of_allBitsSet (k : ℕ) (xs : List ℕ) (lo hi : ℕ)
    (h : allBitsSet (nsmulMask k xs) lo hi = true) :
    Set.Icc lo hi ⊆ k • listToSet xs := by
  intro n hn
  rw [← testBit_nsmulMask]
  exact Icc_subset_of_allBitsSet _ lo hi h hn

private lemma testBit_iterate_addMask (k : ℕ) (xs : List ℕ) (mask n : ℕ) :
    (Nat.iterate (fun m ↦ addMask m xs) k mask).testBit n = true ↔
      ∃ a, mask.testBit a = true ∧ ∃ b ∈ k • listToSet xs, a + b = n := by
  induction k generalizing mask with
  | zero =>
    simp [Nat.iterate]
  | succ k ih =>
    change (Nat.iterate (fun m ↦ addMask m xs) k (addMask mask xs)).testBit n = true ↔ _
    rw [ih (addMask mask xs), succ_nsmul]
    constructor
    · rintro ⟨c, hc, b, hb, rfl⟩
      obtain ⟨a, ha, x, hx, rfl⟩ := (testBit_addMask mask xs c).mp hc
      exact ⟨a, ha, b + x, Set.add_mem_add hb hx, by omega⟩
    · rintro ⟨a, ha, y, hy, rfl⟩
      obtain ⟨b, hb, x, hx, rfl⟩ := Set.mem_add.mp hy
      exact ⟨a + x, (testBit_addMask mask xs (a + x)).mpr ⟨a, ha, x, hx, rfl⟩, b, hb, by omega⟩

/-- Interval certificate bridge for mixed two-set sumsets `k₁ • listToSet xs + k₂ • listToSet ys`:
if `allBitsSet (Nat.iterate (fun m ↦ addMask m xs) k₁ (nsmulMask k₂ ys)) lo hi` evaluates to
`true`, then `Set.Icc lo hi ⊆ k₁ • listToSet xs + k₂ • listToSet ys`. -/
theorem Icc_subset_add_nsmul_of_allBitsSet (k₁ k₂ : ℕ) (xs ys : List ℕ) (lo hi : ℕ)
    (h : allBitsSet
      (Nat.iterate (fun m ↦ addMask m xs) k₁ (nsmulMask k₂ ys)) lo hi = true) :
    Set.Icc lo hi ⊆ k₁ • listToSet xs + k₂ • listToSet ys := by
  intro n hn
  have hbit := Icc_subset_of_allBitsSet _ lo hi h hn
  obtain ⟨a, ha, b, hb, rfl⟩ := (testBit_iterate_addMask k₁ xs (nsmulMask k₂ ys) n).mp hbit
  rw [testBit_nsmulMask] at ha
  rw [Nat.add_comm]
  exact Set.add_mem_add hb ha

/-! ### 2. Truncated Dynamic-Programming Sumset Operator -/

/-- One step of truncated finite-set addition, retaining elements of `S + X` at most `U`. -/
def boundedSumsetStep (U : ℕ) (S X : Finset ℕ) : Finset ℕ :=
  (S + X).filter (· ≤ U)

/-- Truncated recursive dynamic programming for bounded-order sumsets up to cutoff `U` and
summand count `k`. -/
def boundedSumsetDP (U k : ℕ) (X : Finset ℕ) : Finset ℕ :=
  Nat.rec {0} (fun _ acc ↦ insert 0 (boundedSumsetStep U acc X)) k

/-- Exact characterization of `boundedSumsetDP U k X`: an integer `n` belongs to
`boundedSumsetDP U k X` if and only if `n ≤ U` and `n` is a sum of at most `k` elements of `X`. -/
theorem mem_boundedSumsetDP_iff (U k : ℕ) (X : Finset ℕ) (n : ℕ) :
    n ∈ boundedSumsetDP U k X ↔ n ≤ U ∧ n ∈ ⋃ j ≤ k, j • (X : Set ℕ) := by
  induction k generalizing n with
  | zero =>
    change n ∈ ({0} : Finset ℕ) ↔ n ≤ U ∧ n ∈ ⋃ j ≤ 0, j • (X : Set ℕ)
    simp only [Finset.mem_singleton, Set.mem_iUnion, exists_prop, Nat.le_zero, exists_eq_left,
      zero_nsmul, Set.mem_zero]
    exact ⟨fun h ↦ ⟨h ▸ Nat.zero_le U, h⟩, And.right⟩
  | succ k ih =>
    change n ∈ insert 0 (boundedSumsetStep U (boundedSumsetDP U k X) X) ↔
      n ≤ U ∧ n ∈ ⋃ j ≤ k + 1, j • (X : Set ℕ)
    rw [Finset.mem_insert, boundedSumsetStep, Finset.mem_filter, Finset.mem_add]
    simp only [ih, Set.mem_iUnion, exists_prop]
    constructor
    · rintro (rfl | ⟨⟨a, ⟨_, j, hj, haj⟩, x, hx, rfl⟩, hnU⟩)
      · exact ⟨Nat.zero_le U, 0, Nat.zero_le _, by simp⟩
      · exact ⟨hnU, j + 1, Nat.succ_le_succ hj, by
          rw [succ_nsmul]
          exact Set.add_mem_add haj hx⟩
    · rintro ⟨hnU, j, hj, hnj⟩
      cases j with
      | zero =>
        simp only [zero_nsmul, Set.mem_zero] at hnj
        exact Or.inl hnj
      | succ j =>
        rw [succ_nsmul, Set.mem_add] at hnj
        obtain ⟨a, haj, x, hx, rfl⟩ := hnj
        exact Or.inr ⟨⟨a, ⟨le_trans (Nat.le_add_right a x) hnU, j, Nat.succ_le_succ_iff.mp hj,
          haj⟩, x, hx, rfl⟩, hnU⟩

/-! ### 3. Explicit Finite Generator Sets -/

/-- List of base-$4$ values for the small regular seed set `A₀`. -/
def A0List : List ℕ :=
  [0, 3, 13, 14]

/-- List of base-$4$ values for the auxiliary regular set `B`. -/
def BList : List ℕ :=
  [53, 54, 57, 58]

/-- List of positive base-$4$ values for the regular seed set `A`. -/
def AList : List ℕ :=
  [3, 13, 14, 53, 54, 57, 58]

/-- List of base-$4$ values for the auxiliary regular set `C`. -/
def CList : List ℕ :=
  [213, 214, 217, 218, 229, 230, 233, 234]

/-- Small regular seed set `A₀ = {0, 3, 13, 14}`. -/
def A0Set : Set ℕ :=
  listToSet A0List

/-- Auxiliary regular set `B = {53, 54, 57, 58}`. -/
def BSet : Set ℕ :=
  listToSet BList

/-- Positive regular seed set `A = {3, 13, 14, 53, 54, 57, 58}`. -/
def ASet : Set ℕ :=
  listToSet AList

/-- Auxiliary regular set `C = {213, 214, 217, 218, 229, 230, 233, 234}`. -/
def CSet : Set ℕ :=
  listToSet CList

/-- List of halved primitive Dyck numbers in generations `1`, `2`, and `3`. -/
def LList : List ℕ :=
  [3, 13, 14, 53, 54, 57, 58, 60]

/-- List of halved primitive Dyck numbers in generation `4`. -/
def HList : List ℕ :=
  [213, 214, 217, 218, 220, 229, 230, 233, 234, 236, 241, 242, 244, 248]

/-- Halved primitive Dyck numbers of generations at most `3`,
`L = {3, 13, 14, 53, 54, 57, 58, 60}`. -/
def LSet : Set ℕ :=
  listToSet LList

/-- Generation-`4` halved primitive Dyck numbers `H`. -/
def HSet : Set ℕ :=
  listToSet HList

/-- List of positive primitive Dyck numbers below `100`. -/
def NpDSmallList : List ℕ :=
  [2, 12, 52, 56]

/-- Set of positive primitive Dyck numbers below `100`, `{2, 12, 52, 56}`. -/
def NpDSmallSet : Set ℕ :=
  {2, 12, 52, 56}

/-- Membership characterization for `A0Set`. -/
@[simp]
theorem mem_A0Set {x : ℕ} : x ∈ A0Set ↔ x = 0 ∨ x = 3 ∨ x = 13 ∨ x = 14 := by
  simp [A0Set, A0List]

/-- Membership characterization for `BSet`. -/
@[simp]
theorem mem_BSet {x : ℕ} : x ∈ BSet ↔ x = 53 ∨ x = 54 ∨ x = 57 ∨ x = 58 := by
  simp [BSet, BList]

/-- Membership characterization for `ASet`. -/
@[simp]
theorem mem_ASet {x : ℕ} :
    x ∈ ASet ↔ x = 3 ∨ x = 13 ∨ x = 14 ∨ x = 53 ∨ x = 54 ∨ x = 57 ∨ x = 58 := by
  simp [ASet, AList]

/-- Membership characterization for `CSet`. -/
@[simp]
theorem mem_CSet {x : ℕ} :
    x ∈ CSet ↔
      x = 213 ∨ x = 214 ∨ x = 217 ∨ x = 218 ∨ x = 229 ∨ x = 230 ∨ x = 233 ∨ x = 234 := by
  simp [CSet, CList]

/-- Membership characterization for `LSet`. -/
@[simp]
theorem mem_LSet {x : ℕ} :
    x ∈ LSet ↔ x = 3 ∨ x = 13 ∨ x = 14 ∨ x = 53 ∨ x = 54 ∨ x = 57 ∨ x = 58 ∨ x = 60 := by
  simp [LSet, LList]

/-- Membership characterization for `HSet`. -/
@[simp]
theorem mem_HSet {x : ℕ} :
    x ∈ HSet ↔
      x = 213 ∨ x = 214 ∨ x = 217 ∨ x = 218 ∨ x = 220 ∨ x = 229 ∨ x = 230 ∨
        x = 233 ∨ x = 234 ∨ x = 236 ∨ x = 241 ∨ x = 242 ∨ x = 244 ∨ x = 248 := by
  simp [HSet, HList]

/-- Membership characterization for `NpDSmallSet`. -/
@[simp]
theorem mem_NpDSmallSet {x : ℕ} : x ∈ NpDSmallSet ↔ x = 2 ∨ x = 12 ∨ x = 52 ∨ x = 56 := by
  simp [NpDSmallSet]

/-- Set-extensional presentation of `A0Set`. -/
theorem A0Set_eq : A0Set = {0, 3, 13, 14} := by
  ext x
  simp

/-- Set-extensional presentation of `BSet`. -/
theorem BSet_eq : BSet = {53, 54, 57, 58} := by
  ext x
  simp

/-- Set-extensional presentation of `ASet`. -/
theorem ASet_eq : ASet = {3, 13, 14, 53, 54, 57, 58} := by
  ext x
  simp

/-- Set-extensional presentation of `CSet`. -/
theorem CSet_eq : CSet = {213, 214, 217, 218, 229, 230, 233, 234} := by
  ext x
  simp

/-- Set-extensional presentation of `LSet`. -/
theorem LSet_eq : LSet = {3, 13, 14, 53, 54, 57, 58, 60} := by
  ext x
  simp

/-- Set-extensional presentation of `HSet`. -/
theorem HSet_eq :
    HSet = {213, 214, 217, 218, 220, 229, 230, 233, 234, 236, 241, 242, 244, 248} := by
  ext x
  simp

/-! ### 4. Finite Interval Certificates for the Regular Family -/

private lemma Icc_subset_of_split {S : Set ℕ} {lo mid hi : ℕ}
    (h₁ : Set.Icc lo mid ⊆ S) (h₂ : Set.Icc (mid + 1) hi ⊆ S) :
    Set.Icc lo hi ⊆ S := by
  intro n hn
  rcases le_or_gt n mid with hle | hgt
  · exact h₁ ⟨hn.1, hle⟩
  · exact h₂ ⟨hgt, hn.2⟩

/-- `[25, 62] ⊆ 6 • A0Set`. -/
theorem Icc_25_62_subset_six_A0 : Set.Icc 25 62 ⊆ 6 • A0Set :=
  Icc_subset_nsmul_of_allBitsSet 6 A0List 25 62 (by decide)

/-- `[56, 128] ⊆ BSet + 5 • A0Set`. -/
theorem Icc_56_128_subset_B_add_five_A0 : Set.Icc 56 128 ⊆ BSet + 5 • A0Set := by
  rw [← one_nsmul BSet]
  exact Icc_subset_add_nsmul_of_allBitsSet 1 5 BList A0List 56 128 (by decide)

/-- `[106, 172] ⊆ 2 • BSet + 4 • A0Set`. -/
theorem Icc_106_172_subset_two_B_add_four_A0 : Set.Icc 106 172 ⊆ 2 • BSet + 4 • A0Set :=
  Icc_subset_add_nsmul_of_allBitsSet 2 4 BList A0List 106 172 (by decide)

/-- `[159, 216] ⊆ 3 • BSet + 3 • A0Set`. -/
theorem Icc_159_216_subset_three_B_add_three_A0 : Set.Icc 159 216 ⊆ 3 • BSet + 3 • A0Set :=
  Icc_subset_add_nsmul_of_allBitsSet 3 3 BList A0List 159 216 (by decide)

/-- `[212, 260] ⊆ 4 • BSet + 2 • A0Set`. -/
theorem Icc_212_260_subset_four_B_add_two_A0 : Set.Icc 212 260 ⊆ 4 • BSet + 2 • A0Set :=
  Icc_subset_add_nsmul_of_allBitsSet 4 2 BList A0List 212 260 (by decide)

/-- `[218, 260] ⊆ 6 • ASet`. -/
theorem Icc_218_260_subset_six_A : Set.Icc 218 260 ⊆ 6 • ASet :=
  Icc_subset_nsmul_of_allBitsSet 6 AList 218 260 (by decide)

/-- `[258, 524] ⊆ CSet + 5 • ASet`. -/
theorem Icc_258_524_subset_C_add_five_A : Set.Icc 258 524 ⊆ CSet + 5 • ASet := by
  rw [← one_nsmul CSet]
  exact Icc_subset_of_split
    (Icc_subset_add_nsmul_of_allBitsSet 1 5 CList AList 258 395 (by decide))
    (Icc_subset_add_nsmul_of_allBitsSet 1 5 CList AList 396 524 (by decide))

/-- `[446, 700] ⊆ 2 • CSet + 4 • ASet`. -/
theorem Icc_446_700_subset_two_C_add_four_A : Set.Icc 446 700 ⊆ 2 • CSet + 4 • ASet :=
  Icc_subset_of_split
    (Icc_subset_add_nsmul_of_allBitsSet 2 4 CList AList 446 575 (by decide))
    (Icc_subset_add_nsmul_of_allBitsSet 2 4 CList AList 576 700 (by decide))

/-- `[648, 876] ⊆ 3 • CSet + 3 • ASet`. -/
theorem Icc_648_876_subset_three_C_add_three_A : Set.Icc 648 876 ⊆ 3 • CSet + 3 • ASet :=
  Icc_subset_add_nsmul_of_allBitsSet 3 3 CList AList 648 876 (by decide)

/-- `[858, 1052] ⊆ 4 • CSet + 2 • ASet`. -/
theorem Icc_858_1052_subset_four_C_add_two_A : Set.Icc 858 1052 ⊆ 4 • CSet + 2 • ASet :=
  Icc_subset_add_nsmul_of_allBitsSet 4 2 CList AList 858 1052 (by decide)

/-! ### 5. Finite Interval Certificates for the Full Family -/

/-- `[215, 254] ⊆ 5 • LSet`. -/
theorem Icc_215_254_subset_five_L : Set.Icc 215 254 ⊆ 5 • LSet :=
  Icc_subset_nsmul_of_allBitsSet 5 LList 215 254 (by decide)

/-- `[245, 486] ⊆ HSet + 4 • LSet`. -/
theorem Icc_245_486_subset_H_add_four_L : Set.Icc 245 486 ⊆ HSet + 4 • LSet := by
  rw [← one_nsmul HSet]
  exact Icc_subset_of_split
    (Icc_subset_add_nsmul_of_allBitsSet 1 4 HList LList 245 370 (by decide))
    (Icc_subset_add_nsmul_of_allBitsSet 1 4 HList LList 371 486 (by decide))

/-- `[439, 674] ⊆ 2 • HSet + 3 • LSet`. -/
theorem Icc_439_674_subset_two_H_add_three_L : Set.Icc 439 674 ⊆ 2 • HSet + 3 • LSet :=
  Icc_subset_of_split
    (Icc_subset_add_nsmul_of_allBitsSet 2 3 HList LList 439 560 (by decide))
    (Icc_subset_add_nsmul_of_allBitsSet 2 3 HList LList 561 674 (by decide))

/-- `[645, 862] ⊆ 3 • HSet + 2 • LSet`. -/
theorem Icc_645_862_subset_three_H_add_two_L : Set.Icc 645 862 ⊆ 3 • HSet + 2 • LSet :=
  Icc_subset_add_nsmul_of_allBitsSet 3 2 HList LList 645 862 (by decide)

/-- `[855, 1046] ⊆ 4 • HSet + LSet`. -/
theorem Icc_855_1046_subset_four_H_add_L : Set.Icc 855 1046 ⊆ 4 • HSet + LSet := by
  rw [← one_nsmul LSet]
  exact Icc_subset_add_nsmul_of_allBitsSet 4 1 HList LList 855 1046 (by decide)

private lemma notMem_boundedSumset_of_testBit_eq_false (k : ℕ) (xs : List ℕ) (n : ℕ)
    (h : (boundedSumsetMask k xs).testBit n = false) :
    n ∉ ⋃ j ≤ k, j • listToSet xs := by
  rw [← testBit_boundedSumsetMask, h]
  exact Bool.false_ne_true

/-- None of `209`, `210`, or `211` is a sum of at most `5` elements of `LSet`. -/
theorem notMem_five_L_209_210_211 :
    209 ∉ (⋃ j ≤ 5, j • LSet) ∧
    210 ∉ (⋃ j ≤ 5, j • LSet) ∧
    211 ∉ (⋃ j ≤ 5, j • LSet) :=
  ⟨notMem_boundedSumset_of_testBit_eq_false 5 LList 209 (by decide),
   notMem_boundedSumset_of_testBit_eq_false 5 LList 210 (by decide),
   notMem_boundedSumset_of_testBit_eq_false 5 LList 211 (by decide)⟩

/-! ### 6. Small Multiples of Four and Exceptional-Set Certificates -/

private lemma NpDSmallSet_eq : NpDSmallSet = listToSet NpDSmallList := by
  ext x
  simp [NpDSmallSet, listToSet, NpDSmallList]

/-- Among positive multiples of `4` strictly below `100`, `44` is the unique integer not
representable as a sum of at most `6` elements of `NpDSmallSet`. -/
theorem small_multiples_of_four_fin_check :
    ∀ N : ℕ, 0 < N → N < 100 → 4 ∣ N →
      (N ∉ (⋃ j ≤ 6, j • NpDSmallSet) ↔ N = 44) := by
  have hcheck : ((List.range 100).all fun N ↦
      if decide (0 < N) && (N % 4 == 0) then
        (!(boundedSumsetMask 6 NpDSmallList).testBit N) == (N == 44)
      else true) = true := by
    decide
  intro N hpos hlt hdvd
  have hitem := List.all_eq_true.mp hcheck N (List.mem_range.mpr hlt)
  have hcond : (decide (0 < N) && (N % 4 == 0)) = true := by
    simp [hpos, Nat.mod_eq_zero_of_dvd hdvd]
  simp only [hcond, ↓reduceIte, beq_iff_eq] at hitem
  rw [NpDSmallSet_eq, ← testBit_boundedSumsetMask]
  cases hbit : (boundedSumsetMask 6 NpDSmallList).testBit N
  · simp only [Bool.false_eq_true, not_false_eq_true, true_iff]
    rw [hbit, Bool.not_false] at hitem
    exact beq_iff_eq.mp hitem.symm
  · simp only [not_true_eq_false, false_iff]
    rw [hbit, Bool.not_true] at hitem
    intro hN
    subst hN
    contradiction

private lemma testBit_shiftLeft_iff_mem_image (c m n : ℕ) :
    (m <<< c).testBit n = true ↔ n ∈ (c + ·) '' {a | m.testBit a = true} := by
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, Set.mem_image]
  constructor
  · rintro ⟨hcn, hm⟩
    exact ⟨n - c, hm, Nat.add_sub_cancel' hcn⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨Nat.le_add_right c a, by simpa using ha⟩

/-- Exhaustive check on `[0, 211]` of the exceptional set for six-summand representations. -/
theorem finite_exception_fin_check :
    ∀ m : ℕ, m ≤ 211 →
      (m ∉ ((⋃ j ≤ 5, j • LSet) ∪ ((1 + ·) '' (⋃ j ≤ 3, j • LSet)) ∪
        ((2 + ·) '' (⋃ j ≤ 1, j • LSet))) ↔
      m ∈ ({8, 11, 24, 38, 49, 50, 51, 209, 210, 211} : Set ℕ)) := by
  let coverMask : ℕ :=
    boundedSumsetMask 5 LList |||
      (boundedSumsetMask 3 LList <<< 1) |||
      (boundedSumsetMask 1 LList <<< 2)
  let excList : List ℕ :=
    [8, 11, 24, 38, 49, 50, 51, 209, 210, 211]
  have hcheck : ((List.range 212).all fun m ↦
      (!coverMask.testBit m) == excList.contains m) = true := by
    decide
  intro m hm211
  have hitem := List.all_eq_true.mp hcheck m (List.mem_range.mpr (by omega))
  rw [beq_iff_eq] at hitem
  have hmask (k : ℕ) :
      {a | (boundedSumsetMask k LList).testBit a = true} = ⋃ j ≤ k, j • LSet := by
    ext a
    exact testBit_boundedSumsetMask k LList a
  have hcover : m ∈ ((⋃ j ≤ 5, j • LSet) ∪ ((1 + ·) '' (⋃ j ≤ 3, j • LSet)) ∪
      ((2 + ·) '' (⋃ j ≤ 1, j • LSet))) ↔ coverMask.testBit m = true := by
    simp only [coverMask, Nat.testBit_or, Bool.or_eq_true, Set.mem_union,
      testBit_shiftLeft_iff_mem_image, hmask]
    rw [show LSet = listToSet LList from rfl, ← testBit_boundedSumsetMask 5 LList m]
  have hexc : m ∈ ({8, 11, 24, 38, 49, 50, 51, 209, 210, 211} : Set ℕ) ↔
      excList.contains m = true := by
    simp [excList]
  rw [hcover, hexc, ← hitem]
  cases coverMask.testBit m <;> simp

/-- Exact equality for the exceptional set on `[0, 211]` in the six-summand classification. -/
theorem finite_exception_eq :
    {m : ℕ | m ≤ 211 ∧ m ∉ ((⋃ j ≤ 5, j • LSet) ∪ ((1 + ·) '' (⋃ j ≤ 3, j • LSet)) ∪
      ((2 + ·) '' (⋃ j ≤ 1, j • LSet)))} =
    {8, 11, 24, 38, 49, 50, 51, 209, 210, 211} := by
  ext m
  change m ≤ 211 ∧ m ∉ _ ↔ m ∈ ({8, 11, 24, 38, 49, 50, 51, 209, 210, 211} : Set ℕ)
  constructor
  · rintro ⟨hm211, hnot⟩
    exact (finite_exception_fin_check m hm211).mp hnot
  · intro hm
    have hm211 : m ≤ 211 := by
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact ⟨hm211, (finite_exception_fin_check m hm211).mpr hm⟩

end Papers.arxiv_2607_23521
