module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Dougherty-Bliss, Alejandro B.
   Galván, Michaela A. Polley, David Shuster, "Enumerating separable derangements",
   arXiv:2608.27583, https://arxiv.org/abs/2608.27583. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.PermutationPattern.SeparableDerangement
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Combinatorics.Enumerative.Schroder
import TauCeti.Algebra.Polynomial.Laurent.Coeff

/-!
# Core Definitions for Enumerating Separable Derangements

Foundational definitions for Robert Dougherty-Bliss, Alejandro B. Galván, Michaela A. Polley, and
David Shuster, *Enumerating separable derangements* (`arXiv:2608.27583`), stated on canonical
`PatternPerm`, `derangements`, `PowerSeries`, and `LaurentPolynomial` carriers:

- Diagonal occupation (`HasOccupiedDiag`) and its behavior under inversion, direct sum, and
  skew sum (`hasOccupiedDiag_directSum_iff`, `hasOccupiedDiag_skewSum_iff`).
- Separable permutation and derangement counts `s_n` (`sepCount`), `s^+_n` (`sumSepCount`),
  `s^-_n` (`skewSepCount`), and `b_n` (`sepDerCount`), with `b_n = s_n - a_{n,0}`.
- Diagonal counts `a_{n,k}` (`sepDiagCount`), `a^+_{n,k}` (`sumSepDiagCount`), and `a^-_{n,k}`
  (`skewSepDiagCount`), diagonal generating functions `C(x, q)` (`diagGenFun`) in
  `PowerSeries (LaurentPolynomial ℤ)`, the $q$-Hadamard product `hadamardQ`, and the $S_n$
  example for $n = 1, 2, 3$.

## Source correspondence

- Sections 1–4 of `paper_draft_2.tex` (`\label{sec:background}`, `\label{sec:dgfs}`,
  `\label{defn:dgf}`, `\label{defn:sequences}`, `\label{fig:defn_diag_gen}`,
  `\label{fig:sn_example}`).
-/

public section

namespace Papers.arxiv_2608_27583

open PatternPerm

/-! ### Occupied diagonals on permutations -/

section OccupiedDiagonals

/-- A permutation `π : PatternPerm` has an occupied `k`-th diagonal when there exists a position
`i : Fin π.size` such that `i - π(i) = k` in `ℤ`. This matches `i - σ(i) = k` in 1-based
indexing. -/
def HasOccupiedDiag (π : PatternPerm) (k : ℤ) : Prop :=
  ∃ i : Fin π.size, (i.val : ℤ) - ((π.perm i).val : ℤ) = k

theorem hasOccupiedDiag_def (π : PatternPerm) (k : ℤ) :
    HasOccupiedDiag π k ↔ ∃ i : Fin π.size, (i.val : ℤ) - ((π.perm i).val : ℤ) = k :=
  Iff.rfl

@[grind =] theorem hasOccupiedDiag_iff (π : PatternPerm) (k : ℤ) :
    HasOccupiedDiag π k ↔ ∃ i : Fin π.size, (i.val : ℤ) - ((π.perm i).val : ℤ) = k :=
  Iff.rfl

/-- Computable decidability of `HasOccupiedDiag`. -/
instance instDecidableRelHasOccupiedDiag : DecidableRel HasOccupiedDiag :=
  fun π k ↦ inferInstanceAs
    (Decidable (∃ i : Fin π.size, (i.val : ℤ) - ((π.perm i).val : ℤ) = k))

/-- Every occupied diagonal `k` of a permutation `π` satisfies `|k| < π.size`. -/
theorem abs_lt_size_of_hasOccupiedDiag {π : PatternPerm} {k : ℤ} (h : HasOccupiedDiag π k) :
    |k| < (π.size : ℤ) := by
  rcases h with ⟨i, rfl⟩
  have hi : (i.val : ℤ) < π.size := Int.ofNat_lt.mpr i.isLt
  have hpi : ((π.perm i).val : ℤ) < π.size := Int.ofNat_lt.mpr (π.perm i).isLt
  rw [abs_lt]
  constructor <;> omega

/-- Diagonal `0` is occupied in `π` iff `π` is not a derangement. -/
theorem hasOccupiedDiag_zero_iff_not_isDerangement (π : PatternPerm) :
    HasOccupiedDiag π 0 ↔ ¬ π.IsDerangement := by
  rw [hasOccupiedDiag_iff, isDerangement_iff]
  push Not
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, Fin.ext (by omega)⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, by rw [hi]; ring⟩

/-- Inversion negates occupied diagonal indices: `π⁻¹` occupies diagonal `k` iff `π` occupies
diagonal `-k`. -/
@[simp, grind =] theorem hasOccupiedDiag_inv_iff (π : PatternPerm) (k : ℤ) :
    HasOccupiedDiag π.inv k ↔ HasOccupiedDiag π (-k) := by
  rw [hasOccupiedDiag_iff, hasOccupiedDiag_iff]
  constructor
  · rintro ⟨j, hj⟩
    refine ⟨π.inv.perm j, ?_⟩
    have hpi := congrArg Fin.val (perm_apply_perm_inv π j)
    omega
  · rintro ⟨i, hi⟩
    refine ⟨π.perm i, ?_⟩
    have hij := congrArg Fin.val (perm_inv_apply_perm π i)
    omega

/-- The singleton permutation `perm1` occupies only diagonal `0`. -/
@[simp, grind =] theorem hasOccupiedDiag_perm1_iff (k : ℤ) :
    HasOccupiedDiag perm1 k ↔ k = 0 := by
  rw [hasOccupiedDiag_iff]
  constructor
  · rintro ⟨i, hi⟩
    have hi0 : i.val = 0 := Nat.lt_one_iff.mp (lt_of_lt_of_eq i.isLt size_perm1)
    have hpi0 : (perm1.perm i).val = 0 :=
      Nat.lt_one_iff.mp (lt_of_lt_of_eq (perm1.perm i).isLt size_perm1)
    omega
  · rintro rfl
    refine ⟨⟨0, perm1.size_pos⟩, ?_⟩
    have hpi0 : (perm1.perm ⟨0, perm1.size_pos⟩).val = 0 :=
      Nat.lt_one_iff.mp (lt_of_lt_of_eq (perm1.perm ⟨0, perm1.size_pos⟩).isLt size_perm1)
    dsimp only
    omega

/-- Diagonal `k` is occupied in a direct sum `σ ⊕ τ` iff it is occupied in `σ` or in `τ`. -/
@[simp, grind =] theorem hasOccupiedDiag_directSum_iff (σ τ : PatternPerm) (k : ℤ) :
    HasOccupiedDiag (σ.directSum τ) k ↔ HasOccupiedDiag σ k ∨ HasOccupiedDiag τ k := by
  rw [hasOccupiedDiag_iff, hasOccupiedDiag_iff, hasOccupiedDiag_iff]
  constructor
  · rintro ⟨x, hx⟩
    have hxlt : x.val < σ.size + τ.size := x.isLt
    rw [val_perm_directSum] at hx
    by_cases h : x.val < σ.size
    · rw [dite_eq_left h] at hx
      exact Or.inl ⟨⟨x.val, h⟩, hx⟩
    · rw [dite_eq_right h] at hx
      refine Or.inr ⟨⟨x.val - σ.size, by omega⟩, ?_⟩
      dsimp only
      omega
  · rintro (⟨i, hi⟩ | ⟨j, hj⟩)
    · refine ⟨Fin.castAdd τ.size i, ?_⟩
      rw [perm_directSum_castAdd]
      simpa using hi
    · refine ⟨Fin.natAdd σ.size j, ?_⟩
      rw [perm_directSum_natAdd]
      simp only [Fin.val_natAdd]
      omega

/-- Diagonal `k` is occupied in a skew sum `σ ⊖ τ` iff either `k + τ.size` is occupied in `σ` or
`k - σ.size` is occupied in `τ`. -/
@[simp, grind =] theorem hasOccupiedDiag_skewSum_iff (σ τ : PatternPerm) (k : ℤ) :
    HasOccupiedDiag (σ.skewSum τ) k ↔
      HasOccupiedDiag σ (k + (τ.size : ℤ)) ∨ HasOccupiedDiag τ (k - (σ.size : ℤ)) := by
  rw [hasOccupiedDiag_iff, hasOccupiedDiag_iff, hasOccupiedDiag_iff]
  constructor
  · rintro ⟨x, hx⟩
    have hxlt : x.val < σ.size + τ.size := x.isLt
    rw [val_perm_skewSum] at hx
    by_cases h : x.val < σ.size
    · rw [dite_eq_left h] at hx
      refine Or.inl ⟨⟨x.val, h⟩, ?_⟩
      dsimp only
      omega
    · rw [dite_eq_right h] at hx
      refine Or.inr ⟨⟨x.val - σ.size, by omega⟩, ?_⟩
      dsimp only
      omega
  · rintro (⟨i, hi⟩ | ⟨j, hj⟩)
    · refine ⟨Fin.castAdd τ.size i, ?_⟩
      rw [perm_skewSum_castAdd]
      simp only [Fin.val_castAdd, Fin.val_addNat]
      omega
    · refine ⟨Fin.natAdd σ.size j, ?_⟩
      rw [perm_skewSum_natAdd]
      simp only [Fin.val_natAdd, Fin.val_castLE]
      omega

/-- In a skew sum `σ ⊖ τ`, shifted diagonals from `σ` (which are `≤ σ.size - τ.size - 1`) and
shifted diagonals from `τ` (which are `≥ σ.size - τ.size + 1`) are strictly separated. -/
theorem skewSum_diag_disjoint (σ τ : PatternPerm) {j l : ℤ}
    (hj : HasOccupiedDiag σ j) (hl : HasOccupiedDiag τ l) :
    j - (τ.size : ℤ) < l + (σ.size : ℤ) := by
  have hj_lt := abs_lt.mp (abs_lt_size_of_hasOccupiedDiag hj)
  have hl_lt := abs_lt.mp (abs_lt_size_of_hasOccupiedDiag hl)
  omega

end OccupiedDiagonals

/-! ### Separable permutation and derangement counts -/

section Counts

/-- The finset of skew-sum decomposable separable permutations of size `n`. -/
def skewSepPermsOfSize (n : ℕ) : Finset PatternPerm :=
  (separablePermsOfSize n).filter IsSkewReducible

theorem skewSepPermsOfSize_def (n : ℕ) :
    skewSepPermsOfSize n = (separablePermsOfSize n).filter IsSkewReducible := by rfl

@[simp, grind =] theorem mem_skewSepPermsOfSize {n : ℕ} {π : PatternPerm} :
    π ∈ skewSepPermsOfSize n ↔ π.size = n ∧ π.IsSeparablePerm ∧ π.IsSkewReducible := by
  rw [skewSepPermsOfSize_def, Finset.mem_filter, mem_separablePermsOfSize, and_assoc]

@[simp] theorem skewSepPermsOfSize_zero : skewSepPermsOfSize 0 = ∅ := by
  simp [skewSepPermsOfSize_def]

@[simp] theorem skewSepPermsOfSize_one : skewSepPermsOfSize 1 = ∅ := by
  ext π
  simp only [mem_skewSepPermsOfSize, Finset.notMem_empty, iff_false, not_and]
  intro hsz _ hskew
  exact not_isSkewReducible_perm1 (eq_perm1_of_size_eq_one hsz ▸ hskew)

/-- For `n ≥ 2`, skew-reducible separable permutations coincide with sum-irreducible separable
permutations. -/
theorem skewSepPermsOfSize_eq_irr {n : ℕ} (hn : 2 ≤ n) :
    skewSepPermsOfSize n = irrSeparablePermsOfSize n := by
  ext π
  simp only [mem_skewSepPermsOfSize, mem_irrSeparablePermsOfSize]
  constructor
  · rintro ⟨hsz, hsep, hskew⟩
    exact ⟨hsz, hsep,
      (isSumIrreducible_iff_isSkewReducible_of_isSeparablePerm hsep (hsz ▸ hn)).mpr hskew⟩
  · rintro ⟨hsz, hsep, hirr⟩
    exact ⟨hsz, hsep,
      (isSumIrreducible_iff_isSkewReducible_of_isSeparablePerm hsep (hsz ▸ hn)).mp hirr⟩

/-- The number `s_n` of separable permutations of `[n]` (`0` when `n = 0`). -/
def sepCount (n : ℕ) : ℕ :=
  (separablePermsOfSize n).card

theorem sepCount_def (n : ℕ) : sepCount n = (separablePermsOfSize n).card := by rfl

/-- The number `s^+_n` of sum-decomposable separable permutations of `[n]`. -/
def sumSepCount (n : ℕ) : ℕ :=
  (redSeparablePermsOfSize n).card

theorem sumSepCount_def (n : ℕ) : sumSepCount n = (redSeparablePermsOfSize n).card := by rfl

/-- The number `s^-_n` of skew-sum-decomposable separable permutations of `[n]`. -/
def skewSepCount (n : ℕ) : ℕ :=
  (skewSepPermsOfSize n).card

theorem skewSepCount_def (n : ℕ) : skewSepCount n = (skewSepPermsOfSize n).card := by rfl

/-- The number `b_n` of separable derangements of `[n]` (`0` when `n ≤ 1`). -/
def sepDerCount (n : ℕ) : ℕ :=
  (separableDerangementsOfSize n).card

theorem sepDerCount_def (n : ℕ) : sepDerCount n = (separableDerangementsOfSize n).card := by rfl

@[simp] theorem sepCount_zero : sepCount 0 = 0 := by simp [sepCount_def]
@[simp] theorem sepCount_one : sepCount 1 = 1 := by simp [sepCount_def]

@[simp] theorem sumSepCount_zero : sumSepCount 0 = 0 := by
  rw [sumSepCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro π hπ
  have hsz := (mem_redSeparablePermsOfSize.mp hπ).1
  have := π.size_pos
  omega

@[simp] theorem sumSepCount_one : sumSepCount 1 = 0 := by simp [sumSepCount_def]
@[simp] theorem skewSepCount_zero : skewSepCount 0 = 0 := by simp [skewSepCount_def]
@[simp] theorem skewSepCount_one : skewSepCount 1 = 0 := by simp [skewSepCount_def]
@[simp] theorem sepDerCount_zero : sepDerCount 0 = 0 := by simp [sepDerCount_def]
@[simp] theorem sepDerCount_one : sepDerCount 1 = 0 := by simp [sepDerCount_def]

/-- West's theorem: `s_{n+1} = Nat.largeSchroder n` for all `n`. -/
theorem sepCount_succ_eq_largeSchroder (n : ℕ) : sepCount (n + 1) = Nat.largeSchroder n :=
  card_separablePermsOfSize n

/-- For `n ≥ 1`, `s_n = Nat.largeSchroder (n - 1)`. -/
theorem sepCount_eq_largeSchroder_pred {n : ℕ} (hn : 1 ≤ n) :
    sepCount n = Nat.largeSchroder (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact sepCount_succ_eq_largeSchroder m

/-- Symmetry `s^+_n = s^-_n` for all `n`. -/
theorem sumSepCount_eq_skewSepCount (n : ℕ) : sumSepCount n = skewSepCount n := by
  rcases Nat.lt_trichotomy n 2 with hn2 | rfl | hn2
  · have hn01 : n = 0 ∨ n = 1 := by omega
    rcases hn01 with rfl | rfl <;> simp
  · rw [sumSepCount_def, skewSepCount_def, skewSepPermsOfSize_eq_irr le_rfl]
    exact (card_irrSeparablePermsOfSize_eq_card_redSeparablePermsOfSize le_rfl).symm
  · rw [sumSepCount_def, skewSepCount_def, skewSepPermsOfSize_eq_irr hn2.le]
    exact (card_irrSeparablePermsOfSize_eq_card_redSeparablePermsOfSize hn2.le).symm

/-- For `n ≥ 2`, `s_n = s^+_n + s^-_n`. -/
theorem sepCount_eq_add {n : ℕ} (hn : 2 ≤ n) :
    sepCount n = sumSepCount n + skewSepCount n := by
  rw [sepCount_def, sumSepCount_def, skewSepCount_def, skewSepPermsOfSize_eq_irr hn, add_comm]
  exact (card_irr_add_card_red_eq_card_separablePermsOfSize n).symm

/-- Every separable derangement is separable, so `b_n ≤ s_n`. -/
theorem sepDerCount_le_sepCount (n : ℕ) : sepDerCount n ≤ sepCount n :=
  card_separableDerangementsOfSize_le n

end Counts

/-! ### Diagonal occupation counts -/

section DiagonalCounts

/-- Number `a_{n,k}` of permutations `π` of size `n` satisfying `C π` and having diagonal `k`
occupied. -/
def diagCount (C : PatternPerm → Prop) [DecidablePred C] (n : ℕ) (k : ℤ) : ℕ :=
  ((permsOfSize n).filter fun π ↦ C π ∧ HasOccupiedDiag π k).card

theorem diagCount_def (C : PatternPerm → Prop) [DecidablePred C] (n : ℕ) (k : ℤ) :
    diagCount C n k = ((permsOfSize n).filter fun π ↦ C π ∧ HasOccupiedDiag π k).card := by rfl

/-- Number `a_{n,k}` of separable permutations of length `n` with an occupied `k`-th diagonal. -/
def sepDiagCount (n : ℕ) (k : ℤ) : ℕ :=
  diagCount IsSeparablePerm n k

theorem sepDiagCount_def (n : ℕ) (k : ℤ) :
    sepDiagCount n k = diagCount IsSeparablePerm n k := by rfl

/-- Number `a^+_{n,k}` of sum-decomposable separable permutations of length `n` with an occupied
`k`-th diagonal. -/
def sumSepDiagCount (n : ℕ) (k : ℤ) : ℕ :=
  diagCount (fun π ↦ π.IsSeparablePerm ∧ π.IsSumReducible) n k

theorem sumSepDiagCount_def (n : ℕ) (k : ℤ) :
    sumSepDiagCount n k = diagCount (fun π ↦ π.IsSeparablePerm ∧ π.IsSumReducible) n k := by rfl

/-- Number `a^-_{n,k}` of skew-sum-decomposable separable permutations of length `n` with an
occupied `k`-th diagonal. -/
def skewSepDiagCount (n : ℕ) (k : ℤ) : ℕ :=
  diagCount (fun π ↦ π.IsSeparablePerm ∧ π.IsSkewReducible) n k

theorem skewSepDiagCount_def (n : ℕ) (k : ℤ) :
    skewSepDiagCount n k = diagCount (fun π ↦ π.IsSeparablePerm ∧ π.IsSkewReducible) n k := by rfl

/-- Cardinality characterization of `sepDiagCount n k` over `separablePermsOfSize n`. -/
theorem sepDiagCount_eq_card (n : ℕ) (k : ℤ) :
    sepDiagCount n k = ((separablePermsOfSize n).filter fun π ↦ HasOccupiedDiag π k).card := by
  rw [sepDiagCount_def, diagCount_def]
  congr 1; ext π; simp [and_assoc]

/-- Cardinality characterization of `sumSepDiagCount n k` over `redSeparablePermsOfSize n`. -/
theorem sumSepDiagCount_eq_card (n : ℕ) (k : ℤ) :
    sumSepDiagCount n k =
      ((redSeparablePermsOfSize n).filter fun π ↦ HasOccupiedDiag π k).card := by
  rw [sumSepDiagCount_def, diagCount_def]
  congr 1; ext π; simp [and_assoc]

/-- Cardinality characterization of `skewSepDiagCount n k` over `skewSepPermsOfSize n`. -/
theorem skewSepDiagCount_eq_card (n : ℕ) (k : ℤ) :
    skewSepDiagCount n k =
      ((skewSepPermsOfSize n).filter fun π ↦ HasOccupiedDiag π k).card := by
  rw [skewSepDiagCount_def, diagCount_def]
  congr 1; ext π; simp [and_assoc]

/-- Diagonal counts vanish outside `|k| < n`. -/
theorem diagCount_eq_zero_of_abs_ge (C : PatternPerm → Prop) [DecidablePred C]
    {n : ℕ} {k : ℤ} (hk : (n : ℤ) ≤ |k|) : diagCount C n k = 0 := by
  rw [diagCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro π hπ
  rw [mem_permsOfSize] at hπ
  rintro ⟨_, hdiag⟩
  have hlt := abs_lt_size_of_hasOccupiedDiag hdiag
  omega

@[simp] theorem diagCount_zero (C : PatternPerm → Prop) [DecidablePred C] (k : ℤ) :
    diagCount C 0 k = 0 := by
  simp [diagCount_def]

@[simp] theorem sepDiagCount_zero (k : ℤ) : sepDiagCount 0 k = 0 :=
  diagCount_zero _ k

@[simp] theorem sumSepDiagCount_zero (k : ℤ) : sumSepDiagCount 0 k = 0 :=
  diagCount_zero _ k

@[simp] theorem skewSepDiagCount_zero (k : ℤ) : skewSepDiagCount 0 k = 0 :=
  diagCount_zero _ k

/-- Separable diagonal count `a_{n,k}` vanishes whenever `|k| ≥ n`. -/
theorem sepDiagCount_eq_zero_of_abs_ge {n : ℕ} {k : ℤ} (hk : (n : ℤ) ≤ |k|) :
    sepDiagCount n k = 0 :=
  diagCount_eq_zero_of_abs_ge _ hk

/-- Sum-decomposable diagonal count `a^+_{n,k}` vanishes whenever `|k| ≥ n`. -/
theorem sumSepDiagCount_eq_zero_of_abs_ge {n : ℕ} {k : ℤ} (hk : (n : ℤ) ≤ |k|) :
    sumSepDiagCount n k = 0 :=
  diagCount_eq_zero_of_abs_ge _ hk

/-- Skew-decomposable diagonal count `a^-_{n,k}` vanishes whenever `|k| ≥ n`. -/
theorem skewSepDiagCount_eq_zero_of_abs_ge {n : ℕ} {k : ℤ} (hk : (n : ℤ) ≤ |k|) :
    skewSepDiagCount n k = 0 :=
  diagCount_eq_zero_of_abs_ge _ hk

@[simp] theorem sepDiagCount_one (k : ℤ) :
    sepDiagCount 1 k = if k = 0 then 1 else 0 := by
  rw [sepDiagCount_eq_card, separablePermsOfSize_one, Finset.filter_singleton]
  split_ifs with hk h0 h0
  · exact Finset.card_singleton _
  · exfalso; exact h0 ((hasOccupiedDiag_perm1_iff k).mp hk)
  · exfalso; exact hk ((hasOccupiedDiag_perm1_iff k).mpr h0)
  · exact Finset.card_empty

@[simp] theorem sumSepDiagCount_one (k : ℤ) : sumSepDiagCount 1 k = 0 := by
  rw [sumSepDiagCount_eq_card, redSeparablePermsOfSize_one, Finset.filter_empty, Finset.card_empty]

@[simp] theorem skewSepDiagCount_one (k : ℤ) : skewSepDiagCount 1 k = 0 := by
  rw [skewSepDiagCount_eq_card, skewSepPermsOfSize_one, Finset.filter_empty, Finset.card_empty]

/-- Bound `a_{n,k} ≤ s_n` for all `n : ℕ` and `k : ℤ`. -/
theorem sepDiagCount_le_sepCount (n : ℕ) (k : ℤ) : sepDiagCount n k ≤ sepCount n := by
  rw [sepDiagCount_eq_card, sepCount_def]
  exact Finset.card_filter_le _ _

/-- Bound `a^+_{n,k} ≤ s^+_n` for all `n : ℕ` and `k : ℤ`. -/
theorem sumSepDiagCount_le_sumSepCount (n : ℕ) (k : ℤ) :
    sumSepDiagCount n k ≤ sumSepCount n := by
  rw [sumSepDiagCount_eq_card, sumSepCount_def]
  exact Finset.card_filter_le _ _

/-- Bound `a^-_{n,k} ≤ s^-_n` for all `n : ℕ` and `k : ℤ`. -/
theorem skewSepDiagCount_le_skewSepCount (n : ℕ) (k : ℤ) :
    skewSepDiagCount n k ≤ skewSepCount n := by
  rw [skewSepDiagCount_eq_card, skewSepCount_def]
  exact Finset.card_filter_le _ _

/-- Complementing the main diagonal: `b_n = s_n - a_{n,0}`. -/
theorem sepDerCount_eq_sepCount_sub_sepDiagCount_zero (n : ℕ) :
    sepDerCount n = sepCount n - sepDiagCount n 0 := by
  rw [sepDerCount_def, sepCount_def, sepDiagCount_eq_card, separableDerangementsOfSize_def]
  have hpart := (separablePermsOfSize n).card_filter_add_card_filter_not IsDerangement
  have hcomp : ((separablePermsOfSize n).filter (fun π ↦ ¬ π.IsDerangement)).card =
      ((separablePermsOfSize n).filter (fun π ↦ HasOccupiedDiag π 0)).card := by
    congr 1; ext π
    simp only [Finset.mem_filter]
    exact and_congr_right fun _ ↦ (hasOccupiedDiag_zero_iff_not_isDerangement π).symm
  omega

/-- For `n ≥ 2`, `a_{n,k} = a^+_{n,k} + a^-_{n,k}`. -/
theorem sepDiagCount_eq_sumSepDiagCount_add_skewSepDiagCount {n : ℕ} (hn : 2 ≤ n) (k : ℤ) :
    sepDiagCount n k = sumSepDiagCount n k + skewSepDiagCount n k := by
  rw [sepDiagCount_eq_card, sumSepDiagCount_eq_card, skewSepDiagCount_eq_card,
    skewSepPermsOfSize_eq_irr hn, add_comm]
  have hdisj : Disjoint ((irrSeparablePermsOfSize n).filter fun π ↦ HasOccupiedDiag π k)
      ((redSeparablePermsOfSize n).filter fun π ↦ HasOccupiedDiag π k) :=
    (disjoint_irr_red n).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  rw [← Finset.card_union_of_disjoint hdisj, ← Finset.filter_union,
    irr_union_red_eq_separablePermsOfSize]

/-- Inversion symmetry: `a_{n,k} = a_{n,-k}`. -/
theorem sepDiagCount_neg (n : ℕ) (k : ℤ) : sepDiagCount n (-k) = sepDiagCount n k := by
  rw [sepDiagCount_eq_card, sepDiagCount_eq_card]
  refine Finset.card_bij (fun π _ ↦ π.inv) (fun π hπ ↦ ?_)
    (fun a _ b _ hab ↦ by simpa using congrArg PatternPerm.inv hab) (fun ρ hρ ↦ ?_)
  · simp only [Finset.mem_filter, mem_separablePermsOfSize] at hπ ⊢
    exact ⟨⟨by rw [size_inv, hπ.1.1], (isSeparablePerm_inv_iff π).mpr hπ.1.2⟩,
      (hasOccupiedDiag_inv_iff π k).mpr hπ.2⟩
  · simp only [Finset.mem_filter, mem_separablePermsOfSize] at hρ
    refine ⟨ρ.inv, Finset.mem_filter.mpr ⟨mem_separablePermsOfSize.mpr
      ⟨by rw [size_inv, hρ.1.1], (isSeparablePerm_inv_iff ρ).mpr hρ.1.2⟩, ?_⟩, inv_inv ρ⟩
    rw [hasOccupiedDiag_inv_iff, neg_neg]
    exact hρ.2

/-- Inversion symmetry for sum-decomposable separable permutations: `a^+_{n,-k} = a^+_{n,k}`. -/
theorem sumSepDiagCount_neg (n : ℕ) (k : ℤ) : sumSepDiagCount n (-k) = sumSepDiagCount n k := by
  rw [sumSepDiagCount_eq_card, sumSepDiagCount_eq_card]
  refine Finset.card_bij (fun π _ ↦ π.inv) (fun π hπ ↦ ?_)
    (fun a _ b _ hab ↦ by simpa using congrArg PatternPerm.inv hab) (fun ρ hρ ↦ ?_)
  · simp only [Finset.mem_filter, mem_redSeparablePermsOfSize] at hπ ⊢
    exact ⟨⟨by rw [size_inv, hπ.1.1], (isSeparablePerm_inv_iff π).mpr hπ.1.2.1,
      (isSumReducible_inv_iff π).mpr hπ.1.2.2⟩, (hasOccupiedDiag_inv_iff π k).mpr hπ.2⟩
  · simp only [Finset.mem_filter, mem_redSeparablePermsOfSize] at hρ
    refine ⟨ρ.inv, Finset.mem_filter.mpr ⟨mem_redSeparablePermsOfSize.mpr
      ⟨by rw [size_inv, hρ.1.1], (isSeparablePerm_inv_iff ρ).mpr hρ.1.2.1,
        (isSumReducible_inv_iff ρ).mpr hρ.1.2.2⟩, ?_⟩, inv_inv ρ⟩
    rw [hasOccupiedDiag_inv_iff, neg_neg]
    exact hρ.2

/-- Inversion symmetry for skew-decomposable separable permutations: `a^-_{n,-k} = a^-_{n,k}`. -/
theorem skewSepDiagCount_neg (n : ℕ) (k : ℤ) : skewSepDiagCount n (-k) = skewSepDiagCount n k := by
  rcases lt_or_ge n 2 with hn | hn
  · have hn01 : n = 0 ∨ n = 1 := by omega
    rcases hn01 with rfl | rfl <;> simp
  · have h1 := sepDiagCount_eq_sumSepDiagCount_add_skewSepDiagCount hn (-k)
    have h2 := sepDiagCount_eq_sumSepDiagCount_add_skewSepDiagCount hn k
    rw [sepDiagCount_neg, sumSepDiagCount_neg] at h1
    omega

end DiagonalCounts

/-! ### Generating functions and q-Hadamard product -/

section GeneratingFunctions

/-- Ordinary generating function `T(x) = ∑_{n≥1} s_n x^n` of separable permutations. -/
noncomputable def ogfT : PowerSeries ℤ := PowerSeries.mk fun n ↦ (sepCount n : ℤ)

/-- Ordinary generating function `T^⊕(x) = ∑_{n≥1} s^+_n x^n` of sum-decomposable separable
permutations. -/
noncomputable def ogfTPlus : PowerSeries ℤ := PowerSeries.mk fun n ↦ (sumSepCount n : ℤ)

/-- Ordinary generating function `T^⊖(x) = ∑_{n≥1} s^-_n x^n` of skew-sum-decomposable separable
permutations. -/
noncomputable def ogfTMinus : PowerSeries ℤ := PowerSeries.mk fun n ↦ (skewSepCount n : ℤ)

@[simp] theorem coeff_ogfT (n : ℕ) : PowerSeries.coeff n ogfT = (sepCount n : ℤ) :=
  PowerSeries.coeff_mk n _

@[simp] theorem coeff_ogfTPlus (n : ℕ) : PowerSeries.coeff n ogfTPlus = (sumSepCount n : ℤ) :=
  PowerSeries.coeff_mk n _

@[simp] theorem coeff_ogfTMinus (n : ℕ) : PowerSeries.coeff n ogfTMinus = (skewSepCount n : ℤ) :=
  PowerSeries.coeff_mk n _

private lemma laurent_coeff_add {R : Type*} [Semiring R] (p r : LaurentPolynomial R)
    (k : ℤ) : (p + r).coeff k = p.coeff k + r.coeff k := by
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]

private lemma laurent_coeff_sum {R ι : Type*} [Semiring R] (s : Finset ι)
    (f : ι → LaurentPolynomial R) (k : ℤ) :
    (∑ j ∈ s, f j).coeff k = ∑ j ∈ s, (f j).coeff k := by
  rw [AddMonoidAlgebra.coeff_sum, Finset.sum_apply']

/-- The `x^n`-coefficient of the diagonal generating function of `C` as a Laurent polynomial in
`q` supported in `(-n, n)`. -/
noncomputable def diagLaurent (C : PatternPerm → Prop) [DecidablePred C] (n : ℕ) :
    LaurentPolynomial ℤ :=
  ∑ k ∈ Finset.Ioo (-(n : ℤ)) (n : ℤ),
    LaurentPolynomial.C (diagCount C n k : ℤ) * LaurentPolynomial.T k

theorem diagLaurent_def (C : PatternPerm → Prop) [DecidablePred C] (n : ℕ) :
    diagLaurent C n = ∑ k ∈ Finset.Ioo (-(n : ℤ)) (n : ℤ),
      LaurentPolynomial.C (diagCount C n k : ℤ) * LaurentPolynomial.T k := by rfl

@[simp] theorem coeff_diagLaurent (C : PatternPerm → Prop) [DecidablePred C] (n : ℕ) (k : ℤ) :
    (diagLaurent C n).coeff k = (diagCount C n k : ℤ) := by
  rw [diagLaurent_def, laurent_coeff_sum]
  have hterm : ∀ j : ℤ,
      (LaurentPolynomial.C (diagCount C n j : ℤ) * LaurentPolynomial.T j).coeff k =
        if j = k then (diagCount C n k : ℤ) else 0 := fun j ↦ by
    rw [← LaurentPolynomial.T_mul, LaurentPolynomial.coeff_T_mul, LaurentPolynomial.C_apply]
    split_ifs with h1 h2
    · subst h2; rfl
    · omega
    · omega
    · rfl
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_Ioo]
  split_ifs with hk
  · rfl
  · have hge : (n : ℤ) ≤ |k| := by
      rcases le_total k 0 with hk0 | hk0
      · rw [abs_of_nonpos hk0]; omega
      · rw [abs_of_nonneg hk0]; omega
    rw [diagCount_eq_zero_of_abs_ge C hge, Nat.cast_zero]

/-- Diagonal generating function `C(x, q) = ∑_{n,k} a_{n,k} x^n q^k` in
`PowerSeries (LaurentPolynomial ℤ)`. -/
noncomputable def diagGenFun (C : PatternPerm → Prop) [DecidablePred C] :
    PowerSeries (LaurentPolynomial ℤ) :=
  PowerSeries.mk fun n ↦ diagLaurent C n

theorem diagGenFun_def (C : PatternPerm → Prop) [DecidablePred C] :
    diagGenFun C = PowerSeries.mk fun n ↦ diagLaurent C n := by rfl

@[simp] theorem coeff_diagGenFun (C : PatternPerm → Prop) [DecidablePred C] (n : ℕ) :
    PowerSeries.coeff n (diagGenFun C) = diagLaurent C n := by
  rw [diagGenFun_def, PowerSeries.coeff_mk]

/-- Bivariate coefficient `(x^n q^k)` of `diagGenFun C` equals `diagCount C n k`. -/
theorem coeff_coeff_diagGenFun (C : PatternPerm → Prop) [DecidablePred C]
    (n : ℕ) (k : ℤ) :
    (PowerSeries.coeff n (diagGenFun C)).coeff k = (diagCount C n k : ℤ) := by
  rw [coeff_diagGenFun, coeff_diagLaurent]

/-- Diagonal generating function `T(x, q)` for separable permutations. -/
noncomputable def dgfT : PowerSeries (LaurentPolynomial ℤ) :=
  diagGenFun IsSeparablePerm

/-- Diagonal generating function `T^⊕(x, q)` for sum-decomposable separable permutations. -/
noncomputable def dgfTPlus : PowerSeries (LaurentPolynomial ℤ) :=
  diagGenFun fun π ↦ π.IsSeparablePerm ∧ π.IsSumReducible

/-- Diagonal generating function `T^⊖(x, q)` for skew-sum-decomposable separable permutations. -/
noncomputable def dgfTMinus : PowerSeries (LaurentPolynomial ℤ) :=
  diagGenFun fun π ↦ π.IsSeparablePerm ∧ π.IsSkewReducible

@[simp] theorem coeff_coeff_dgfT (n : ℕ) (k : ℤ) :
    (PowerSeries.coeff n dgfT).coeff k = (sepDiagCount n k : ℤ) :=
  coeff_coeff_diagGenFun _ n k

@[simp] theorem coeff_coeff_dgfTPlus (n : ℕ) (k : ℤ) :
    (PowerSeries.coeff n dgfTPlus).coeff k = (sumSepDiagCount n k : ℤ) :=
  coeff_coeff_diagGenFun _ n k

@[simp] theorem coeff_coeff_dgfTMinus (n : ℕ) (k : ℤ) :
    (PowerSeries.coeff n dgfTMinus).coeff k = (skewSepDiagCount n k : ℤ) :=
  coeff_coeff_diagGenFun _ n k

/-- Termwise (`q`-Hadamard) product of two Laurent polynomials. -/
noncomputable def laurentHadamard {R : Type*} [CommSemiring R] (p r : LaurentPolynomial R) :
    LaurentPolynomial R :=
  ∑ k ∈ p.coeff.support ∩ r.coeff.support,
    LaurentPolynomial.C (p.coeff k * r.coeff k) * LaurentPolynomial.T k

theorem laurentHadamard_def {R : Type*} [CommSemiring R] (p r : LaurentPolynomial R) :
    laurentHadamard p r = ∑ k ∈ p.coeff.support ∩ r.coeff.support,
      LaurentPolynomial.C (p.coeff k * r.coeff k) * LaurentPolynomial.T k := by rfl

@[simp] theorem coeff_laurentHadamard {R : Type*} [CommSemiring R]
    (p r : LaurentPolynomial R) (k : ℤ) :
    (laurentHadamard p r).coeff k = p.coeff k * r.coeff k := by
  rw [laurentHadamard_def, laurent_coeff_sum]
  have hterm : ∀ j : ℤ,
      (LaurentPolynomial.C (p.coeff j * r.coeff j) * LaurentPolynomial.T j).coeff k =
        if j = k then p.coeff k * r.coeff k else 0 := fun j ↦ by
    rw [← LaurentPolynomial.T_mul, LaurentPolynomial.coeff_T_mul, LaurentPolynomial.C_apply]
    split_ifs with h1 h2
    · subst h2; rfl
    · omega
    · omega
    · rfl
  simp only [hterm, Finset.sum_ite_eq']
  split_ifs with hk
  · rfl
  · simp only [Finset.mem_inter, Finsupp.mem_support_iff, not_and_or, not_ne_iff] at hk
    rcases hk with h0 | h0 <;> simp [h0]

/-- The Hadamard product `\bigodot_q` with respect to `q` on `PowerSeries (LaurentPolynomial R)`.
Matches `(\sum_j f_j(x) q^j) \odot_q (\sum_j g_j(x) q^j) = \sum_j f_j(x) g_j(x) q^j`. -/
noncomputable def hadamardQ {R : Type*} [CommSemiring R]
    (F G : PowerSeries (LaurentPolynomial R)) : PowerSeries (LaurentPolynomial R) :=
  PowerSeries.mk fun n ↦
    ∑ ab ∈ Finset.antidiagonal n,
      laurentHadamard (PowerSeries.coeff ab.1 F) (PowerSeries.coeff ab.2 G)

theorem hadamardQ_def {R : Type*} [CommSemiring R]
    (F G : PowerSeries (LaurentPolynomial R)) :
    hadamardQ F G = PowerSeries.mk fun n ↦
      ∑ ab ∈ Finset.antidiagonal n,
        laurentHadamard (PowerSeries.coeff ab.1 F) (PowerSeries.coeff ab.2 G) := by rfl

@[simp] theorem coeff_coeff_hadamardQ {R : Type*} [CommSemiring R]
    (F G : PowerSeries (LaurentPolynomial R)) (n : ℕ) (k : ℤ) :
    (PowerSeries.coeff n (hadamardQ F G)).coeff k =
      ∑ ab ∈ Finset.antidiagonal n,
        (PowerSeries.coeff ab.1 F).coeff k * (PowerSeries.coeff ab.2 G).coeff k := by
  rw [hadamardQ_def, PowerSeries.coeff_mk, laurent_coeff_sum]
  refine Finset.sum_congr rfl fun ab _ ↦ ?_
  rw [coeff_laurentHadamard]

/-- Extracting the formal power series `f_k(x) ∈ R⟦X⟧` at `q^k` from `F = \sum_k f_k(x) q^k`. -/
noncomputable def qSlice {R : Type*} [CommSemiring R] (k : ℤ)
    (F : PowerSeries (LaurentPolynomial R)) : PowerSeries R :=
  PowerSeries.mk fun n ↦ (PowerSeries.coeff n F).coeff k

theorem qSlice_def {R : Type*} [CommSemiring R] (k : ℤ)
    (F : PowerSeries (LaurentPolynomial R)) :
    qSlice k F = PowerSeries.mk fun n ↦ (PowerSeries.coeff n F).coeff k := by rfl

@[simp] theorem coeff_qSlice {R : Type*} [CommSemiring R] (k : ℤ)
    (F : PowerSeries (LaurentPolynomial R)) (n : ℕ) :
    PowerSeries.coeff n (qSlice k F) = (PowerSeries.coeff n F).coeff k := by
  rw [qSlice_def, PowerSeries.coeff_mk]

/-- `hadamardQ` multiplies `q^k`-coefficient series pointwise:
`qSlice k (hadamardQ F G) = qSlice k F * qSlice k G`. -/
theorem qSlice_hadamardQ {R : Type*} [CommSemiring R] (k : ℤ)
    (F G : PowerSeries (LaurentPolynomial R)) :
    qSlice k (hadamardQ F G) = qSlice k F * qSlice k G := by
  ext n
  rw [coeff_qSlice, coeff_coeff_hadamardQ, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun ab _ ↦ ?_
  rw [coeff_qSlice, coeff_qSlice]

/-! ### Initial diagonal generating function values for all permutations -/

/-- Exact `x^1`, `x^2`, and `x^3` coefficients of the diagonal generating function for all
permutations `⋃_{n ≥ 1} S_n`. -/
theorem allPerms_diagGenFun_small :
    let allDgf := diagGenFun (fun _ : PatternPerm ↦ True)
    PowerSeries.coeff 1 allDgf = 1 ∧
      PowerSeries.coeff 2 allDgf =
        LaurentPolynomial.T (-1) + 1 + LaurentPolynomial.T 1 ∧
      PowerSeries.coeff 3 allDgf =
        2 * LaurentPolynomial.T (-2) + 3 * LaurentPolynomial.T (-1) + 4 +
          3 * LaurentPolynomial.T 1 + 2 * LaurentPolynomial.T 2 := by
  intro allDgf
  refine ⟨?_, ?_, ?_⟩
  · ext k
    rw [coeff_coeff_diagGenFun, LaurentPolynomial.coeff_one]
    rcases eq_or_ne k 0 with rfl | hk0
    · have hc : diagCount (fun _ : PatternPerm ↦ True) 1 0 = 1 := by decide
      rw [hc, ite_eq_left rfl, Nat.cast_one]
    · rw [diagCount_eq_zero_of_abs_ge _ (n := 1) (by exact_mod_cast Int.one_le_abs hk0),
        ite_eq_right hk0, Nat.cast_zero]
  · ext k
    rw [coeff_coeff_diagGenFun]
    simp only [laurent_coeff_add, LaurentPolynomial.T_apply, LaurentPolynomial.coeff_one]
    rcases lt_or_ge (|k|) 2 with hlt | hge
    · have hk_cases : k = -1 ∨ k = 0 ∨ k = 1 := by
        rcases abs_lt.mp hlt with ⟨h1, h2⟩; omega
      rcases hk_cases with rfl | rfl | rfl
      · have hc : diagCount (fun _ : PatternPerm ↦ True) 2 (-1) = 1 := by decide
        simp [hc]
      · have hc : diagCount (fun _ : PatternPerm ↦ True) 2 0 = 1 := by decide
        simp [hc]
      · have hc : diagCount (fun _ : PatternPerm ↦ True) 2 1 = 1 := by decide
        simp [hc]
    · rw [diagCount_eq_zero_of_abs_ge _ (n := 2) hge, Nat.cast_zero]
      have hk_ne : (-1 : ℤ) ≠ k ∧ k ≠ 0 ∧ (1 : ℤ) ≠ k := by
        rcases abs_cases k with ⟨h, hk⟩ | ⟨h, hk⟩ <;> refine ⟨?_, ?_, ?_⟩ <;> omega
      simp [hk_ne.1, hk_ne.2.1, hk_ne.2.2]
  · ext k
    rw [coeff_coeff_diagGenFun,
      ← map_ofNat (LaurentPolynomial.C : ℤ →+* LaurentPolynomial ℤ) 2,
      ← map_ofNat (LaurentPolynomial.C : ℤ →+* LaurentPolynomial ℤ) 3,
      ← map_ofNat (LaurentPolynomial.C : ℤ →+* LaurentPolynomial ℤ) 4]
    simp only [laurent_coeff_add, LaurentPolynomial.coeff_C_mul, LaurentPolynomial.C_apply,
      LaurentPolynomial.T_apply]
    rcases lt_or_ge (|k|) 3 with hlt | hge
    · have hk_cases : k = -2 ∨ k = -1 ∨ k = 0 ∨ k = 1 ∨ k = 2 := by
        rcases abs_lt.mp hlt with ⟨h1, h2⟩; omega
      rcases hk_cases with rfl | rfl | rfl | rfl | rfl
      · have hc : diagCount (fun _ : PatternPerm ↦ True) 3 (-2) = 2 := by decide
        simp [hc]
      · have hc : diagCount (fun _ : PatternPerm ↦ True) 3 (-1) = 3 := by decide
        simp [hc]
      · have hc : diagCount (fun _ : PatternPerm ↦ True) 3 0 = 4 := by decide
        simp [hc]
      · have hc : diagCount (fun _ : PatternPerm ↦ True) 3 1 = 3 := by decide
        simp [hc]
      · have hc : diagCount (fun _ : PatternPerm ↦ True) 3 2 = 2 := by decide
        simp [hc]
    · rw [diagCount_eq_zero_of_abs_ge _ (n := 3) hge, Nat.cast_zero]
      have hk_ne :
          (-2 : ℤ) ≠ k ∧ (-1 : ℤ) ≠ k ∧ k ≠ 0 ∧ (1 : ℤ) ≠ k ∧ (2 : ℤ) ≠ k := by
        rcases abs_cases k with ⟨h, hk⟩ | ⟨h, hk⟩ <;>
          refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega
      simp [hk_ne.1, hk_ne.2.1, hk_ne.2.2.1, hk_ne.2.2.2.1, hk_ne.2.2.2.2]

/-- The finset of occupied diagonals of `π`. -/
def occupiedDiags (π : PatternPerm) : Finset ℤ :=
  (Finset.Ioo (-(π.size : ℤ)) (π.size : ℤ)).filter (HasOccupiedDiag π)

theorem occupiedDiags_def (π : PatternPerm) :
    occupiedDiags π = (Finset.Ioo (-(π.size : ℤ)) (π.size : ℤ)).filter (HasOccupiedDiag π) := by
  rfl

@[simp] theorem mem_occupiedDiags {π : PatternPerm} {k : ℤ} :
    k ∈ occupiedDiags π ↔ HasOccupiedDiag π k := by
  rw [occupiedDiags_def, Finset.mem_filter, Finset.mem_Ioo, and_iff_right_iff_imp]
  intro hk
  exact abs_lt.mp (abs_lt_size_of_hasOccupiedDiag hk)

/-- The identity permutation `increasingPerm n hn` occupies only diagonal `0`. -/
@[simp] theorem hasOccupiedDiag_increasingPerm_iff (n : ℕ) (hn : 0 < n) (k : ℤ) :
    HasOccupiedDiag (increasingPerm n hn) k ↔ k = 0 := by
  rw [hasOccupiedDiag_iff]
  constructor
  · rintro ⟨i, hi⟩
    change (i.val : ℤ) - ((1 : Equiv.Perm (Fin (increasingPerm n hn).size)) i).val = k at hi
    rw [Equiv.Perm.one_apply, sub_self] at hi
    exact hi.symm
  · rintro rfl
    refine ⟨⟨0, hn⟩, ?_⟩
    rw [perm_increasingPerm, Equiv.Perm.one_apply]
    simp

/-- The anti-identity permutation `decreasingPerm n hn` occupies the `n` distinct diagonals
`2i + 1 - n` (`i : Fin n`). -/
theorem hasOccupiedDiag_decreasingPerm_iff (n : ℕ) (hn : 0 < n) (k : ℤ) :
    HasOccupiedDiag (decreasingPerm n hn) k ↔
      ∃ i : Fin n, 2 * (i.val : ℤ) + 1 - (n : ℤ) = k := by
  rw [hasOccupiedDiag_iff]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i, ?_⟩
    change (i.val : ℤ) - ((Fin.revPerm i).val : ℤ) = k at hi
    rw [Fin.revPerm_apply, Fin.val_rev] at hi
    have hsub : (decreasingPerm n hn).size - (i.val + 1) = n - (i.val + 1) :=
      congrArg (· - (i.val + 1)) (size_decreasingPerm n hn)
    have hlt : i.val < n := lt_of_lt_of_eq i.isLt (size_decreasingPerm n hn)
    rw [hsub] at hi
    omega
  · rintro ⟨i, hi⟩
    refine ⟨i, ?_⟩
    change (i.val : ℤ) - ((Fin.revPerm i).val : ℤ) = k
    rw [Fin.revPerm_apply, Fin.val_rev]
    have hlt := i.isLt
    omega

/-- The identity permutation contributes `1` term to diagonal generating functions. -/
@[simp] theorem card_occupiedDiags_increasingPerm (n : ℕ) (hn : 0 < n) :
    (occupiedDiags (increasingPerm n hn)).card = 1 := by
  have heq : occupiedDiags (increasingPerm n hn) = {0} := by
    ext k
    rw [Finset.mem_singleton]
    simp [mem_occupiedDiags]
  rw [heq, Finset.card_singleton]

/-- The anti-identity permutation contributes `n` distinct terms to diagonal generating
functions. -/
@[simp] theorem card_occupiedDiags_decreasingPerm (n : ℕ) (hn : 0 < n) :
    (occupiedDiags (decreasingPerm n hn)).card = n := by
  have himg : occupiedDiags (decreasingPerm n hn) =
      Finset.univ.image (fun i : Fin n ↦ 2 * (i.val : ℤ) + 1 - (n : ℤ)) := by
    ext k
    simp only [mem_occupiedDiags, hasOccupiedDiag_decreasingPerm_iff, Finset.mem_image,
      Finset.mem_univ, true_and]
  rw [himg, Finset.card_image_of_injective _ (fun a b hab ↦ Fin.ext (by omega)), Finset.card_fin]

/-- Non-specialization of diagonal generating functions: no nonzero real substitution for `q`
evaluates the `x²`-coefficient of the all-permutation diagonal generating function to
`#(permsOfSize 2) = 2`. -/
theorem no_real_eval_allPerms_dgf_eq_card (q : ℝ) (hq : q ≠ 0) :
    LaurentPolynomial.eval₂ (Int.castRingHom ℝ) (Units.mk0 q hq)
        (PowerSeries.coeff 2 (diagGenFun (fun _ : PatternPerm ↦ True))) ≠
      ((permsOfSize 2).card : ℝ) := by
  rw [allPerms_diagGenFun_small.2.1, card_permsOfSize,
    show (-1 : ℤ) = -((1 : ℕ) : ℤ) by norm_num, show (1 : ℤ) = ((1 : ℕ) : ℤ) by norm_num]
  simp only [map_add, map_one, LaurentPolynomial.eval₂_T_neg_n, LaurentPolynomial.eval₂_T_n,
    pow_one, Units.val_inv_eq_inv_val, Units.val_mk0, show (0 < 2) ↔ True by decide, ↓reduceIte,
    Nat.factorial_two]
  intro heq
  have hmul := congrArg (· * q) heq
  field_simp [hq] at hmul
  norm_cast at hmul
  nlinarith [sq_nonneg (q - 1)]

end GeneratingFunctions

end Papers.arxiv_2608_27583
