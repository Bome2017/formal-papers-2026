module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elia Saini, "On the Euler-Poincaré
   characteristic of parallel toric arrangements", arXiv:2606.24299 (v5),
   https://arxiv.org/abs/2606.24299. Original paper copyright (c) 2026 Elia Saini, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2606_24299.Defs

import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Characterization of Parallel Toric Arrangements

This module formalizes under standard Lean axioms the characterization of parallel toric
arrangements in `(ℂˣ)^n` corresponding to the commented-out Proposition `\ref{EQUIVALENCE}`
in Section 1.1 of Elia Saini, *"On the Euler-Poincaré characteristic of parallel toric
arrangements"*, `arXiv:2606.24299v5`:

1. `(C1) ⇒ (C2)`: `IsParallel.rank_le_one`, `IsParallel.rank_eq_one`, and
   `IsParallel.rank_eq_one_and_not_subset`.
2. `(C2) ⇒ (C1)` under divisibility or primitivity:
   `RowsPairwiseDivisible.isParallel_of_not_subset`, `isParallel_iff_of_rowsPairwiseDivisible`,
   and `isParallel_iff_of_rowsPrimitive`.
3. Counterexamples for omitted hypotheses: `nonprimitiveCounterexample` (`2 × 1`, rows `2, 3`,
   rhs `1`; note `n = 1`, whereas the commented-out proposition assumed `m, n ≥ 2`),
   `zeroMatrix_counterexample` (`1 × 1`, `M = 0`, `α = 1`), and `zeroRowMatrix_counterexample`
   (`2 × 1`, `M = ![ ![0], ![1] ]`, `α = ![2, 1]`).

## Main declarations

* `Papers.«arxiv-2606.24299».ToricArrangement.IsParallel.rank_le_one`
* `Papers.«arxiv-2606.24299».ToricArrangement.IsParallel.rank_eq_one_and_not_subset`
* `Papers.«arxiv-2606.24299».ToricArrangement.RowsPairwiseDivisible.isParallel_of_not_subset`
* `Papers.«arxiv-2606.24299».ToricArrangement.isParallel_iff_of_rowsPairwiseDivisible`
* `Papers.«arxiv-2606.24299».ToricArrangement.isParallel_iff_of_rowsPrimitive`
* `Papers.«arxiv-2606.24299».nonprimitiveCounterexample`
* `Papers.«arxiv-2606.24299».zeroMatrix_counterexample`
* `Papers.«arxiv-2606.24299».zeroRowMatrix_counterexample`

## Source correspondence

* Section 1.1 (`\label{TA}`) of `Parallel_Toric_Arrangements.tex` (`arXiv:2606.24299v5`),
  where Proposition `\ref{EQUIVALENCE}` and conditions `\ref{P1}`, `\ref{P2}` appear commented
  out in the TeX source.
-/

public section

noncomputable section

open Set

namespace Papers.arxiv_2606_24299

namespace ToricArrangement

/-! ### Forward implication `(C1) ⇒ (C2)` -/

section Forward

/-- Any parallel toric arrangement has rank at most `1`. -/
theorem IsParallel.rank_le_one {m n : ℕ} (A : ToricArrangement m n) (hpar : A.IsParallel) :
    A.rank ≤ 1 := by
  by_contra! hrk
  have hrk2 : 2 ≤ (A.associatedMatrix.map (Int.castRingHom ℂ)).rank := by
    rw [← A.rank_eq_complex_rank]
    omega
  obtain ⟨r, c, hdet⟩ := Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mp hrk2
  set B : Matrix (Fin 2) (Fin 2) ℂ :=
    (A.associatedMatrix.map (Int.castRingHom ℂ)).submatrix r c
  have hB : IsUnit B.det := isUnit_iff_ne_zero.mpr hdet
  let β : Fin 2 → ℂ := fun k ↦ Complex.log ((A.rhs (r k) : ℂˣ) : ℂ)
  have hβ : ∀ k : Fin 2, complexExpUnits (β k) = A.rhs (r k) := fun k ↦
    Units.ext ((val_complexExpUnits (β k)).trans (Complex.exp_log (A.rhs (r k)).ne_zero))
  let v : Fin 2 → ℂ := B⁻¹.mulVec β
  have hBv : B.mulVec v = β := by
    rw [show v = B⁻¹.mulVec β from rfl, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B hB,
      Matrix.one_mulVec]
  let w : Fin n → ℂ := ∑ l : Fin 2, Pi.single (c l) (v l)
  have hw_eq : ∀ k : Fin 2,
      ∑ j : Fin n, (A.associatedMatrix (r k) j : ℂ) * w j = β k := by
    intro k
    have hsum : (∑ j : Fin n, (A.associatedMatrix (r k) j : ℂ) * w j) =
        ∑ l : Fin 2, (A.associatedMatrix (r k) (c l) : ℂ) * v l := by
      simp_rw [w, Finset.sum_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.sum_eq_single (c l) (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj])
        (fun hmem ↦ absurd (Finset.mem_univ (c l)) hmem)]
      simp
    rw [hsum]
    simpa [B, Matrix.mulVec, dotProduct] using congrFun hBv k
  let P : ComplexTorus n := torusExp w
  have hP_mem : ∀ k : Fin 2, P ∈ A.subtorus (r k) := fun k ↦ by
    rw [A.mem_subtorus_iff, torusChar_torusExp, hw_eq k, hβ k]
  have hr_ne : r 0 ≠ r 1 := r.injective.ne (by decide)
  exact Set.disjoint_left.mp (A.isParallel_def.mp hpar (r 0) (r 1) hr_ne)
    (hP_mem 0) (hP_mem 1)

/-- Any parallel toric arrangement with `1 ≤ m` subtori has rank `1`. -/
theorem IsParallel.rank_eq_one {m n : ℕ} {A : ToricArrangement m n} (hm : 1 ≤ m)
    (hpar : A.IsParallel) : A.rank = 1 :=
  le_antisymm hpar.rank_le_one (rank_pos hm A)

/-- A parallel toric arrangement with `1 ≤ m` subtori has rank `1` and satisfies pairwise
non-inclusion between distinct subtori. -/
theorem IsParallel.rank_eq_one_and_not_subset {m n : ℕ} {A : ToricArrangement m n}
    (hm : 1 ≤ m) (hpar : A.IsParallel) :
    A.rank = 1 ∧ ∀ i j : Fin m, i ≠ j → ¬ A.subtorus i ⊆ A.subtorus j :=
  ⟨hpar.rank_eq_one hm, fun _ _ hij ↦ hpar.not_subset hij⟩

end Forward

/-! ### Backward implication `(C2) ⇒ (C1)` under divisibility or primitivity -/

section Backward

private lemma rhs_eq_zpow_of_row_eq_zsmul {m n : ℕ} {A : ToricArrangement m n}
    {i j : Fin m} {k : ℤ} (hrow : A.associatedMatrix j = k • A.associatedMatrix i)
    {z : ComplexTorus n} (hzi : z ∈ A.subtorus i) (hzj : z ∈ A.subtorus j) :
    A.rhs j = A.rhs i ^ k := by
  rw [A.mem_subtorus_iff] at hzi hzj
  rw [← hzj, hrow, torusChar_zpow, hzi]

private lemma subtorus_eq_zpow_locus_of_row_eq_zsmul {m n : ℕ} {A : ToricArrangement m n}
    {i j : Fin m} {k : ℤ} (hrow : A.associatedMatrix j = k • A.associatedMatrix i)
    (hrhs : A.rhs j = A.rhs i ^ k) :
    A.subtorus j =
      {z : ComplexTorus n | torusChar (A.associatedMatrix i) z ^ k = A.rhs i ^ k} := by
  ext z
  rw [A.mem_subtorus_iff, hrow, torusChar_zpow, hrhs, Set.mem_ofPred_eq]

private lemma subtorus_subset_of_row_eq_zsmul {m n : ℕ} {A : ToricArrangement m n}
    {i j : Fin m} {k : ℤ} (hrow : A.associatedMatrix j = k • A.associatedMatrix i)
    (hrhs : A.rhs j = A.rhs i ^ k) :
    A.subtorus i ⊆ A.subtorus j := by
  intro s hs
  rw [subtorus_eq_zpow_locus_of_row_eq_zsmul hrow hrhs, Set.mem_ofPred_eq]
  rw [A.mem_subtorus_iff] at hs
  rw [hs]

/-- In a toric arrangement whose exponent rows are pairwise divisible, pairwise non-inclusion
between distinct subtori implies that the arrangement is parallel. -/
theorem RowsPairwiseDivisible.isParallel_of_not_subset {m n : ℕ} {A : ToricArrangement m n}
    (hdiv : A.RowsPairwiseDivisible)
    (hnsub : ∀ i j : Fin m, i ≠ j → ¬ A.subtorus i ⊆ A.subtorus j) :
    A.IsParallel := by
  rw [A.isParallel_def]
  intro i j hij
  refine Set.disjoint_left.mpr fun z hzi hzj ↦ ?_
  rcases A.rowsPairwiseDivisible_def.mp hdiv i j hij with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hrhs : A.rhs i = A.rhs j ^ k := rhs_eq_zpow_of_row_eq_zsmul hk hzj hzi
    exact hnsub j i hij.symm (subtorus_subset_of_row_eq_zsmul hk hrhs)
  · have hrhs : A.rhs j = A.rhs i ^ k := rhs_eq_zpow_of_row_eq_zsmul hk hzi hzj
    exact hnsub i j hij (subtorus_subset_of_row_eq_zsmul hk hrhs)

/-- Characterization of parallel toric arrangements under the hypothesis that every pair of
distinct exponent rows is divisible (`RowsPairwiseDivisible`). -/
theorem isParallel_iff_of_rowsPairwiseDivisible {m n : ℕ} {A : ToricArrangement m n}
    (hm : 1 ≤ m) (hdiv : A.RowsPairwiseDivisible) :
    A.IsParallel ↔ A.rank = 1 ∧ ∀ i j : Fin m, i ≠ j → ¬ A.subtorus i ⊆ A.subtorus j :=
  ⟨fun hpar ↦ hpar.rank_eq_one_and_not_subset hm,
    fun ⟨_, hnsub⟩ ↦ hdiv.isParallel_of_not_subset hnsub⟩

/-- Characterization of parallel toric arrangements whose exponent rows are primitive
(`RowsPrimitive`). -/
theorem isParallel_iff_of_rowsPrimitive {m n : ℕ} {A : ToricArrangement m n}
    (hm : 1 ≤ m) (hprim : A.RowsPrimitive) :
    A.IsParallel ↔ A.rank = 1 ∧ ∀ i j : Fin m, i ≠ j → ¬ A.subtorus i ⊆ A.subtorus j :=
  ⟨fun hpar ↦ hpar.rank_eq_one_and_not_subset hm, fun ⟨hrk, hnsub⟩ ↦
    (hprim.rowsPairwiseDivisible_of_rank_le_one hrk.le).isParallel_of_not_subset hnsub⟩

end Backward

end ToricArrangement

/-! ### Counterexamples for the omitted hypotheses in the equivalence proposition -/

section NonprimitiveCounterexample

/-- Explicit `2 × 1` toric arrangement `{z^2 = 1, z^3 = 1}` in `ℂˣ`, demonstrating that `(C2)`
does not imply `(C1)` without primitivity or pairwise divisibility of the exponent rows. -/
def nonprimitiveCounterexample : ToricArrangement 2 1 where
  associatedMatrix := Matrix.of ![ ![2], ![3] ]
  rhs _ := 1
  row_ne_zero i := by
    intro h
    have h0 := congrFun h 0
    fin_cases i <;> simp at h0

/-- Row `0` of `nonprimitiveCounterexample.associatedMatrix` is the constant vector `2`. -/
@[simp]
theorem nonprimitiveCounterexample_associatedMatrix_zero :
    nonprimitiveCounterexample.associatedMatrix 0 = fun _ ↦ 2 := by
  ext j; fin_cases j; rfl

/-- Row `1` of `nonprimitiveCounterexample.associatedMatrix` is the constant vector `3`. -/
@[simp]
theorem nonprimitiveCounterexample_associatedMatrix_one :
    nonprimitiveCounterexample.associatedMatrix 1 = fun _ ↦ 3 := by
  ext j; fin_cases j; rfl

/-- Every right-hand side of `nonprimitiveCounterexample` equals `1`. -/
@[simp]
theorem nonprimitiveCounterexample_rhs (i : Fin 2) :
    nonprimitiveCounterexample.rhs i = 1 := by
  rfl

/-- Membership in the `0`-th subtorus of `nonprimitiveCounterexample` means `z 0 ^ (2 : ℤ) = 1`. -/
theorem mem_subtorus_zero_nonprimitiveCounterexample (z : ComplexTorus 1) :
    z ∈ nonprimitiveCounterexample.subtorus 0 ↔ z 0 ^ (2 : ℤ) = 1 := by
  rw [ToricArrangement.mem_subtorus_iff, torusChar_def, Fin.prod_univ_one]
  simp

/-- Membership in the `1`-st subtorus of `nonprimitiveCounterexample` means `z 0 ^ (3 : ℤ) = 1`. -/
theorem mem_subtorus_one_nonprimitiveCounterexample (z : ComplexTorus 1) :
    z ∈ nonprimitiveCounterexample.subtorus 1 ↔ z 0 ^ (3 : ℤ) = 1 := by
  rw [ToricArrangement.mem_subtorus_iff, torusChar_def, Fin.prod_univ_one]
  simp

/-- The arrangement `nonprimitiveCounterexample` has rank `1`. -/
theorem rank_nonprimitiveCounterexample : nonprimitiveCounterexample.rank = 1 := by
  refine le_antisymm ?_ (ToricArrangement.rank_pos (by decide) nonprimitiveCounterexample)
  rw [ToricArrangement.rank_eq_rat_rank, Matrix.rank_le_iff_forall_det_submatrix_eq_zero]
  intro _ c
  exact absurd (c.injective (Subsingleton.elim (c 0) (c 1))) (by decide)

/-- The point `-1 ∈ ℂˣ` lies in `T₀ \ T₁` for `nonprimitiveCounterexample`. -/
theorem neg_one_mem_subtorus_zero_and_not_one_nonprimitiveCounterexample :
    (fun _ : Fin 1 ↦ (-1 : ℂˣ)) ∈ nonprimitiveCounterexample.subtorus 0 ∧
      (fun _ : Fin 1 ↦ (-1 : ℂˣ)) ∉ nonprimitiveCounterexample.subtorus 1 := by
  rw [mem_subtorus_zero_nonprimitiveCounterexample, mem_subtorus_one_nonprimitiveCounterexample]
  refine ⟨by ext; norm_num, fun h ↦ ?_⟩
  have hval := congrArg Units.val h
  norm_num at hval

/-- The primitive cube root of unity `exp (2 * π * I / 3)` lies in `T₁ \ T₀` for
`nonprimitiveCounterexample`. -/
theorem cubeRoot_mem_subtorus_one_and_not_zero_nonprimitiveCounterexample :
    let ω : ℂˣ := complexExpUnits (2 * Real.pi * Complex.I * (1 : ℕ) / (3 : ℕ))
    (fun _ : Fin 1 ↦ ω) ∈ nonprimitiveCounterexample.subtorus 1 ∧
      (fun _ : Fin 1 ↦ ω) ∉ nonprimitiveCounterexample.subtorus 0 := by
  intro ω
  rw [mem_subtorus_one_nonprimitiveCounterexample, mem_subtorus_zero_nonprimitiveCounterexample]
  refine ⟨?_, fun h ↦ ?_⟩
  · rw [← complexExpUnits_zsmul, zsmul_eq_mul]
    apply Units.ext
    rw [val_complexExpUnits, Units.val_one]
    have harg :
        ((3 : ℤ) : ℂ) * (2 * Real.pi * Complex.I * (1 : ℕ) / (3 : ℕ)) =
          2 * Real.pi * Complex.I * (3 : ℕ) / (3 : ℕ) := by
      push_cast; ring
    rw [harg, Complex.exp_two_pi_mul_I_mul_div_eq_one_iff (by norm_num)]
  · rw [← complexExpUnits_zsmul, zsmul_eq_mul] at h
    have hval :
        Complex.exp (((2 : ℤ) : ℂ) * (2 * Real.pi * Complex.I * (1 : ℕ) / (3 : ℕ))) = 1 := by
      simpa [val_complexExpUnits] using congrArg Units.val h
    have harg :
        ((2 : ℤ) : ℂ) * (2 * Real.pi * Complex.I * (1 : ℕ) / (3 : ℕ)) =
          2 * Real.pi * Complex.I * (2 : ℕ) / (3 : ℕ) := by
      push_cast; ring
    rw [harg, Complex.exp_two_pi_mul_I_mul_div_eq_one_iff (by norm_num)] at hval
    norm_num at hval

/-- Neither subtorus of `nonprimitiveCounterexample` is contained in the other. -/
theorem not_subset_nonprimitiveCounterexample :
    ∀ i j : Fin 2, i ≠ j →
      ¬ nonprimitiveCounterexample.subtorus i ⊆ nonprimitiveCounterexample.subtorus j := by
  intro i j hij hsub
  fin_cases i <;> fin_cases j
  · exact hij rfl
  · obtain ⟨h0, h1⟩ := neg_one_mem_subtorus_zero_and_not_one_nonprimitiveCounterexample
    exact h1 (hsub h0)
  · obtain ⟨h1, h0⟩ := cubeRoot_mem_subtorus_one_and_not_zero_nonprimitiveCounterexample
    exact h0 (hsub h1)
  · exact hij rfl

/-- The arrangement `nonprimitiveCounterexample` is not parallel (`1 ∈ T₀ ∩ T₁`). -/
theorem not_isParallel_nonprimitiveCounterexample : ¬ nonprimitiveCounterexample.IsParallel := by
  intro hpar
  have h0 : (1 : ComplexTorus 1) ∈ nonprimitiveCounterexample.subtorus 0 := by
    simp [ToricArrangement.mem_subtorus_iff]
  have h1 : (1 : ComplexTorus 1) ∈ nonprimitiveCounterexample.subtorus 1 := by
    simp [ToricArrangement.mem_subtorus_iff]
  exact Set.disjoint_left.mp
    (nonprimitiveCounterexample.isParallel_def.mp hpar 0 1 (by decide)) h0 h1

/-- The rows of `nonprimitiveCounterexample` are not pairwise divisible. -/
theorem not_rowsPairwiseDivisible_nonprimitiveCounterexample :
    ¬ nonprimitiveCounterexample.RowsPairwiseDivisible := by
  intro hdiv
  rcases nonprimitiveCounterexample.rowsPairwiseDivisible_def.mp hdiv 0 1 (by decide) with
    ⟨k, hk⟩ | ⟨k, hk⟩ <;>
  · have h0 := congrFun hk 0
    simp only [nonprimitiveCounterexample_associatedMatrix_zero,
      nonprimitiveCounterexample_associatedMatrix_one, Pi.smul_apply, smul_eq_mul] at h0
    omega

/-- The rows of `nonprimitiveCounterexample` are not primitive. -/
theorem not_rowsPrimitive_nonprimitiveCounterexample :
    ¬ nonprimitiveCounterexample.RowsPrimitive := fun hprim ↦
  not_rowsPairwiseDivisible_nonprimitiveCounterexample
    (hprim.rowsPairwiseDivisible_of_rank_le_one rank_nonprimitiveCounterexample.le)

/-- Condition `(C2)` without pairwise divisibility or primitivity does not imply `(C1)`. -/
theorem exists_not_isParallel_of_rank_one_not_subset :
    ∃ A : ToricArrangement 2 1,
      A.rank = 1 ∧ (∀ i j : Fin 2, i ≠ j → ¬ A.subtorus i ⊆ A.subtorus j) ∧ ¬ A.IsParallel :=
  ⟨nonprimitiveCounterexample, rank_nonprimitiveCounterexample,
    not_subset_nonprimitiveCounterexample, not_isParallel_nonprimitiveCounterexample⟩

end NonprimitiveCounterexample

section ZeroRowCounterexamples

/-- Raw subtorus locus `{z : ComplexTorus n | torusChar (M i) z = α i}` associated to an
`m × n` integer matrix `M` and constants `α : Fin m → ℂˣ`, without imposing `row_ne_zero`. -/
def rawSubtorus {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) (α : Fin m → ℂˣ) (i : Fin m) :
    Set (ComplexTorus n) :=
  {z | torusChar (M i) z = α i}

/-- Unfolding formula for `rawSubtorus`. -/
theorem rawSubtorus_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) (α : Fin m → ℂˣ)
    (i : Fin m) :
    rawSubtorus M α i = {z | torusChar (M i) z = α i} := by
  rfl

/-- Membership in `rawSubtorus M α i` reduces to the defining character equation. -/
@[simp]
theorem mem_rawSubtorus_iff {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) (α : Fin m → ℂˣ)
    (i : Fin m) (z : ComplexTorus n) :
    z ∈ rawSubtorus M α i ↔ torusChar (M i) z = α i := by
  rfl

/-- With `m = 1`, `n = 1`, `M = 0`, and `α = 1`, distinct loci are vacuously disjoint while
`M.rank = 0 ≠ 1`, refuting `(C1) ⇒ (C2)` if zero rows are permitted. -/
theorem zeroMatrix_counterexample :
    (∀ i j : Fin 1, i ≠ j →
      Disjoint (rawSubtorus (0 : Matrix (Fin 1) (Fin 1) ℤ) (1 : Fin 1 → ℂˣ) i)
        (rawSubtorus (0 : Matrix (Fin 1) (Fin 1) ℤ) (1 : Fin 1 → ℂˣ) j)) ∧
      (0 : Matrix (Fin 1) (Fin 1) ℤ).rank = 0 ∧
      (0 : Matrix (Fin 1) (Fin 1) ℤ).rank ≠ 1 := by
  refine ⟨fun i j hij ↦ absurd (Subsingleton.elim i j) hij, Matrix.rank_zero, ?_⟩
  rw [Matrix.rank_zero]
  decide

/-- The `2 × 1` integer matrix with rows `0` and `1`. -/
def zeroRowMatrix : Matrix (Fin 2) (Fin 1) ℤ :=
  Matrix.of ![ ![0], ![1] ]

/-- Unfolding formula for `zeroRowMatrix`. -/
theorem zeroRowMatrix_def : zeroRowMatrix = Matrix.of ![ ![0], ![1] ] := by
  rfl

/-- Row `0` of `zeroRowMatrix` is zero. -/
@[simp]
theorem zeroRowMatrix_zero : zeroRowMatrix 0 = 0 := by
  ext j; fin_cases j; rfl

/-- Row `1` of `zeroRowMatrix` is the constant vector `1`. -/
@[simp]
theorem zeroRowMatrix_one : zeroRowMatrix 1 = fun _ ↦ 1 := by
  ext j; fin_cases j; rfl

/-- The right-hand constants `![2, 1]` paired with `zeroRowMatrix`. -/
def zeroRowRhs : Fin 2 → ℂˣ :=
  ![Units.mk0 2 (by norm_num), 1]

/-- Unfolding formula for `zeroRowRhs`. -/
theorem zeroRowRhs_def : zeroRowRhs = ![Units.mk0 2 (by norm_num), 1] := by
  rfl

/-- Value of `zeroRowRhs` at index `0`. -/
@[simp]
theorem zeroRowRhs_zero : zeroRowRhs 0 = Units.mk0 2 (by norm_num) := by
  rfl

/-- Value of `zeroRowRhs` at index `1`. -/
@[simp]
theorem zeroRowRhs_one : zeroRowRhs 1 = 1 := by
  rfl

/-- The `0`-th locus defined by `zeroRowMatrix` and `zeroRowRhs` is empty. -/
theorem rawSubtorus_zeroRowMatrix_zero_eq_empty :
    rawSubtorus zeroRowMatrix zeroRowRhs 0 = ∅ := by
  ext z
  simp only [mem_rawSubtorus_iff, zeroRowMatrix_zero, torusChar_zero, zeroRowRhs_zero,
    Set.mem_empty_iff_false, iff_false]
  intro h
  have hval := congrArg Units.val h
  norm_num at hval

/-- All pairs of distinct loci defined by `zeroRowMatrix` and `zeroRowRhs` are disjoint. -/
theorem disjoint_rawSubtorus_zeroRowMatrix :
    ∀ i j : Fin 2, i ≠ j →
      Disjoint (rawSubtorus zeroRowMatrix zeroRowRhs i)
        (rawSubtorus zeroRowMatrix zeroRowRhs j) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · simp [rawSubtorus_zeroRowMatrix_zero_eq_empty]
  · simp [rawSubtorus_zeroRowMatrix_zero_eq_empty]
  · exact absurd rfl hij

/-- The matrix `zeroRowMatrix` has rank `1`. -/
theorem rank_zeroRowMatrix : zeroRowMatrix.rank = 1 := by
  have hinj : Function.Injective zeroRowMatrix.mulVecLin := by
    intro x y hxy
    have h1 := congrFun hxy 1
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
      zeroRowMatrix_one, one_mul] at h1
    ext j
    fin_cases j
    exact h1
  rw [Matrix.rank, LinearMap.finrank_range_of_inj hinj, Module.finrank_pi, Fintype.card_fin]

/-- For `zeroRowMatrix` and `zeroRowRhs`, the `0`-th locus is contained in the `1`-st locus. -/
theorem rawSubtorus_zeroRowMatrix_zero_subset_one :
    rawSubtorus zeroRowMatrix zeroRowRhs 0 ⊆ rawSubtorus zeroRowMatrix zeroRowRhs 1 := by
  rw [rawSubtorus_zeroRowMatrix_zero_eq_empty]
  exact Set.empty_subset _

/-- With `m = 2`, `n = 1`, `M = ![ ![0], ![1] ]`, and `α = ![2, 1]`, distinct loci are pairwise
disjoint and `M.rank = 1`, yet `T₀ = ∅ ⊆ T₁`, refuting `(C1) ⇒ (C2)` if zero rows are permitted. -/
theorem zeroRowMatrix_counterexample :
    (∀ i j : Fin 2, i ≠ j →
      Disjoint (rawSubtorus zeroRowMatrix zeroRowRhs i)
        (rawSubtorus zeroRowMatrix zeroRowRhs j)) ∧
      zeroRowMatrix.rank = 1 ∧
      ∃ i j : Fin 2, i ≠ j ∧
        rawSubtorus zeroRowMatrix zeroRowRhs i ⊆ rawSubtorus zeroRowMatrix zeroRowRhs j :=
  ⟨disjoint_rawSubtorus_zeroRowMatrix, rank_zeroRowMatrix,
    ⟨0, 1, by decide, rawSubtorus_zeroRowMatrix_zero_subset_one⟩⟩

end ZeroRowCounterexamples

end Papers.arxiv_2606_24299
