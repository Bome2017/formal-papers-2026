module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dylan J. Altschuler, "Improved Algorithms
   for Beck--Fiala with Bounded Sets", arXiv:2609.19714 (v1), https://arxiv.org/abs/2609.19714.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Discrepancy.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Matrix.Mul

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Core Definitions and Elementary Bounds for Bounded-Set Beck--Fiala

This module collects the core definitions and reusable preliminary lemmas for the formalization of
Dylan J. Altschuler's paper *"Improved Algorithms for Beck--Fiala with Bounded Sets"*:

1. **Matrix discrepancy and hereditary discrepancy**: `matrixDiscrepancy`, column submatrices
   `colSubmatrix` (indexed by `Fin S.card` via `Finset.orderEmbOfFin`), and
   `matrixHereditaryDiscrepancy`, together with finite infimum attainment and characterization
   lemmas.
2. **Column and row supports**: `colSupportCard`, `rowSupportCard`, `absColSum`, the $\ell_1$
   column bound for matrices with entries in $[-1, 1]$, and support-bound preservation under
   `colSubmatrix`.
3. **Smoothed iterated logarithm**: `iterLog` and `iterLogStar`, monotonicity, growth/decay
   bounds, termination below $\exp(1)$, and comparison with `Real.log`.
4. **Column graph**: `columnGraph`, characterizations of its adjacency and independent sets,
   singleton independent sets, and the degree bound $d(s - 1)$ under column and row support
   bounds.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2609_19714

/-! ### Matrix Discrepancy, Column Submatrices, and Hereditary Discrepancy -/

section MatrixDiscrepancy

open scoped Discrepancy Matrix

/-- The discrepancy $\mathrm{disc}(A) = \min_{\chi \in \{-1, 1\}^n} \|A \chi\|_\infty$ of a real
matrix $A \in \mathbb{R}^{m \times n}$. -/
noncomputable def matrixDiscrepancy {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  sInf (Set.range fun χ : Discrepancy.SignVec (Fin n) ↦ ‖A *ᵥ (χ : Fin n → ℝ)‖)

/-- Definitional formula for `matrixDiscrepancy`. -/
theorem matrixDiscrepancy_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    matrixDiscrepancy A =
      sInf (Set.range fun χ : Discrepancy.SignVec (Fin n) ↦ ‖A *ᵥ (χ : Fin n → ℝ)‖) := by rfl

/-- Any sign vector provides an upper bound on `matrixDiscrepancy`. -/
theorem matrixDiscrepancy_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (χ : Discrepancy.SignVec (Fin n)) :
    matrixDiscrepancy A ≤ ‖A *ᵥ (χ : Fin n → ℝ)‖ :=
  csInf_le ⟨0, by rintro _ ⟨y, rfl⟩; exact norm_nonneg _⟩ ⟨χ, rfl⟩

/-- Finite infimum attainment for `matrixDiscrepancy`: there exists a sign vector attaining the
minimum discrepancy norm. -/
theorem exists_matrixDiscrepancy_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ∃ χ : Discrepancy.SignVec (Fin n), ‖A *ᵥ (χ : Fin n → ℝ)‖ = matrixDiscrepancy A := by
  let f : Discrepancy.SignVec (Fin n) → ℝ := fun χ ↦ ‖A *ᵥ (χ : Fin n → ℝ)‖
  have hne : (Finset.univ : Finset (Discrepancy.SignVec (Fin n))).Nonempty :=
    ⟨⟨fun _ ↦ 1, Discrepancy.isSignVector_const_one (Fin n)⟩, Finset.mem_univ _⟩
  obtain ⟨χ₀, _, hχ₀⟩ := Finset.exists_min_image Finset.univ f hne
  refine ⟨χ₀, le_antisymm ?_ (matrixDiscrepancy_le A χ₀)⟩
  refine le_csInf ⟨f χ₀, χ₀, rfl⟩ ?_
  rintro _ ⟨χ, rfl⟩
  exact hχ₀ χ (Finset.mem_univ χ)

/-- `matrixDiscrepancy` is always nonnegative. -/
theorem matrixDiscrepancy_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ matrixDiscrepancy A := by
  obtain ⟨χ, hχ⟩ := exists_matrixDiscrepancy_eq A
  rw [← hχ]
  exact norm_nonneg _

/-- Characterization of upper bounds on `matrixDiscrepancy` via existence of a sign vector. -/
theorem matrixDiscrepancy_le_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {C : ℝ} :
    matrixDiscrepancy A ≤ C ↔
      ∃ χ : Discrepancy.SignVec (Fin n), ‖A *ᵥ (χ : Fin n → ℝ)‖ ≤ C :=
  ⟨fun h ↦ let ⟨χ, hχ⟩ := exists_matrixDiscrepancy_eq A; ⟨χ, hχ.le.trans h⟩,
    fun ⟨χ, hχ⟩ ↦ (matrixDiscrepancy_le A χ).trans hχ⟩

/-- Coordinatewise characterization of `matrixDiscrepancy A ≤ C` for `0 ≤ C`. -/
theorem matrixDiscrepancy_le_iff_forall_abs_le {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {C : ℝ} (hC : 0 ≤ C) :
    matrixDiscrepancy A ≤ C ↔
      ∃ χ : Discrepancy.SignVec (Fin n),
        ∀ i : Fin m, |∑ j : Fin n, A i j * (χ : Fin n → ℝ) j| ≤ C := by
  rw [matrixDiscrepancy_le_iff]
  refine exists_congr fun χ ↦ ?_
  rw [pi_norm_le_iff_of_nonneg hC]
  simp only [Real.norm_eq_abs, Matrix.mulVec, dotProduct]

/-- Bridge between `matrixDiscrepancy` and `Discrepancy.HasDiscrepancyAtMost` on the transpose. -/
theorem matrixDiscrepancy_le_iff_hasDiscrepancyAtMost {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {C : ℝ} (hC : 0 ≤ C) :
    matrixDiscrepancy A ≤ C ↔ Discrepancy.HasDiscrepancyAtMost (fun j i ↦ A i j) C := by
  rw [matrixDiscrepancy_le_iff_forall_abs_le hC, Discrepancy.hasDiscrepancyAtMost_iff]
  constructor
  · rintro ⟨χ, hχ⟩
    refine ⟨χ.1, χ.2, fun i ↦ ?_⟩
    simpa [mul_comm] using hχ i
  · rintro ⟨ε, hε, hbound⟩
    refine ⟨⟨ε, hε⟩, fun i ↦ ?_⟩
    simpa [mul_comm] using hbound i

/-- Every matrix with zero rows has discrepancy zero. -/
@[simp]
theorem matrixDiscrepancy_zero_rows {n : ℕ} (A : Matrix (Fin 0) (Fin n) ℝ) :
    matrixDiscrepancy A = 0 := by
  refine le_antisymm ?_ (matrixDiscrepancy_nonneg A)
  rw [matrixDiscrepancy_le_iff_forall_abs_le le_rfl]
  exact ⟨⟨fun _ ↦ 1, Discrepancy.isSignVector_const_one (Fin n)⟩, fun i ↦ Fin.elim0 i⟩

/-- Every matrix with zero columns has discrepancy zero. -/
@[simp]
theorem matrixDiscrepancy_zero_cols {m : ℕ} (A : Matrix (Fin m) (Fin 0) ℝ) :
    matrixDiscrepancy A = 0 := by
  refine le_antisymm ?_ (matrixDiscrepancy_nonneg A)
  rw [matrixDiscrepancy_le_iff_forall_abs_le le_rfl]
  exact ⟨⟨fun _ ↦ 1, Discrepancy.isSignVector_const_one (Fin 0)⟩, fun _ ↦ by simp⟩

/-- The zero matrix has discrepancy zero. -/
@[simp]
theorem matrixDiscrepancy_zero (m n : ℕ) :
    matrixDiscrepancy (0 : Matrix (Fin m) (Fin n) ℝ) = 0 := by
  refine le_antisymm ?_ (matrixDiscrepancy_nonneg _)
  rw [matrixDiscrepancy_le_iff_forall_abs_le le_rfl]
  exact ⟨⟨fun _ ↦ 1, Discrepancy.isSignVector_const_one (Fin n)⟩, fun _ ↦ by simp⟩

/-- Restriction of a matrix `A` to the columns in a finite set `S`, ordered canonically via
`Finset.orderEmbOfFin`. -/
def colSubmatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (S : Finset (Fin n)) :
    Matrix (Fin m) (Fin S.card) ℝ :=
  Matrix.of fun i j ↦ A i (S.orderEmbOfFin rfl j)

/-- Definitional formula for `colSubmatrix`. -/
theorem colSubmatrix_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (S : Finset (Fin n)) :
    colSubmatrix A S = Matrix.of fun i j ↦ A i (S.orderEmbOfFin rfl j) := by rfl

/-- Entry evaluation for `colSubmatrix`. -/
@[simp]
theorem colSubmatrix_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (S : Finset (Fin n))
    (i : Fin m) (j : Fin S.card) :
    colSubmatrix A S i j = A i (S.orderEmbOfFin rfl j) := by rfl

/-- Summing a weighted row of `colSubmatrix A S` equals summing over the column subset `S`. -/
theorem sum_colSubmatrix_mul {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (S : Finset (Fin n))
    (i : Fin m) (f : Fin n → ℝ) :
    ∑ j : Fin S.card, colSubmatrix A S i j * f (S.orderEmbOfFin rfl j) =
      ∑ c ∈ S, A i c * f c := by
  have hmap : Finset.univ.map (S.orderEmbOfFin rfl).toEmbedding = S :=
    Finset.map_orderEmbOfFin_univ S rfl
  conv_rhs => rw [← hmap]
  rw [Finset.sum_map]
  exact Finset.sum_congr rfl fun j _ ↦ by simp

/-- Restricting to all columns preserves `matrixDiscrepancy`. -/
theorem matrixDiscrepancy_colSubmatrix_univ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    matrixDiscrepancy (colSubmatrix A Finset.univ) = matrixDiscrepancy A := by
  let S : Finset (Fin n) := Finset.univ
  let e : Fin S.card ≃ Fin n :=
    (S.orderIsoOfFin rfl).toEquiv.trans (Equiv.subtypeUnivEquiv Finset.mem_univ)
  have he : ∀ j : Fin S.card, e j = S.orderEmbOfFin rfl j := fun j ↦
    Finset.coe_orderIsoOfFin_apply S rfl j
  have hmul : ∀ χ : Fin S.card → ℝ, colSubmatrix A S *ᵥ χ = A *ᵥ (χ ∘ e.symm) := by
    intro χ
    ext i
    simp only [Matrix.mulVec, dotProduct, colSubmatrix_apply]
    rw [← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp [← he]
  refine le_antisymm ?_ ?_
  · obtain ⟨χ, hχ⟩ := exists_matrixDiscrepancy_eq A
    let χ' : Discrepancy.SignVec (Fin S.card) := ⟨χ.1 ∘ e, χ.2.comp e⟩
    have hmul' : colSubmatrix A S *ᵥ (χ' : Fin S.card → ℝ) = A *ᵥ (χ : Fin n → ℝ) := by
      rw [hmul]
      congr 1
      ext c
      simp [χ']
    calc matrixDiscrepancy (colSubmatrix A S)
        ≤ ‖colSubmatrix A S *ᵥ (χ' : Fin S.card → ℝ)‖ := matrixDiscrepancy_le _ χ'
      _ = ‖A *ᵥ (χ : Fin n → ℝ)‖ := by rw [hmul']
      _ = matrixDiscrepancy A := hχ
  · obtain ⟨χ, hχ⟩ := exists_matrixDiscrepancy_eq (colSubmatrix A S)
    let χ' : Discrepancy.SignVec (Fin n) := ⟨χ.1 ∘ e.symm, χ.2.comp e.symm⟩
    calc matrixDiscrepancy A
        ≤ ‖A *ᵥ (χ' : Fin n → ℝ)‖ := matrixDiscrepancy_le A χ'
      _ = ‖colSubmatrix A S *ᵥ (χ : Fin S.card → ℝ)‖ := by rw [← hmul]
      _ = matrixDiscrepancy (colSubmatrix A S) := hχ

/-- The hereditary discrepancy of a real matrix `A`, defined as the supremum of
`matrixDiscrepancy (colSubmatrix A S)` over all column subsets `S`. -/
noncomputable def matrixHereditaryDiscrepancy {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  sSup (Set.range fun S : Finset (Fin n) ↦ matrixDiscrepancy (colSubmatrix A S))

/-- Definitional formula for `matrixHereditaryDiscrepancy`. -/
theorem matrixHereditaryDiscrepancy_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    matrixHereditaryDiscrepancy A =
      sSup (Set.range fun S : Finset (Fin n) ↦ matrixDiscrepancy (colSubmatrix A S)) := by rfl

/-- The discrepancy of any column submatrix is at most `matrixHereditaryDiscrepancy`. -/
theorem matrixDiscrepancy_colSubmatrix_le_matrixHereditaryDiscrepancy {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (S : Finset (Fin n)) :
    matrixDiscrepancy (colSubmatrix A S) ≤ matrixHereditaryDiscrepancy A :=
  le_csSup (Set.finite_range _).bddAbove ⟨S, rfl⟩

/-- `matrixDiscrepancy` is bounded above by `matrixHereditaryDiscrepancy`. -/
theorem matrixDiscrepancy_le_matrixHereditaryDiscrepancy {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) :
    matrixDiscrepancy A ≤ matrixHereditaryDiscrepancy A := by
  rw [← matrixDiscrepancy_colSubmatrix_univ A]
  exact matrixDiscrepancy_colSubmatrix_le_matrixHereditaryDiscrepancy A Finset.univ

/-- `matrixHereditaryDiscrepancy` is always nonnegative. -/
theorem matrixHereditaryDiscrepancy_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ matrixHereditaryDiscrepancy A :=
  (matrixDiscrepancy_nonneg A).trans (matrixDiscrepancy_le_matrixHereditaryDiscrepancy A)

/-- Characterization of upper bounds on `matrixHereditaryDiscrepancy`. -/
theorem matrixHereditaryDiscrepancy_le_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {C : ℝ} :
    matrixHereditaryDiscrepancy A ≤ C ↔
      ∀ S : Finset (Fin n), matrixDiscrepancy (colSubmatrix A S) ≤ C := by
  rw [matrixHereditaryDiscrepancy_def,
    csSup_le_iff (Set.finite_range _).bddAbove (Set.range_nonempty _)]
  simp only [Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff]

/-- Every matrix with zero rows has hereditary discrepancy zero. -/
@[simp]
theorem matrixHereditaryDiscrepancy_zero_rows {n : ℕ} (A : Matrix (Fin 0) (Fin n) ℝ) :
    matrixHereditaryDiscrepancy A = 0 :=
  le_antisymm (matrixHereditaryDiscrepancy_le_iff.mpr fun _ ↦ (matrixDiscrepancy_zero_rows _).le)
    (matrixHereditaryDiscrepancy_nonneg A)

/-- Every matrix with zero columns has hereditary discrepancy zero. -/
@[simp]
theorem matrixHereditaryDiscrepancy_zero_cols {m : ℕ} (A : Matrix (Fin m) (Fin 0) ℝ) :
    matrixHereditaryDiscrepancy A = 0 := by
  refine le_antisymm ?_ (matrixHereditaryDiscrepancy_nonneg A)
  rw [matrixHereditaryDiscrepancy_le_iff]
  intro S
  have hS : S = ∅ := Subsingleton.elim S ∅
  subst hS
  rw [matrixDiscrepancy_le_iff_forall_abs_le le_rfl]
  exact ⟨⟨fun _ ↦ 1, Discrepancy.isSignVector_const_one _⟩,
    fun _ ↦ by rw [Finset.sum_eq_zero (fun j _ ↦ absurd j.isLt (by simp)), abs_zero]⟩

/-- The zero matrix has hereditary discrepancy zero. -/
@[simp]
theorem matrixHereditaryDiscrepancy_zero (m n : ℕ) :
    matrixHereditaryDiscrepancy (0 : Matrix (Fin m) (Fin n) ℝ) = 0 := by
  refine le_antisymm ?_ (matrixHereditaryDiscrepancy_nonneg _)
  rw [matrixHereditaryDiscrepancy_le_iff]
  intro S
  rw [matrixDiscrepancy_le_iff_forall_abs_le le_rfl]
  exact ⟨⟨fun _ ↦ 1, Discrepancy.isSignVector_const_one _⟩, fun _ ↦ by simp⟩

end MatrixDiscrepancy

/-! ### Column / Row Support and Bounded-Set Bounds -/

section SupportBounds

/-- Number of nonzero entries in column `j` of `A`. -/
noncomputable def colSupportCard {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) : ℕ := by
  classical exact (Finset.univ.filter fun i : Fin m ↦ A i j ≠ 0).card

/-- Definitional formula for `colSupportCard`. -/
theorem colSupportCard_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n)
    [DecidablePred fun i : Fin m ↦ A i j ≠ 0] :
    colSupportCard A j = (Finset.univ.filter fun i : Fin m ↦ A i j ≠ 0).card := by
  dsimp [colSupportCard]
  congr!

/-- Number of nonzero entries in row `i` of `A`. -/
noncomputable def rowSupportCard {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) : ℕ := by
  classical exact (Finset.univ.filter fun j : Fin n ↦ A i j ≠ 0).card

/-- Definitional formula for `rowSupportCard`. -/
theorem rowSupportCard_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m)
    [DecidablePred fun j : Fin n ↦ A i j ≠ 0] :
    rowSupportCard A i = (Finset.univ.filter fun j : Fin n ↦ A i j ≠ 0).card := by
  dsimp [rowSupportCard]
  congr!

/-- The $\ell_1$ sum $\sum_{i} |A_{i, j}|$ of column `j` of `A`. -/
noncomputable def absColSum {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) : ℝ :=
  ∑ i : Fin m, |A i j|

/-- Definitional formula for `absColSum`. -/
theorem absColSum_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    absColSum A j = ∑ i : Fin m, |A i j| := by rfl

/-- `absColSum` is always nonnegative. -/
theorem absColSum_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    0 ≤ absColSum A j :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- `colSupportCard` is at most the number of rows `m`. -/
theorem colSupportCard_le_rows {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    colSupportCard A j ≤ m := by
  classical
  rw [colSupportCard_def]
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_fin m)

/-- `rowSupportCard` is at most the number of columns `n`. -/
theorem rowSupportCard_le_cols {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    rowSupportCard A i ≤ n := by
  classical
  rw [rowSupportCard_def]
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_fin n)

/-- If every entry in column `j` has absolute value at most `1`, then `absColSum A j` is bounded
above by `colSupportCard A j`. -/
theorem absColSum_le_colSupportCard {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {j : Fin n}
    (hA : ∀ i : Fin m, |A i j| ≤ 1) :
    absColSum A j ≤ colSupportCard A j := by
  classical
  rw [absColSum_def, colSupportCard_def]
  let supp : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ A i j ≠ 0
  have hsum : ∑ i : Fin m, |A i j| = ∑ i ∈ supp, |A i j| := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
    simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
    simp [hi]
  rw [hsum]
  calc ∑ i ∈ supp, |A i j|
      ≤ ∑ _i ∈ supp, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ hA i
    _ = supp.card := by simp

/-- If all entries of `A` lie in `[-1, 1]` and `(colSupportCard A j : ℝ) ≤ d`, then
`absColSum A j ≤ d`. -/
theorem absColSum_le_of_colSupportCard_le {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {j : Fin n}
    {d : ℝ} (hA : ∀ i j', |A i j'| ≤ 1) (hd : (colSupportCard A j : ℝ) ≤ d) :
    absColSum A j ≤ d :=
  (absColSum_le_colSupportCard fun i ↦ hA i j).trans hd

/-- Entry bounds in `[-1, 1]` are preserved by `colSubmatrix`. -/
theorem abs_colSubmatrix_le {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {c : ℝ}
    (hA : ∀ i j, |A i j| ≤ c) (S : Finset (Fin n)) (i : Fin m) (j : Fin S.card) :
    |colSubmatrix A S i j| ≤ c := by
  rw [colSubmatrix_apply]
  exact hA i _

/-- Membership in `[-1, 1]` is preserved by `colSubmatrix`. -/
theorem colSubmatrix_mem_Icc {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : ∀ i j, A i j ∈ Set.Icc (-1 : ℝ) 1) (S : Finset (Fin n)) (i : Fin m)
    (j : Fin S.card) :
    colSubmatrix A S i j ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [colSubmatrix_apply]
  exact hA i _

/-- Column support cardinality of a column submatrix equals that of the original column. -/
theorem colSupportCard_colSubmatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (S : Finset (Fin n)) (j : Fin S.card) :
    colSupportCard (colSubmatrix A S) j = colSupportCard A (S.orderEmbOfFin rfl j) := by
  classical
  simp only [colSupportCard_def, colSubmatrix_apply]

/-- Natural-number column support bounds are preserved under `colSubmatrix`. -/
theorem colSupportCard_colSubmatrix_nat_le {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {d : ℕ}
    (hd : ∀ j : Fin n, colSupportCard A j ≤ d) (S : Finset (Fin n)) (j : Fin S.card) :
    colSupportCard (colSubmatrix A S) j ≤ d := by
  rw [colSupportCard_colSubmatrix]
  exact hd _

/-- Column support bounds are preserved under `colSubmatrix`. -/
theorem colSupportCard_colSubmatrix_le {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {d : ℝ}
    (hd : ∀ j : Fin n, (colSupportCard A j : ℝ) ≤ d) (S : Finset (Fin n)) (j : Fin S.card) :
    (colSupportCard (colSubmatrix A S) j : ℝ) ≤ d := by
  rw [colSupportCard_colSubmatrix]
  exact hd _

/-- Row support cardinality does not increase under `colSubmatrix`. -/
theorem rowSupportCard_colSubmatrix_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (S : Finset (Fin n)) (i : Fin m) :
    rowSupportCard (colSubmatrix A S) i ≤ rowSupportCard A i := by
  classical
  rw [rowSupportCard_def, rowSupportCard_def]
  let f := (S.orderEmbOfFin rfl).toEmbedding
  have hsub :
      (Finset.univ.filter fun j : Fin S.card ↦ colSubmatrix A S i j ≠ 0).map f ⊆
        Finset.univ.filter fun c : Fin n ↦ A i c ≠ 0 := by
    intro c hc
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      colSubmatrix_apply, RelEmbedding.coe_toEmbedding, f] at hc ⊢
    rcases hc with ⟨j, hj, rfl⟩
    exact hj
  calc (Finset.univ.filter fun j : Fin S.card ↦ colSubmatrix A S i j ≠ 0).card
      = ((Finset.univ.filter fun j : Fin S.card ↦ colSubmatrix A S i j ≠ 0).map f).card :=
        (Finset.card_map _).symm
    _ ≤ (Finset.univ.filter fun c : Fin n ↦ A i c ≠ 0).card := Finset.card_le_card hsub

/-- Row support bounds are preserved under `colSubmatrix`. -/
theorem rowSupportCard_colSubmatrix_real_le {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {s : ℝ}
    (hs : ∀ i : Fin m, (rowSupportCard A i : ℝ) ≤ s) (S : Finset (Fin n)) (i : Fin m) :
    (rowSupportCard (colSubmatrix A S) i : ℝ) ≤ s :=
  (Nat.cast_le.mpr (rowSupportCard_colSubmatrix_le A S i)).trans (hs i)

/-- Column $\ell_1$ norms are preserved under `colSubmatrix`. -/
theorem absColSum_colSubmatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (S : Finset (Fin n)) (j : Fin S.card) :
    absColSum (colSubmatrix A S) j = absColSum A (S.orderEmbOfFin rfl j) := by
  simp only [absColSum_def, colSubmatrix_apply]

/-- Column $\ell_1$ bounds are preserved under `colSubmatrix`. -/
theorem absColSum_colSubmatrix_le {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {d : ℝ}
    (hd : ∀ j : Fin n, absColSum A j ≤ d) (S : Finset (Fin n)) (j : Fin S.card) :
    absColSum (colSubmatrix A S) j ≤ d := by
  rw [absColSum_colSubmatrix]
  exact hd _

end SupportBounds

/-! ### Smoothed Iterated Logarithm -/

section SmoothedIterLog

/-- The $j$-th smoothed iterated logarithm defined by $\ell_0(x) = x$ and
$\ell_{j+1}(x) = \log(\exp(1) + \ell_j(x))$. -/
noncomputable def iterLog : ℕ → ℝ → ℝ
  | 0, x => x
  | j + 1, x => Real.log (Real.exp 1 + iterLog j x)

/-- Base case of `iterLog` at index `0`. -/
@[simp]
theorem iterLog_zero (x : ℝ) : iterLog 0 x = x := by rfl

/-- Recursive step of `iterLog` at index `j + 1`. -/
@[simp]
theorem iterLog_succ (j : ℕ) (x : ℝ) :
    iterLog (j + 1) x = Real.log (Real.exp 1 + iterLog j x) := by rfl

/-- Additive index composition for `iterLog`. -/
theorem iterLog_add (i j : ℕ) (x : ℝ) : iterLog (i + j) x = iterLog i (iterLog j x) := by
  induction i with
  | zero => simp
  | succ k ih => simp [Nat.succ_add, ih]

/-- For `0 ≤ x`, `iterLog j x` is always nonnegative. -/
theorem iterLog_nonneg {j : ℕ} {x : ℝ} (hx : 0 ≤ x) : 0 ≤ iterLog j x := by
  induction j with
  | zero => simpa using hx
  | succ k ih =>
    rw [iterLog_succ]
    refine Real.log_nonneg ?_
    linarith [Real.add_one_le_exp 1]

/-- For `0 < x`, `iterLog j x` is strictly positive. -/
theorem iterLog_pos {j : ℕ} {x : ℝ} (hx : 0 < x) : 0 < iterLog j x := by
  cases j with
  | zero => simpa using hx
  | succ k =>
    rw [iterLog_succ]
    refine Real.log_pos ?_
    have hk : 0 ≤ iterLog k x := iterLog_nonneg hx.le
    linarith [Real.exp_one_gt_two]

/-- For `0 ≤ x` and `j ≥ 1`, `1 ≤ iterLog j x`. -/
theorem one_le_iterLog_of_pos {j : ℕ} (hj : 1 ≤ j) {x : ℝ} (hx : 0 ≤ x) :
    1 ≤ iterLog j x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hj)
  rw [iterLog_succ]
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (Real.exp 1 + iterLog k x) :=
      Real.log_le_log (Real.exp_pos 1) (le_add_of_nonneg_right (iterLog_nonneg hx))

/-- For `1 ≤ x`, `1 ≤ iterLog j x` for every `j`. -/
theorem one_le_iterLog {j : ℕ} {x : ℝ} (hx : 1 ≤ x) : 1 ≤ iterLog j x := by
  cases j with
  | zero => simpa using hx
  | succ k => exact one_le_iterLog_of_pos (Nat.succ_pos k) (zero_le_one.trans hx)

/-- Monotonicity of `iterLog j` on `[0, ∞)`. -/
theorem iterLog_mono {j : ℕ} {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    iterLog j x ≤ iterLog j y := by
  induction j with
  | zero => simpa using hxy
  | succ k ih =>
    rw [iterLog_succ, iterLog_succ]
    exact Real.log_le_log
      (add_pos_of_pos_of_nonneg (Real.exp_pos 1) (iterLog_nonneg hx)) (by linarith)

/-- Comparison between `Real.log (iterLog j x)` and `iterLog (j + 1) x` for `0 ≤ x`. -/
theorem log_iterLog_le_iterLog_succ {j : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    Real.log (iterLog j x) ≤ iterLog (j + 1) x := by
  rcases eq_or_lt_of_le (iterLog_nonneg (j := j) hx) with h0 | hpos
  · rw [← h0, Real.log_zero]
    exact (iterLog_nonneg (j := j + 1) hx)
  · rw [iterLog_succ]
    exact Real.log_le_log hpos (le_add_of_nonneg_left (Real.exp_pos 1).le)

/-- Multiplicative contraction of `iterLog` above `exp 1`: if `exp 1 ≤ iterLog j x`, then
`iterLog (j + 1) x ≤ (2 / exp 1) * iterLog j x`. -/
theorem iterLog_succ_le_mul {j : ℕ} {x : ℝ} (hx : Real.exp 1 ≤ iterLog j x) :
    iterLog (j + 1) x ≤ (2 / Real.exp 1) * iterLog j x := by
  set u : ℝ := iterLog j x
  set e : ℝ := Real.exp 1
  have he : 0 < e := Real.exp_pos 1
  have hu : e ≤ u := hx
  have hu0 : 0 < u := he.trans_le hu
  have h1u : 0 < 1 + u / e := by positivity
  have hmul : e + u = e * (1 + u / e) := by field_simp [he.ne']
  rw [iterLog_succ, hmul, Real.log_mul he.ne' h1u.ne', Real.log_exp]
  have hlog : Real.log (1 + u / e) ≤ u / e := by
    linarith [Real.log_le_sub_one_of_pos h1u]
  have hge : 1 ≤ u / e := (one_le_div he).mpr hu
  calc 1 + Real.log (1 + u / e)
      ≤ 1 + u / e := by linarith
    _ ≤ u / e + u / e := by linarith
    _ = (2 / e) * u := by ring

/-- Once `iterLog j x ≤ exp 1` (for `0 ≤ x`), all subsequent iterates remain at most `exp 1`. -/
theorem iterLog_le_exp_of_le {j k : ℕ} (hjk : j ≤ k) {x : ℝ} (hx : 0 ≤ x)
    (hj : iterLog j x ≤ Real.exp 1) : iterLog k x ≤ Real.exp 1 := by
  have hstep : ∀ i : ℕ, iterLog i x ≤ Real.exp 1 → iterLog (i + 1) x ≤ Real.exp 1 := by
    intro i hi
    have hie : Real.exp 1 + iterLog i x ≤ Real.exp 1 * Real.exp 1 := by
      have h2e : 2 * Real.exp 1 ≤ Real.exp 1 * Real.exp 1 :=
        mul_le_mul_of_nonneg_right Real.exp_one_gt_two.le (Real.exp_pos 1).le
      linarith
    have hpos : 0 < Real.exp 1 + iterLog i x :=
      add_pos_of_pos_of_nonneg (Real.exp_pos 1) (iterLog_nonneg hx)
    have hlog : Real.log (Real.exp 1 + iterLog i x) ≤ Real.log (Real.exp 2) := by
      refine Real.log_le_log hpos ?_
      have hexp2 : Real.exp 1 * Real.exp 1 = Real.exp 2 := by
        rw [← Real.exp_add]; norm_num
      exact hie.trans_eq hexp2
    rw [iterLog_succ]
    calc Real.log (Real.exp 1 + iterLog i x)
        ≤ Real.log (Real.exp 2) := hlog
      _ = 2 := Real.log_exp 2
      _ ≤ Real.exp 1 := Real.exp_one_gt_two.le
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
  induction d with
  | zero => simpa using hj
  | succ d ih =>
    rw [← Nat.add_assoc]
    exact hstep (j + d) (ih (Nat.le_add_right j d))

/-- Every real number eventually drops to at most `exp 1` under `iterLog`. -/
theorem exists_iterLog_le_exp_real (x : ℝ) : ∃ j : ℕ, iterLog j x ≤ Real.exp 1 := by
  by_contra! h
  have hx : Real.exp 1 < x := by simpa using h 0
  have hx0 : 0 < x := (Real.exp_pos 1).trans hx
  have hpow : ∀ j : ℕ, iterLog j x ≤ (2 / Real.exp 1) ^ j * x := by
    intro j
    induction j with
    | zero => simp
    | succ k ih =>
      calc iterLog (k + 1) x
          ≤ (2 / Real.exp 1) * iterLog k x := iterLog_succ_le_mul (h k).le
        _ ≤ (2 / Real.exp 1) * ((2 / Real.exp 1) ^ k * x) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
        _ = (2 / Real.exp 1) ^ (k + 1) * x := by ring
  have hlt1 : 2 / Real.exp 1 < 1 := (div_lt_one (Real.exp_pos 1)).mpr Real.exp_one_gt_two
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (div_pos (Real.exp_pos 1) hx0) hlt1
  have hcontra : iterLog j x < Real.exp 1 :=
    (hpow j).trans_lt ((lt_div_iff₀ hx0).mp hj)
  exact (h j).not_gt hcontra

/-- Termination of the smoothed iterated logarithm on `ℕ`: for every `n`, some `iterLog j n` is
at most `exp 1`. -/
theorem exists_iterLog_le_exp (n : ℕ) : ∃ j : ℕ, iterLog j (n : ℝ) ≤ Real.exp 1 :=
  exists_iterLog_le_exp_real (n : ℝ)

/-- The smoothed iterated logarithm $\log^* n := \min \{j \ge 0 : \ell_j(n) \le \exp(1)\}$. -/
noncomputable def iterLogStar (n : ℕ) : ℕ := by
  classical exact Nat.find (exists_iterLog_le_exp n)

/-- Definitional formula for `iterLogStar`. -/
theorem iterLogStar_def (n : ℕ) :
    iterLogStar n = @Nat.find _ (Classical.decPred _) (exists_iterLog_le_exp n) := by rfl

/-- By definition, `iterLog (iterLogStar n) n ≤ exp 1`. -/
theorem iterLog_iterLogStar_le (n : ℕ) : iterLog (iterLogStar n) (n : ℝ) ≤ Real.exp 1 := by
  classical exact Nat.find_spec (exists_iterLog_le_exp n)

/-- Threshold characterization of `iterLogStar`: `iterLogStar n ≤ k` iff `iterLog k n ≤ exp 1`. -/
theorem iterLogStar_le_iff {n k : ℕ} :
    iterLogStar n ≤ k ↔ iterLog k (n : ℝ) ≤ Real.exp 1 := by
  constructor
  · intro h
    exact iterLog_le_exp_of_le h (Nat.cast_nonneg n) (iterLog_iterLogStar_le n)
  · intro hk
    classical exact Nat.find_min' (exists_iterLog_le_exp n) hk

/-- Monotonicity of `iterLogStar`. -/
theorem iterLogStar_mono {m n : ℕ} (hmn : m ≤ n) : iterLogStar m ≤ iterLogStar n := by
  rw [iterLogStar_le_iff]
  exact (iterLog_mono (Nat.cast_nonneg m) (Nat.cast_le.mpr hmn)).trans (iterLog_iterLogStar_le n)

/-- `iterLogStar 0 = 0`. -/
@[simp]
theorem iterLogStar_zero : iterLogStar 0 = 0 :=
  Nat.eq_zero_of_le_zero (iterLogStar_le_iff.mpr (by simpa using (Real.exp_pos 1).le))

/-- Below `iterLogStar n`, the smoothed iterated logarithm strictly exceeds `exp 1`. -/
theorem lt_iterLog_of_lt_iterLogStar {n j : ℕ} (hj : j < iterLogStar n) :
    Real.exp 1 < iterLog j (n : ℝ) := by
  classical
  exact lt_of_not_ge (Nat.find_min (exists_iterLog_le_exp n) hj)

/-- Below `iterLogStar n`, the smoothed iterated logarithm is at least `exp 1`. -/
theorem le_iterLog_of_lt_iterLogStar {n j : ℕ} (hj : j < iterLogStar n) :
    Real.exp 1 ≤ iterLog j (n : ℝ) :=
  (lt_iterLog_of_lt_iterLogStar hj).le

end SmoothedIterLog

/-! ### The Column Graph -/

section ColumnGraph

/-- The column graph of a matrix `A`: vertices are columns `Fin n`, and two distinct columns are
adjacent iff some row `i` is nonzero on both. -/
def columnGraph {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : SimpleGraph (Fin n) where
  Adj j₁ j₂ := j₁ ≠ j₂ ∧ ∃ i : Fin m, A i j₁ ≠ 0 ∧ A i j₂ ≠ 0
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.elim fun i hi ↦ ⟨i, hi.2, hi.1⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional formula for `columnGraph`. -/
theorem columnGraph_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    columnGraph A = {
      Adj := fun j₁ j₂ ↦ j₁ ≠ j₂ ∧ ∃ i : Fin m, A i j₁ ≠ 0 ∧ A i j₂ ≠ 0
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.elim fun i hi ↦ ⟨i, hi.2, hi.1⟩⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩
    } := by rfl

/-- Characterization of adjacency in `columnGraph A`. -/
@[simp]
theorem columnGraph_adj {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (j₁ j₂ : Fin n) :
    (columnGraph A).Adj j₁ j₂ ↔ j₁ ≠ j₂ ∧ ∃ i : Fin m, A i j₁ ≠ 0 ∧ A i j₂ ≠ 0 := by rfl

/-- Independent sets in `columnGraph A` are precisely sets of columns with pairwise disjoint row
supports. -/
theorem isIndepSet_columnGraph_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {R : Set (Fin n)} :
    (columnGraph A).IsIndepSet R ↔
      ∀ j₁ ∈ R, ∀ j₂ ∈ R, j₁ ≠ j₂ → ∀ i : Fin m, A i j₁ = 0 ∨ A i j₂ = 0 := by
  rw [SimpleGraph.isIndepSet_iff]
  constructor
  · intro h j₁ hj₁ j₂ hj₂ hne i
    have hna := h hj₁ hj₂ hne
    dsimp only at hna
    rw [columnGraph_adj, not_and, not_exists] at hna
    have hi := hna hne i
    rwa [not_and_or, not_ne_iff, not_ne_iff] at hi
  · intro h j₁ hj₁ j₂ hj₂ hne
    rw [columnGraph_adj, not_and, not_exists]
    intro _ i
    rw [not_and_or, not_ne_iff, not_ne_iff]
    exact h j₁ hj₁ j₂ hj₂ hne i

/-- Any singleton column set is an independent set in `columnGraph A`. -/
theorem isIndepSet_singleton {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    (columnGraph A).IsIndepSet ({j} : Set (Fin n)) :=
  (SimpleGraph.isIndepSet_iff _).mpr (Set.pairwise_singleton _ _)

/-- Every row `i` is supported on at most one column of any independent set `R` in
`columnGraph A`. -/
theorem isIndepSet_columnGraph_unique_col {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {R : Set (Fin n)} (hR : (columnGraph A).IsIndepSet R) {i : Fin m} {j₁ j₂ : Fin n}
    (hj₁ : j₁ ∈ R) (hj₂ : j₂ ∈ R) (h1 : A i j₁ ≠ 0) (h2 : A i j₂ ≠ 0) : j₁ = j₂ := by
  by_contra hne
  rcases isIndepSet_columnGraph_iff.mp hR j₁ hj₁ j₂ hj₂ hne i with h | h <;> contradiction

/-- Adjacency in `columnGraph (colSubmatrix A S)` matches adjacency in `columnGraph A` along the
canonical embedding of `S`. -/
theorem columnGraph_colSubmatrix_adj {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (S : Finset (Fin n)) (j₁ j₂ : Fin S.card) :
    (columnGraph (colSubmatrix A S)).Adj j₁ j₂ ↔
      (columnGraph A).Adj (S.orderEmbOfFin rfl j₁) (S.orderEmbOfFin rfl j₂) := by
  simp only [columnGraph_adj, colSubmatrix_apply, ne_eq, (S.orderEmbOfFin rfl).injective.eq_iff]

/-- Independent sets in `columnGraph (colSubmatrix A S)` correspond to independent sets in
`columnGraph A` under the canonical embedding of `S`. -/
theorem isIndepSet_colSubmatrix_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (S : Finset (Fin n)) (R : Set (Fin S.card)) :
    (columnGraph (colSubmatrix A S)).IsIndepSet R ↔
      (columnGraph A).IsIndepSet ((S.orderEmbOfFin rfl) '' R) := by
  rw [SimpleGraph.isIndepSet_iff, SimpleGraph.isIndepSet_iff]
  constructor
  · intro h
    rintro _ ⟨j₁, hj₁, rfl⟩ _ ⟨j₂, hj₂, rfl⟩ hne
    rw [← columnGraph_colSubmatrix_adj]
    exact h hj₁ hj₂ fun h12 ↦ hne (congrArg _ h12)
  · intro h j₁ hj₁ j₂ hj₂ hne
    rw [columnGraph_colSubmatrix_adj]
    exact h ⟨j₁, hj₁, rfl⟩ ⟨j₂, hj₂, rfl⟩ ((S.orderEmbOfFin rfl).injective.ne hne)

/-- Degree bound in `columnGraph A` in terms of `neighborFinset`: if column `j` has at most `d`
nonzero entries and every row has at most `s ≥ 1` nonzero entries, then `j` has at most
`d * (s - 1)` neighbors. -/
theorem card_neighborFinset_columnGraph_le {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {j : Fin n} {d s : ℝ}
    (hd : (colSupportCard A j : ℝ) ≤ d)
    (hs : ∀ i : Fin m, (rowSupportCard A i : ℝ) ≤ s) (hs1 : 1 ≤ s)
    [Fintype ((columnGraph A).neighborSet j)] :
    (((columnGraph A).neighborFinset j).card : ℝ) ≤ d * (s - 1) := by
  classical
  let colSupp : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ A i j ≠ 0
  let rowOther : Fin m → Finset (Fin n) :=
    fun i ↦ (Finset.univ.filter fun j' : Fin n ↦ A i j' ≠ 0).erase j
  have hsub : (columnGraph A).neighborFinset j ⊆ colSupp.biUnion rowOther := by
    intro j' hj'
    rw [SimpleGraph.mem_neighborFinset, columnGraph_adj] at hj'
    rcases hj' with ⟨hne, i, hij, hij'⟩
    refine Finset.mem_biUnion.mpr ⟨i, ?_, ?_⟩
    · simp [colSupp, hij]
    · simp [rowOther, hne.symm, hij']
  have hcard_nat :
      ((columnGraph A).neighborFinset j).card ≤ ∑ i ∈ colSupp, (rowOther i).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hcard_real : (((columnGraph A).neighborFinset j).card : ℝ) ≤
      ∑ i ∈ colSupp, ((rowOther i).card : ℝ) := by
    exact_mod_cast hcard_nat
  have hrow : ∀ i ∈ colSupp, ((rowOther i).card : ℝ) ≤ s - 1 := by
    intro i hi
    have hij : A i j ≠ 0 := (Finset.mem_filter.mp hi).2
    have hj_mem : j ∈ Finset.univ.filter fun j' : Fin n ↦ A i j' ≠ 0 := by
      simp [hij]
    have hcard_erase : (rowOther i).card = rowSupportCard A i - 1 := by
      rw [rowSupportCard_def]
      exact Finset.card_erase_of_mem hj_mem
    have hpos : 1 ≤ rowSupportCard A i := by
      rw [rowSupportCard_def]
      exact Finset.card_pos.mpr ⟨j, hj_mem⟩
    rw [hcard_erase, Nat.cast_sub hpos, Nat.cast_one]
    exact sub_le_sub_right (hs i) 1
  have hcol : (colSupp.card : ℝ) = (colSupportCard A j : ℝ) := by
    rw [colSupportCard_def]
  calc (((columnGraph A).neighborFinset j).card : ℝ)
      ≤ ∑ i ∈ colSupp, ((rowOther i).card : ℝ) := hcard_real
    _ ≤ ∑ _i ∈ colSupp, (s - 1) := Finset.sum_le_sum hrow
    _ = (colSupp.card : ℝ) * (s - 1) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = (colSupportCard A j : ℝ) * (s - 1) := by rw [hcol]
    _ ≤ d * (s - 1) := mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr hs1)

/-- Degree bound in `columnGraph A` phrased via `SimpleGraph.degree`. -/
theorem degree_columnGraph_le {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {j : Fin n} {d s : ℝ}
    (hd : (colSupportCard A j : ℝ) ≤ d)
    (hs : ∀ i : Fin m, (rowSupportCard A i : ℝ) ≤ s) (hs1 : 1 ≤ s)
    [Fintype ((columnGraph A).neighborSet j)] :
    ((columnGraph A).degree j : ℝ) ≤ d * (s - 1) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  exact card_neighborFinset_columnGraph_le hd hs hs1

/-- Natural-number degree bound in `columnGraph A`. -/
theorem degree_columnGraph_nat_le {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {j : Fin n} {d s : ℕ}
    (hd : colSupportCard A j ≤ d) (hs : ∀ i : Fin m, rowSupportCard A i ≤ s)
    [Fintype ((columnGraph A).neighborSet j)] :
    (columnGraph A).degree j ≤ d * (s - 1) := by
  by_cases hs1 : 1 ≤ s
  · have hreal : ((columnGraph A).degree j : ℝ) ≤ (d : ℝ) * ((s : ℝ) - 1) :=
      degree_columnGraph_le (Nat.cast_le.mpr hd) (fun i ↦ Nat.cast_le.mpr (hs i))
        (by exact_mod_cast hs1)
    rw [← Nat.cast_one, ← Nat.cast_sub hs1, ← Nat.cast_mul] at hreal
    exact Nat.cast_le.mp hreal
  · have hs0 : s = 0 := by omega
    subst hs0
    have hzero : ∀ i : Fin m, A i j = 0 := by
      intro i
      by_contra hij
      have hpos : 1 ≤ rowSupportCard A i := by
        classical
        rw [rowSupportCard_def]
        exact Finset.card_pos.mpr ⟨j, by simp [hij]⟩
      have := (hs i).trans' hpos
      omega
    have hempty : (columnGraph A).neighborFinset j = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro j' hj'
      rw [SimpleGraph.mem_neighborFinset, columnGraph_adj] at hj'
      rcases hj' with ⟨_, i, hij, _⟩
      exact hij (hzero i)
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hempty, Finset.card_empty]
    exact Nat.zero_le _

end ColumnGraph

end Papers.arxiv_2609_19714
