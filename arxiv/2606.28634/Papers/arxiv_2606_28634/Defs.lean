module

/- Source paper attribution (adapted work):
Authors: Amin Bahmanian, Anna Johnsen-Yu.
Title: "The Andersen-Hoffman Theorem for Equitable Rectangles",
arXiv:2606.28634v1 (arXiv:2606.28634, v1), https://arxiv.org/abs/2606.28634.
Copyright © 2026 Amin Bahmanian, Anna Johnsen-Yu.
License: Creative Commons Attribution 4.0 International (CC BY 4.0),
https://creativecommons.org/licenses/by/4.0/ and
https://creativecommons.org/licenses/by/4.0/legalcode.
Disclaimer of warranties: provided without warranties per CC BY 4.0 Section 5.
Adaptation: AI-generated Lean 4 formalization adapted from the source preprint;
no endorsement by the original authors is implied. -/

public import PaperLib.Combinatorics.LatinSquare.Basic
public import Mathlib.Data.Rat.Floor
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import Mathlib.Algebra.BigOperators.Field

/-!
# Equitable $\boldsymbol{\rho}$-Latin Rectangles, External Symmetry, and Admissibility

Foundational definitions, counting identities, rounding characterizations, symmetry/diagonal-tail
bridges, admissibility conditions `(ncond0)`--`(ncond5)`, and the symmetric equitable
$\boldsymbol{\rho}$-Sudoku example (Table 1) from *The Andersen-Hoffman Theorem for Equitable
Rectangles* (`arXiv:2606.28634v1`).

## Main declarations

All declarations in this file live in `namespace Papers.arxiv_2606_28634`:

- `symbolCount`, `rowSymbolCount`, `colSymbolCount`, `partialSymbolCount`,
  `partialRowSymbolCount`, `partialColSymbolCount`, `sum_rowSymbolCount_eq_symbolCount`,
  `sum_colSymbolCount_eq_symbolCount`, `sum_symbolCount_eq_card_mul`, `sum_rowSymbolCount_univ`,
  `sum_colSymbolCount_univ`, `isPartialLatinSquare_iff_partialCount_le_one`.
- `IsSymbolBudget`, `IsDiagonalTail`, `IsEquitableRhoLatinRect`, `IsEquitableRhoLatinSquare`,
  `IsRhoLatinRect`, `IsRhoLatinSquare`, `floor_natCast_div_eq_ediv`, `ceil_natCast_div_eq_ediv`,
  `dvd_iff_ceil_div_eq_floor_div`, `not_dvd_iff_ceil_div_eq_floor_div_add_one`,
  `isEquitableRhoLatinRect_const_iff_isLatinRectangle`,
  `isEquitableRhoLatinSquare_const_iff_isLatinSquare`,
  `isPartialLatinSquare_topLeft_of_isLatinRectangle`.
- `IsExternallySymmetric`, `ExtendsTopLeft`, `IsSymmetricOff`, `diagTailCount`,
  `HasDiagonalTail`, `HasPrescribedDiagonal`, `IsSymm.isExternallySymmetric`,
  `exists_isExternallySymmetric_not_isSymm`, `isSymmetricOff_iff_blocks`,
  `isSymmetricOff_zero_iff_isSymm`, `IsSymm.isSymm_of_extendsTopLeft_isSymmetricOff`,
  `IsExternallySymmetric.isExternallySymmetric_of_extendsTopLeft_isSymmetricOff`,
  `hasDiagonalTail_iff_diagTailCount_eq`, `isEquitableRhoLatinSquare_conj_perm`,
  `exists_perm_fixing_lt_realizing_diagTail`.
- `IsForcedSymbol`, `IsFreeSymbol`, `freeSymbols`, `etaRow`, `etaSym`,
  `sum_etaRow_eq_sum_etaSym`, `oddSlackSymbols`, `NCond0`, `NCond1`, `NCond2`, `NCond3`,
  `IsEquitablyAdmissible`, `nCond3_of_sum_eq_sq`, `nCond2_and_nCond3_iff`, `NCond4`, `NCond5`,
  `HeinrichEquivCond`.
- `sudokuSubsquareCount`, `IsEquitableSudokuSquare`, `sudokuTableOneEntry`, `sudokuTableOne`,
  `isSymm_and_isEquitableSudokuSquare_sudokuTableOne`.

## Source correspondence

`arXiv_The_Andersen_Hoffman_Theorem_for_Equitable_Rectangles.tex`
(`arXiv:2606.28634v1`):
- Section 1 (lines 75--120): symbol counts, `IsSymbolBudget`, `IsDiagonalTail`,
  `IsEquitableRhoLatinRect`, `IsEquitableRhoLatinSquare`, `IsRhoLatinRect`,
  `IsRhoLatinSquare`, `IsExternallySymmetric`, `ExtendsTopLeft`, `IsSymmetricOff`,
  `diagTailCount`, `HasDiagonalTail`, `HasPrescribedDiagonal`, and permutation invariance.
- Section 1 & Section 3 (lines 147--189, `\eqref{ncond0}`--`\eqref{ncond5}`, Remark 3.1
  `\label{rmkequivcond}`, lines 517--526, and line 578): `IsForcedSymbol`, `IsFreeSymbol`,
  `freeSymbols`, `etaRow`, `etaSym`, `oddSlackSymbols`, `NCond0`--`NCond5`,
  `IsEquitablyAdmissible`, and `HeinrichEquivCond`.
- Section 5 (`\label{tab:Sudokuex}`, lines 626--646): `IsEquitableSudokuSquare` and
  `sudokuTableOne`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_28634

open Matrix

/-! ### 1. Symbol Occurrence Counts on `Matrix` -/

section SymbolCounts

variable {ι κ α : Type*}

/-- Total number of occurrences `|M_ℓ|` of symbol `ℓ` in a matrix `M : Matrix ι κ α`. -/
noncomputable def symbolCount [Fintype ι] [Fintype κ] (M : Matrix ι κ α) (ℓ : α) : ℕ := by
  classical exact (Finset.univ.filter fun p : ι × κ ↦ M p.1 p.2 = ℓ).card

/-- Definitional unfolding of `symbolCount`. -/
lemma symbolCount_def [Fintype ι] [Fintype κ] [DecidableEq α] (M : Matrix ι κ α) (ℓ : α) :
    (symbolCount M) ℓ = (Finset.univ.filter fun p : ι × κ ↦ M p.1 p.2 = ℓ).card := by
  classical simp only [symbolCount]; congr!

/-- Number of occurrences `|M_ℓ^i|` of symbol `ℓ` in row `i` of `M : Matrix ι κ α`. -/
noncomputable def rowSymbolCount [Fintype κ] (M : Matrix ι κ α) (i : ι) (ℓ : α) : ℕ := by
  classical exact (Finset.univ.filter fun j : κ ↦ M i j = ℓ).card

/-- Definitional unfolding of `rowSymbolCount`. -/
lemma rowSymbolCount_def [Fintype κ] [DecidableEq α] (M : Matrix ι κ α) (i : ι) (ℓ : α) :
    (rowSymbolCount M) i ℓ = (Finset.univ.filter fun j : κ ↦ M i j = ℓ).card := by
  classical simp only [rowSymbolCount]; congr!

/-- Number of occurrences `|^j M_ℓ|` of symbol `ℓ` in column `j` of `M : Matrix ι κ α`. -/
noncomputable def colSymbolCount [Fintype ι] (M : Matrix ι κ α) (j : κ) (ℓ : α) : ℕ := by
  classical exact (Finset.univ.filter fun i : ι ↦ M i j = ℓ).card

/-- Definitional unfolding of `colSymbolCount`. -/
lemma colSymbolCount_def [Fintype ι] [DecidableEq α] (M : Matrix ι κ α) (j : κ) (ℓ : α) :
    (colSymbolCount M) j ℓ = (Finset.univ.filter fun i : ι ↦ M i j = ℓ).card := by
  classical simp only [colSymbolCount]; congr!

/-- Number of filled occurrences of symbol `ℓ` in an `Option`-valued partial matrix
`P : Matrix ι κ (Option α)`. -/
noncomputable def partialSymbolCount [Fintype ι] [Fintype κ]
    (P : Matrix ι κ (Option α)) (ℓ : α) : ℕ :=
  (symbolCount P) (some ℓ)

/-- Definitional unfolding of `partialSymbolCount`. -/
lemma partialSymbolCount_def [Fintype ι] [Fintype κ] (P : Matrix ι κ (Option α)) (ℓ : α) :
    (partialSymbolCount P) ℓ = (symbolCount P) (some ℓ) := rfl

/-- Number of filled occurrences of symbol `ℓ` in row `i` of a partial matrix `P`. -/
noncomputable def partialRowSymbolCount [Fintype κ]
    (P : Matrix ι κ (Option α)) (i : ι) (ℓ : α) : ℕ := (rowSymbolCount P) i (some ℓ)

/-- Definitional unfolding of `partialRowSymbolCount`. -/
lemma partialRowSymbolCount_def [Fintype κ] (P : Matrix ι κ (Option α)) (i : ι) (ℓ : α) :
    (partialRowSymbolCount P) i ℓ = (rowSymbolCount P) i (some ℓ) := rfl

/-- Number of filled occurrences of symbol `ℓ` in column `j` of a partial matrix `P`. -/
noncomputable def partialColSymbolCount [Fintype ι]
    (P : Matrix ι κ (Option α)) (j : κ) (ℓ : α) : ℕ := (colSymbolCount P) j (some ℓ)

/-- Definitional unfolding of `partialColSymbolCount`. -/
lemma partialColSymbolCount_def [Fintype ι] (P : Matrix ι κ (Option α)) (j : κ) (ℓ : α) :
    (partialColSymbolCount P) j ℓ = (colSymbolCount P) j (some ℓ) := rfl

/-- Converting a total matrix `M` to a completely filled partial matrix preserves symbol counts. -/
@[simp, grind =]
lemma partialSymbolCount_map_some [Fintype ι] [Fintype κ] (M : Matrix ι κ α) (ℓ : α) :
    (partialSymbolCount (M.map some)) ℓ = (symbolCount M) ℓ := by
  classical
  rw [partialSymbolCount_def, symbolCount_def, symbolCount_def]
  congr 1; ext ⟨i, j⟩; rw [Finset.mem_filter, Finset.mem_filter]; simp [map_apply]

/-- Converting a total matrix `M` to a completely filled partial matrix preserves row symbol
counts. -/
@[simp, grind =]
lemma partialRowSymbolCount_map_some [Fintype κ] (M : Matrix ι κ α) (i : ι) (ℓ : α) :
    (partialRowSymbolCount (M.map some)) i ℓ = (rowSymbolCount M) i ℓ := by
  classical
  rw [partialRowSymbolCount_def, rowSymbolCount_def, rowSymbolCount_def]
  congr 1; ext j; rw [Finset.mem_filter, Finset.mem_filter]; simp [map_apply]

/-- Converting a total matrix `M` to a completely filled partial matrix preserves column symbol
counts. -/
@[simp, grind =]
lemma partialColSymbolCount_map_some [Fintype ι] (M : Matrix ι κ α) (j : κ) (ℓ : α) :
    (partialColSymbolCount (M.map some)) j ℓ = (colSymbolCount M) j ℓ := by
  classical
  rw [partialColSymbolCount_def, colSymbolCount_def, colSymbolCount_def]
  congr 1; ext i; rw [Finset.mem_filter, Finset.mem_filter]; simp [map_apply]

/-- A partial matrix `P : Matrix ι κ (Option α)` is a partial Latin square iff every symbol
occurs at most once in every row and every column. -/
theorem isPartialLatinSquare_iff_partialCount_le_one [Fintype ι] [Fintype κ]
    (P : Matrix ι κ (Option α)) :
    IsPartialLatinSquare P ↔
      (∀ i ℓ, (partialRowSymbolCount P) i ℓ ≤ 1) ∧ ∀ j ℓ, (partialColSymbolCount P) j ℓ ≤ 1 := by
  classical
  simp only [partialRowSymbolCount_def, partialColSymbolCount_def, rowSymbolCount_def,
    colSymbolCount_def, Finset.card_le_one, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨hr, hc⟩ ↦ ⟨fun i ℓ j₁ h₁ j₂ h₂ ↦ hr i j₁ j₂ ℓ h₁ h₂,
      fun j ℓ i₁ h₁ i₂ h₂ ↦ hc j i₁ i₂ ℓ h₁ h₂⟩,
    fun ⟨hr, hc⟩ ↦ ⟨fun i j₁ j₂ ℓ h₁ h₂ ↦ hr i ℓ j₁ h₁ j₂ h₂,
      fun j i₁ i₂ ℓ h₁ h₂ ↦ hc j ℓ i₁ h₁ i₂ h₂⟩⟩

/-- Row symbol counts are invariant under matrix transposition. -/
@[simp, grind =]
lemma rowSymbolCount_transpose [Fintype ι] (M : Matrix ι κ α) (j : κ) (ℓ : α) :
    rowSymbolCount Mᵀ j ℓ = colSymbolCount M j ℓ := by
  classical rw [rowSymbolCount_def, colSymbolCount_def]; rfl

/-- Column symbol counts are invariant under matrix transposition. -/
@[simp, grind =]
lemma colSymbolCount_transpose [Fintype κ] (M : Matrix ι κ α) (i : ι) (ℓ : α) :
    colSymbolCount Mᵀ i ℓ = rowSymbolCount M i ℓ := by
  classical rw [colSymbolCount_def, rowSymbolCount_def]; rfl

/-- Total symbol counts are invariant under matrix transposition. -/
@[simp, grind =]
lemma symbolCount_transpose [Fintype ι] [Fintype κ] (M : Matrix ι κ α) (ℓ : α) :
    symbolCount Mᵀ ℓ = symbolCount M ℓ := by
  classical
  rw [symbolCount_def, symbolCount_def]
  refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) (fun p hp ↦ ?_)
    (fun p₁ _ p₂ _ h ↦ Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1) (fun q hq ↦ ?_)
  · rw [Finset.mem_filter] at hp ⊢; exact ⟨Finset.mem_univ _, hp.2⟩
  · rw [Finset.mem_filter] at hq; refine ⟨(q.2, q.1), ?_, rfl⟩
    rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hq.2⟩

/-- Summing `rowSymbolCount M i ℓ` over all rows `i` equals `symbolCount M ℓ`. -/
@[simp]
theorem sum_rowSymbolCount_eq_symbolCount [Fintype ι] [Fintype κ] (M : Matrix ι κ α) (ℓ : α) :
    ∑ i : ι, (rowSymbolCount M) i ℓ = (symbolCount M) ℓ := by
  classical
  simp_rw [rowSymbolCount_def, symbolCount_def, Finset.card_filter]
  exact (Fintype.sum_prod_type (fun p : ι × κ ↦ if M p.1 p.2 = ℓ then (1 : ℕ) else 0)).symm

/-- Summing `colSymbolCount M j ℓ` over all columns `j` equals `symbolCount M ℓ`. -/
@[simp]
theorem sum_colSymbolCount_eq_symbolCount [Fintype ι] [Fintype κ] (M : Matrix ι κ α) (ℓ : α) :
    ∑ j : κ, (colSymbolCount M) j ℓ = (symbolCount M) ℓ := by
  classical
  simp_rw [colSymbolCount_def, symbolCount_def, Finset.card_filter]
  exact (Fintype.sum_prod_type_right' (fun i j ↦ if M i j = ℓ then (1 : ℕ) else 0)).symm

/-- Summing `rowSymbolCount M i ℓ` over all symbols `ℓ` in `[Fintype α]` equals `Fintype.card κ`.
-/
@[simp, grind =]
theorem sum_rowSymbolCount_univ [Fintype κ] [Fintype α] (M : Matrix ι κ α) (i : ι) :
    ∑ ℓ : α, (rowSymbolCount M) i ℓ = Fintype.card κ := by
  classical
  simp_rw [rowSymbolCount_def]
  rw [← Finset.card_univ]
  exact (Finset.card_eq_sum_card_fiberwise (f := fun j : κ ↦ M i j)
    (fun _ _ ↦ Finset.mem_univ _)).symm

/-- Summing `colSymbolCount M j ℓ` over all symbols `ℓ` in `[Fintype α]` equals `Fintype.card ι`.
-/
@[simp, grind =]
theorem sum_colSymbolCount_univ [Fintype ι] [Fintype α] (M : Matrix ι κ α) (j : κ) :
    ∑ ℓ : α, (colSymbolCount M) j ℓ = Fintype.card ι := by
  classical
  simp_rw [colSymbolCount_def]
  rw [← Finset.card_univ]
  exact (Finset.card_eq_sum_card_fiberwise (f := fun i : ι ↦ M i j)
    (fun _ _ ↦ Finset.mem_univ _)).symm

/-- Summing `symbolCount M ℓ` over all symbols `ℓ` in `[Fintype α]` equals
`Fintype.card ι * Fintype.card κ`. -/
@[simp, grind =]
theorem sum_symbolCount_eq_card_mul [Fintype ι] [Fintype κ] [Fintype α] (M : Matrix ι κ α) :
    ∑ ℓ : α, (symbolCount M) ℓ = Fintype.card ι * Fintype.card κ := by
  classical
  simp_rw [symbolCount_def]
  rw [← Fintype.card_prod, ← Finset.card_univ]
  exact (Finset.card_eq_sum_card_fiberwise (f := fun p : ι × κ ↦ M p.1 p.2)
    (fun _ _ ↦ Finset.mem_univ _)).symm

/-- On an `r × r` square matrix, summing `symbolCount M ℓ` over all symbols equals `r ^ 2`. -/
@[grind =]
theorem sum_symbolCount_eq_sq {r : ℕ} [Fintype α] (M : Matrix (Fin r) (Fin r) α) :
    ∑ ℓ : α, (symbolCount M) ℓ = r ^ 2 := by
  rw [sum_symbolCount_eq_card_mul, Fintype.card_fin, sq]

/-- Each row symbol count is bounded by the total symbol count. -/
theorem rowSymbolCount_le_symbolCount [Fintype ι] [Fintype κ] (M : Matrix ι κ α) (i : ι) (ℓ : α) :
    (rowSymbolCount M) i ℓ ≤ (symbolCount M) ℓ := by
  rw [← (sum_rowSymbolCount_eq_symbolCount M) ℓ]
  exact Finset.single_le_sum (f := fun x : ι ↦ (rowSymbolCount M) x ℓ)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)

/-- Each column symbol count is bounded by the total symbol count. -/
theorem colSymbolCount_le_symbolCount [Fintype ι] [Fintype κ] (M : Matrix ι κ α) (j : κ) (ℓ : α) :
    (colSymbolCount M) j ℓ ≤ (symbolCount M) ℓ := by
  rw [← (sum_colSymbolCount_eq_symbolCount M) ℓ]
  exact Finset.single_le_sum (f := fun y : κ ↦ (colSymbolCount M) y ℓ)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)

/-- Row symbol count is bounded by the number of columns. -/
theorem rowSymbolCount_le_card [Fintype κ] (M : Matrix ι κ α) (i : ι) (ℓ : α) :
    (rowSymbolCount M) i ℓ ≤ Fintype.card κ := by
  classical
  rw [rowSymbolCount_def]
  exact Finset.card_filter_le (Finset.univ : Finset κ) (fun j : κ ↦ M i j = ℓ)

/-- Column symbol count is bounded by the number of rows. -/
theorem colSymbolCount_le_card [Fintype ι] (M : Matrix ι κ α) (j : κ) (ℓ : α) :
    (colSymbolCount M) j ℓ ≤ Fintype.card ι := by
  classical
  rw [colSymbolCount_def]
  exact Finset.card_filter_le (Finset.univ : Finset ι) (fun i : ι ↦ M i j = ℓ)

/-- `rowSymbolCount M` is invariant under row/column/symbol equivalences. -/
lemma rowSymbolCount_submatrix_equiv [Fintype κ] {ι' κ' β : Type*} [Fintype κ']
    (M : Matrix ι κ α) (eR : ι' ≃ ι) (eC : κ' ≃ κ) (eS : α ≃ β) (i' : ι') (ℓ : α) :
    (rowSymbolCount (of fun u v ↦ eS (M (eR u) (eC v)))) i' (eS ℓ) =
      (rowSymbolCount M) (eR i') ℓ := by
  classical
  rw [rowSymbolCount_def, rowSymbolCount_def]
  refine Finset.card_bij (fun j' _ ↦ eC j') (fun j' hj' ↦ ?_)
    (fun _ _ _ _ h ↦ eC.injective h) (fun j hj ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, of_apply, eS.apply_eq_iff_eq] at hj' ⊢
    exact hj'
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨eC.symm j, by simp [hj], eC.apply_symm_apply j⟩

/-- `colSymbolCount M` is invariant under row/column/symbol equivalences. -/
lemma colSymbolCount_submatrix_equiv [Fintype ι] {ι' κ' β : Type*} [Fintype ι']
    (M : Matrix ι κ α) (eR : ι' ≃ ι) (eC : κ' ≃ κ) (eS : α ≃ β) (j' : κ') (ℓ : α) :
    (colSymbolCount (of fun u v ↦ eS (M (eR u) (eC v)))) j' (eS ℓ) =
      (colSymbolCount M) (eC j') ℓ := by
  classical
  rw [colSymbolCount_def, colSymbolCount_def]
  refine Finset.card_bij (fun i' _ ↦ eR i') (fun i' hi' ↦ ?_)
    (fun _ _ _ _ h ↦ eR.injective h) (fun i hi ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, of_apply, eS.apply_eq_iff_eq] at hi' ⊢
    exact hi'
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact ⟨eR.symm i, by simp [hi], eR.apply_symm_apply i⟩

/-- `symbolCount M` is invariant under row/column/symbol equivalences. -/
lemma symbolCount_submatrix_equiv [Fintype ι] [Fintype κ] {ι' κ' β : Type*}
    [Fintype ι'] [Fintype κ'] (M : Matrix ι κ α) (eR : ι' ≃ ι) (eC : κ' ≃ κ)
    (eS : α ≃ β) (ℓ : α) :
    (symbolCount (of fun u v ↦ eS (M (eR u) (eC v)))) (eS ℓ) = (symbolCount M) ℓ := by
  classical
  rw [symbolCount_def, symbolCount_def]
  refine Finset.card_bij (fun p _ ↦ (eR p.1, eC p.2)) (fun p hp ↦ ?_)
    (fun _ _ _ _ h ↦ Prod.ext (eR.injective (Prod.mk.inj h).1)
      (eC.injective (Prod.mk.inj h).2))
    (fun q hq ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, of_apply, eS.apply_eq_iff_eq] at hp ⊢
    exact hp
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    exact ⟨(eR.symm q.1, eC.symm q.2), by simp [hq],
      Prod.ext (eR.apply_symm_apply q.1) (eC.apply_symm_apply q.2)⟩

end SymbolCounts

/-! ### 2. Symbol Budgets, Floor/Ceiling Arithmetic, and Equitable $\boldsymbol{\rho}$-Arrays -/

section RoundingAndBudgets

/-- For `m, n : ℕ`, `⌊(m : ℚ) / (n : ℚ)⌋` equals integer division `(m : ℤ) / (n : ℤ)`. -/
lemma floor_natCast_div_eq_ediv (m n : ℕ) :
    ⌊(m : ℚ) / (n : ℚ)⌋ = (m : ℤ) / (n : ℤ) :=
  Rat.floor_natCast_div_natCast m n

/-- For `m, n : ℕ` with `1 ≤ n`, `⌈(m : ℚ) / (n : ℚ)⌉` equals `((m : ℤ) + (n : ℤ) - 1) / (n : ℤ)`.
-/
lemma ceil_natCast_div_eq_ediv {m n : ℕ} (hn : 1 ≤ n) :
    ⌈(m : ℚ) / (n : ℚ)⌉ = ((m : ℤ) + (n : ℤ) - 1) / (n : ℤ) := by
  have hn0 : (n : ℤ) ≠ 0 := by omega
  have hnq : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
  have hrem : (m : ℤ) + (n : ℤ) - 1 =
      (n : ℤ) * (((m : ℤ) + (n : ℤ) - 1) / (n : ℤ)) + ((m : ℤ) + (n : ℤ) - 1) % (n : ℤ) :=
    (Int.mul_ediv_add_emod ((m : ℤ) + (n : ℤ) - 1) (n : ℤ)).symm
  have hmod_nonneg : 0 ≤ ((m : ℤ) + (n : ℤ) - 1) % (n : ℤ) := Int.emod_nonneg _ hn0
  have hmod_lt : ((m : ℤ) + (n : ℤ) - 1) % (n : ℤ) < (n : ℤ) :=
    Int.emod_lt_of_pos _ (by omega)
  rw [Int.ceil_eq_iff]
  refine ⟨?_, ?_⟩
  · have hmul_lt : (((m : ℤ) + (n : ℤ) - 1) / (n : ℤ) - 1) * (n : ℤ) < (m : ℤ) := by nlinarith
    have hq : (((((m : ℤ) + (n : ℤ) - 1) / (n : ℤ) : ℤ) : ℚ) - 1) * (n : ℚ) < (m : ℚ) := by
      exact_mod_cast hmul_lt
    exact (lt_div_iff₀ hnq).mpr hq
  · rw [div_le_iff₀ hnq]
    have hineq : (m : ℤ) ≤ (((m : ℤ) + (n : ℤ) - 1) / (n : ℤ)) * (n : ℤ) := by nlinarith
    exact_mod_cast hineq

/-- Divisibility `n ∣ m` characterizes equality of ceiling and floor of `(m : ℚ) / (n : ℚ)` when
`1 ≤ n`. -/
theorem dvd_iff_ceil_div_eq_floor_div {m n : ℕ} (hn : 1 ≤ n) :
    n ∣ m ↔ ⌈(m : ℚ) / (n : ℚ)⌉ = ⌊(m : ℚ) / (n : ℚ)⌋ := by
  have hnq : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
  constructor
  · rintro ⟨q, rfl⟩
    have heq : ((n * q : ℕ) : ℚ) / (n : ℚ) = (q : ℤ) := by
      push_cast; rw [mul_div_cancel_left₀ _ hnq.ne']
    rw [heq, Int.ceil_intCast, Int.floor_intCast]
  · intro h
    have hle := Int.le_ceil ((m : ℚ) / (n : ℚ))
    have hge := Int.floor_le ((m : ℚ) / (n : ℚ))
    rw [h] at hle
    have hmul : (m : ℚ) = (⌊(m : ℚ) / (n : ℚ)⌋ : ℚ) * (n : ℚ) :=
      (div_eq_iff hnq.ne').mp (le_antisymm hle hge)
    have hmulZ : (m : ℤ) = ⌊(m : ℚ) / (n : ℚ)⌋ * (n : ℤ) := by exact_mod_cast hmul
    exact Int.natCast_dvd_natCast.mp ⟨⌊(m : ℚ) / (n : ℚ)⌋, by linarith⟩

/-- Non-divisibility `¬ n ∣ m` characterizes `⌈(m : ℚ) / (n : ℚ)⌉ = ⌊(m : ℚ) / (n : ℚ)⌋ + 1`
when `1 ≤ n`. -/
theorem not_dvd_iff_ceil_div_eq_floor_div_add_one {m n : ℕ} (hn : 1 ≤ n) :
    ¬ n ∣ m ↔ ⌈(m : ℚ) / (n : ℚ)⌉ = ⌊(m : ℚ) / (n : ℚ)⌋ + 1 := by
  have hle : ⌊(m : ℚ) / (n : ℚ)⌋ ≤ ⌈(m : ℚ) / (n : ℚ)⌉ := Int.floor_le_ceil _
  have hle1 : ⌈(m : ℚ) / (n : ℚ)⌉ ≤ ⌊(m : ℚ) / (n : ℚ)⌋ + 1 := Int.ceil_le_floor_add_one _
  rw [dvd_iff_ceil_div_eq_floor_div hn]; omega

/-- When `n ∣ m`, `(n : ℤ) * ⌈(m : ℚ) / n⌉ = m`. -/
lemma mul_ceil_div_eq_of_dvd {m n : ℕ} (hn : 1 ≤ n) (h : n ∣ m) :
    (n : ℤ) * ⌈(m : ℚ) / (n : ℚ)⌉ = m := by
  rw [(dvd_iff_ceil_div_eq_floor_div hn).mp h, floor_natCast_div_eq_ediv]
  exact Int.mul_ediv_cancel' (Int.natCast_dvd_natCast.mpr h)

/-- When `n ∣ m`, `(n : ℤ) * ⌊(m : ℚ) / n⌋ = m`. -/
lemma mul_floor_div_eq_of_dvd {m n : ℕ} (h : n ∣ m) :
    (n : ℤ) * ⌊(m : ℚ) / (n : ℚ)⌋ = m := by
  rw [floor_natCast_div_eq_ediv]
  exact Int.mul_ediv_cancel' (Int.natCast_dvd_natCast.mpr h)

/-- For `1 ≤ n`, `(m : ℤ) ≤ n * ⌈(m : ℚ) / n⌉`. -/
lemma le_mul_ceil_div (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (m : ℤ) ≤ (n : ℤ) * ⌈(m : ℚ) / (n : ℚ)⌉ := by
  have hnq : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
  exact_mod_cast (by rw [mul_comm, ← div_le_iff₀ hnq]; exact Int.le_ceil _ :
    (m : ℚ) ≤ (n : ℚ) * (⌈(m : ℚ) / (n : ℚ)⌉ : ℚ))

/-- For `1 ≤ n`, `(n : ℤ) * ⌊(m : ℚ) / n⌋ ≤ m`. -/
lemma mul_floor_div_le (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (n : ℤ) * ⌊(m : ℚ) / (n : ℚ)⌋ ≤ (m : ℤ) := by
  have hnq : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
  exact_mod_cast (by rw [mul_comm, ← le_div_iff₀ hnq]; exact Int.floor_le _ :
    (n : ℚ) * (⌊(m : ℚ) / (n : ℚ)⌋ : ℚ) ≤ (m : ℚ))

/-- A `k`-tuple `ρ : Fin k → ℕ` is a valid symbol budget for order `n` if every symbol has budget
at least `1` and `∑ ℓ, ρ ℓ = n ^ 2`. -/
def IsSymbolBudget (n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) : Prop :=
  (∀ ℓ : Fin k, 1 ≤ ρ ℓ) ∧ ∑ ℓ : Fin k, ρ ℓ = n ^ 2

/-- Characterization of `IsSymbolBudget`. -/
@[simp, grind =]
lemma isSymbolBudget_iff (n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) :
    IsSymbolBudget n ρ ↔ (∀ ℓ : Fin k, 1 ≤ ρ ℓ) ∧ ∑ ℓ : Fin k, ρ ℓ = n ^ 2 :=
  Iff.rfl

/-- Every component of a symbol budget satisfies `ρ ℓ ≤ n ^ 2`. -/
theorem IsSymbolBudget.le_sq {n k : ℕ} {ρ : Fin k → ℕ} (hρ : IsSymbolBudget n ρ) (ℓ : Fin k) :
    ρ ℓ ≤ n ^ 2 := by
  rw [← hρ.2]; exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ ℓ)

/-- Every symbol budget satisfies `k ≤ n ^ 2`. -/
theorem IsSymbolBudget.card_le_sq {n k : ℕ} {ρ : Fin k → ℕ} (hρ : IsSymbolBudget n ρ) :
    k ≤ n ^ 2 := by
  calc
    k = ∑ _ℓ : Fin k, 1 := by simp
    _ ≤ ∑ ℓ : Fin k, ρ ℓ := Finset.sum_le_sum fun ℓ _ ↦ hρ.1 ℓ
    _ = n ^ 2 := hρ.2

/-- When `1 ≤ n`, any symbol budget has at least one symbol (`1 ≤ k`). -/
theorem IsSymbolBudget.one_le_card {n k : ℕ} {ρ : Fin k → ℕ} (hn : 1 ≤ n)
    (hρ : IsSymbolBudget n ρ) : 1 ≤ k := by
  by_contra hk; have hk0 : k = 0 := by omega
  subst hk0; have hsum := hρ.2
  simp only [Finset.univ_eq_empty, Finset.sum_empty] at hsum; nlinarith

/-- For a symbol budget `ρ` with `1 ≤ n`, the sum of row ceilings `∑ ℓ, ⌈(ρ ℓ : ℚ) / n⌉` is at
least `n`. -/
theorem IsSymbolBudget.le_sum_ceil_div {n k : ℕ} {ρ : Fin k → ℕ} (hn : 1 ≤ n)
    (hρ : IsSymbolBudget n ρ) :
    (n : ℤ) ≤ ∑ ℓ : Fin k, ⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ := by
  have hnq : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
  have hsumQ : (n : ℚ) ≤ ∑ ℓ : Fin k, (⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ : ℚ) := by
    calc
      (n : ℚ) = (n ^ 2 : ℚ) / (n : ℚ) := by rw [sq, mul_div_cancel_right₀ _ hnq.ne']
      _ = (∑ ℓ : Fin k, (ρ ℓ : ℚ)) / (n : ℚ) := by congr 1; exact_mod_cast hρ.2.symm
      _ = ∑ ℓ : Fin k, (ρ ℓ : ℚ) / (n : ℚ) := Finset.sum_div Finset.univ (fun ℓ ↦ (ρ ℓ : ℚ)) _
      _ ≤ ∑ ℓ : Fin k, (⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ : ℚ) := Finset.sum_le_sum fun ℓ _ ↦ Int.le_ceil _
  exact_mod_cast hsumQ

/-- For a symbol budget `ρ` with `1 ≤ n`, the sum of row floors `∑ ℓ, ⌊(ρ ℓ : ℚ) / n⌋` is at
most `n`. -/
theorem IsSymbolBudget.sum_floor_div_le {n k : ℕ} {ρ : Fin k → ℕ} (hn : 1 ≤ n)
    (hρ : IsSymbolBudget n ρ) :
    ∑ ℓ : Fin k, ⌊(ρ ℓ : ℚ) / (n : ℚ)⌋ ≤ (n : ℤ) := by
  have hnq : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
  have hsumQ : ∑ ℓ : Fin k, (⌊(ρ ℓ : ℚ) / (n : ℚ)⌋ : ℚ) ≤ (n : ℚ) := by
    calc
      ∑ ℓ : Fin k, (⌊(ρ ℓ : ℚ) / (n : ℚ)⌋ : ℚ)
          ≤ ∑ ℓ : Fin k, (ρ ℓ : ℚ) / (n : ℚ) := Finset.sum_le_sum fun ℓ _ ↦ Int.floor_le _
      _ = (∑ ℓ : Fin k, (ρ ℓ : ℚ)) / (n : ℚ) :=
        (Finset.sum_div Finset.univ (fun ℓ ↦ (ρ ℓ : ℚ)) _).symm
      _ = (n ^ 2 : ℚ) / (n : ℚ) := by congr 1; exact_mod_cast hρ.2
      _ = (n : ℚ) := by rw [sq, mul_div_cancel_right₀ _ hnq.ne']
  exact_mod_cast hsumQ

/-- A `k`-tuple `d : Fin k → ℕ` is a valid diagonal tail for extending an `r × r` array to an
`n × n` array when `∑ ℓ, d ℓ ≤ n - r` (with `r ≤ n` explicit in downstream lemmas). -/
def IsDiagonalTail (n r : ℕ) {k : ℕ} (d : Fin k → ℕ) : Prop :=
  ∑ ℓ : Fin k, d ℓ ≤ n - r

/-- Characterization of `IsDiagonalTail`. -/
@[simp, grind =]
lemma isDiagonalTail_iff (n r : ℕ) {k : ℕ} (d : Fin k → ℕ) :
    IsDiagonalTail n r d ↔ ∑ ℓ : Fin k, d ℓ ≤ n - r := Iff.rfl

/-- An `r × r` array `M` over `Fin k` is an equitable `ρ`-Latin rectangle of order `n` when each
symbol `ℓ` occurs at most `ρ ℓ` times in `M` and at most `⌈(ρ ℓ : ℚ) / n⌉` times in every row
and every column. -/
def IsEquitableRhoLatinRect (n : ℕ) {r k : ℕ} (ρ : Fin k → ℕ)
    (M : Matrix (Fin r) (Fin r) (Fin k)) : Prop :=
  (∀ ℓ : Fin k, (symbolCount M) ℓ ≤ ρ ℓ) ∧
    (∀ (i : Fin r) (ℓ : Fin k), ((rowSymbolCount M) i ℓ : ℤ) ≤ ⌈(ρ ℓ : ℚ) / (n : ℚ)⌉) ∧
    ∀ (j : Fin r) (ℓ : Fin k), ((colSymbolCount M) j ℓ : ℤ) ≤ ⌈(ρ ℓ : ℚ) / (n : ℚ)⌉

/-- Characterization of `IsEquitableRhoLatinRect`. -/
@[simp, grind =]
lemma isEquitableRhoLatinRect_iff (n : ℕ) {r k : ℕ} (ρ : Fin k → ℕ)
    (M : Matrix (Fin r) (Fin r) (Fin k)) :
    (IsEquitableRhoLatinRect n ρ M) ↔
      (∀ ℓ : Fin k, (symbolCount M) ℓ ≤ ρ ℓ) ∧
        (∀ (i : Fin r) (ℓ : Fin k), ((rowSymbolCount M) i ℓ : ℤ) ≤ ⌈(ρ ℓ : ℚ) / (n : ℚ)⌉) ∧
        ∀ (j : Fin r) (ℓ : Fin k), ((colSymbolCount M) j ℓ : ℤ) ≤ ⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ :=
  Iff.rfl

/-- An `n × n` array `N` over `Fin k` is an equitable `ρ`-Latin square when each symbol `ℓ` occurs
exactly `ρ ℓ` times in `N`, and its count in every row and every column lies in
`[⌊(ρ ℓ : ℚ) / n⌋, ⌈(ρ ℓ : ℚ) / n⌉]`. -/
def IsEquitableRhoLatinSquare {n k : ℕ} (ρ : Fin k → ℕ)
    (N : Matrix (Fin n) (Fin n) (Fin k)) : Prop :=
  (∀ ℓ : Fin k, (symbolCount N) ℓ = ρ ℓ) ∧
    (∀ (i : Fin n) (ℓ : Fin k),
      ⌊(ρ ℓ : ℚ) / (n : ℚ)⌋ ≤ ((rowSymbolCount N) i ℓ : ℤ) ∧
        ((rowSymbolCount N) i ℓ : ℤ) ≤ ⌈(ρ ℓ : ℚ) / (n : ℚ)⌉) ∧
    ∀ (j : Fin n) (ℓ : Fin k),
      ⌊(ρ ℓ : ℚ) / (n : ℚ)⌋ ≤ ((colSymbolCount N) j ℓ : ℤ) ∧
        ((colSymbolCount N) j ℓ : ℤ) ≤ ⌈(ρ ℓ : ℚ) / (n : ℚ)⌉

/-- Characterization of `IsEquitableRhoLatinSquare`. -/
@[simp, grind =]
lemma isEquitableRhoLatinSquare_iff {n k : ℕ} (ρ : Fin k → ℕ)
    (N : Matrix (Fin n) (Fin n) (Fin k)) :
    (IsEquitableRhoLatinSquare ρ N) ↔
      (∀ ℓ : Fin k, (symbolCount N) ℓ = ρ ℓ) ∧
        (∀ (i : Fin n) (ℓ : Fin k),
          ⌊(ρ ℓ : ℚ) / (n : ℚ)⌋ ≤ ((rowSymbolCount N) i ℓ : ℤ) ∧
            ((rowSymbolCount N) i ℓ : ℤ) ≤ ⌈(ρ ℓ : ℚ) / (n : ℚ)⌉) ∧
        ∀ (j : Fin n) (ℓ : Fin k),
          ⌊(ρ ℓ : ℚ) / (n : ℚ)⌋ ≤ ((colSymbolCount N) j ℓ : ℤ) ∧
            ((colSymbolCount N) j ℓ : ℤ) ≤ ⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ :=
  Iff.rfl

/-- Every equitable `ρ`-Latin square of order `n` is an equitable `ρ`-Latin rectangle of order
`n`. -/
theorem IsEquitableRhoLatinSquare.isEquitableRhoLatinRect {n k : ℕ} {ρ : Fin k → ℕ}
    {N : Matrix (Fin n) (Fin n) (Fin k)} (hN : (IsEquitableRhoLatinSquare ρ N)) :
    (IsEquitableRhoLatinRect n ρ N) :=
  ⟨fun ℓ ↦ (hN.1 ℓ).le, fun i ℓ ↦ (hN.2.1 i ℓ).2, fun j ℓ ↦ (hN.2.2 j ℓ).2⟩

/-- An `r × r` `ρ`-Latin rectangle of order `n`: an equitable `ρ`-Latin rectangle with
`ρ ℓ ≤ n` for all `ℓ`. -/
def IsRhoLatinRect (n : ℕ) {r k : ℕ} (ρ : Fin k → ℕ)
    (M : Matrix (Fin r) (Fin r) (Fin k)) : Prop :=
  (∀ ℓ : Fin k, ρ ℓ ≤ n) ∧ (IsEquitableRhoLatinRect n ρ M)

/-- Characterization of `IsRhoLatinRect`. -/
@[simp, grind =]
lemma isRhoLatinRect_iff (n : ℕ) {r k : ℕ} (ρ : Fin k → ℕ)
    (M : Matrix (Fin r) (Fin r) (Fin k)) :
    (IsRhoLatinRect n ρ M) ↔ (∀ ℓ : Fin k, ρ ℓ ≤ n) ∧ (IsEquitableRhoLatinRect n ρ M) := Iff.rfl

/-- An `n × n` `ρ`-Latin square: an equitable `ρ`-Latin square with `ρ ℓ ≤ n` for all `ℓ`. -/
def IsRhoLatinSquare {n k : ℕ} (ρ : Fin k → ℕ)
    (N : Matrix (Fin n) (Fin n) (Fin k)) : Prop :=
  (∀ ℓ : Fin k, ρ ℓ ≤ n) ∧ (IsEquitableRhoLatinSquare ρ N)

/-- Characterization of `IsRhoLatinSquare`. -/
@[simp, grind =]
lemma isRhoLatinSquare_iff {n k : ℕ} (ρ : Fin k → ℕ)
    (N : Matrix (Fin n) (Fin n) (Fin k)) :
    (IsRhoLatinSquare ρ N) ↔ (∀ ℓ : Fin k, ρ ℓ ≤ n) ∧ (IsEquitableRhoLatinSquare ρ N) := Iff.rfl

/-- For `1 ≤ n` and `r ≤ n`, an `r × r` array `M` over `Fin n` is an equitable `(n, ..., n)`-Latin
rectangle of order `n` iff `M` is an `IsLatinRectangle`. -/
theorem isEquitableRhoLatinRect_const_iff_isLatinRectangle {n r : ℕ} (hn : 1 ≤ n) (hr : r ≤ n)
    (M : Matrix (Fin r) (Fin r) (Fin n)) :
    (IsEquitableRhoLatinRect n (fun _ : Fin n ↦ n) M) ↔ IsLatinRectangle M := by
  have hnq : (n : ℚ) / (n : ℚ) = 1 := div_self (by exact_mod_cast (show n ≠ 0 by omega))
  have hceil : ⌈(n : ℚ) / (n : ℚ)⌉ = 1 := by rw [hnq, Int.ceil_one]
  rw [isEquitableRhoLatinRect_iff]
  change ((∀ ℓ : Fin n, (symbolCount M) ℓ ≤ n) ∧
    (∀ (i : Fin r) (ℓ : Fin n), ((rowSymbolCount M) i ℓ : ℤ) ≤ ⌈(n : ℚ) / (n : ℚ)⌉) ∧
    ∀ (j : Fin r) (ℓ : Fin n), ((colSymbolCount M) j ℓ : ℤ) ≤ ⌈(n : ℚ) / (n : ℚ)⌉) ↔
      (∀ i : Fin r, Function.Injective (M i)) ∧ ∀ j : Fin r, Function.Injective (fun i ↦ M i j)
  simp only [hceil]
  constructor
  · rintro ⟨_, hrow, hcol⟩
    refine ⟨fun i j₁ j₂ hij ↦ ?_, fun j i₁ i₂ hij ↦ ?_⟩
    · have hle : (rowSymbolCount M) i (M i j₁) ≤ 1 := by exact_mod_cast hrow i (M i j₁)
      classical rw [rowSymbolCount_def, Finset.card_le_one] at hle
      exact hle j₁ (by simp) j₂ (by simp [hij])
    · have hle : (colSymbolCount M) j (M i₁ j) ≤ 1 := by exact_mod_cast hcol j (M i₁ j)
      classical rw [colSymbolCount_def, Finset.card_le_one] at hle
      exact hle i₁ (by simp) i₂ (by simp [hij])
  · rintro ⟨hrow, hcol⟩
    refine ⟨fun ℓ ↦ ?_, fun i ℓ ↦ ?_, fun j ℓ ↦ ?_⟩
    · calc
        (symbolCount M) ℓ = ∑ i : Fin r, (rowSymbolCount M) i ℓ :=
          ((sum_rowSymbolCount_eq_symbolCount M) ℓ).symm
        _ ≤ ∑ _i : Fin r, 1 := Finset.sum_le_sum fun i _ ↦ by
          classical rw [rowSymbolCount_def, Finset.card_le_one]
          intro j₁ hj₁ j₂ hj₂
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
          exact hrow i (hj₁.trans hj₂.symm)
        _ = r := by simp
        _ ≤ n := hr
    · have hle : (rowSymbolCount M) i ℓ ≤ 1 := by
        classical rw [rowSymbolCount_def, Finset.card_le_one]
        intro j₁ hj₁ j₂ hj₂
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
        exact hrow i (hj₁.trans hj₂.symm)
      exact_mod_cast hle
    · have hle : (colSymbolCount M) j ℓ ≤ 1 := by
        classical rw [colSymbolCount_def, Finset.card_le_one]
        intro i₁ hi₁ i₂ hi₂
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
        exact hcol j (hi₁.trans hi₂.symm)
      exact_mod_cast hle

/-- For `1 ≤ n`, an `n × n` array `N` over `Fin n` is an equitable `(n, ..., n)`-Latin square
iff `N` is an `IsLatinSquare`. -/
theorem isEquitableRhoLatinSquare_const_iff_isLatinSquare {n : ℕ} (hn : 1 ≤ n)
    (N : Matrix (Fin n) (Fin n) (Fin n)) :
    (IsEquitableRhoLatinSquare (fun _ : Fin n ↦ n) N) ↔ IsLatinSquare N := by
  have hnq : (n : ℚ) / (n : ℚ) = 1 := div_self (by exact_mod_cast (show n ≠ 0 by omega))
  have hfl : ⌊(n : ℚ) / (n : ℚ)⌋ = 1 := by rw [hnq, Int.floor_one]
  have hcl : ⌈(n : ℚ) / (n : ℚ)⌉ = 1 := by rw [hnq, Int.ceil_one]
  rw [isEquitableRhoLatinSquare_iff]
  change ((∀ ℓ : Fin n, (symbolCount N) ℓ = n) ∧
    (∀ (i ℓ : Fin n),
      ⌊(n : ℚ) / (n : ℚ)⌋ ≤ ((rowSymbolCount N) i ℓ : ℤ) ∧
        ((rowSymbolCount N) i ℓ : ℤ) ≤ ⌈(n : ℚ) / (n : ℚ)⌉) ∧
    ∀ (j ℓ : Fin n),
      ⌊(n : ℚ) / (n : ℚ)⌋ ≤ ((colSymbolCount N) j ℓ : ℤ) ∧
        ((colSymbolCount N) j ℓ : ℤ) ≤ ⌈(n : ℚ) / (n : ℚ)⌉) ↔
      (∀ i : Fin n, Function.Bijective (N i)) ∧ ∀ j : Fin n, Function.Bijective (fun i ↦ N i j)
  simp only [hfl, hcl]
  constructor
  · rintro ⟨_, hrow, hcol⟩
    have hrect : (IsEquitableRhoLatinRect n (fun _ : Fin n ↦ n) N) := by
      rw [isEquitableRhoLatinRect_iff]; simp only [hcl]
      refine ⟨fun ℓ ↦ ?_, fun i ℓ ↦ (hrow i ℓ).2, fun j ℓ ↦ (hcol j ℓ).2⟩
      have hsum : (symbolCount N) ℓ = ∑ _i : Fin n, 1 := by
        rw [← (sum_rowSymbolCount_eq_symbolCount N) ℓ]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have := (hrow i ℓ).1; have := (hrow i ℓ).2; omega
      rw [hsum]; simp
    exact LatinSquare.isLatinSquare_iff_isLatinRectangle.mpr
      ((isEquitableRhoLatinRect_const_iff_isLatinRectangle hn le_rfl N).mp hrect)
  · intro hLS
    have hrect : (IsEquitableRhoLatinRect n (fun _ : Fin n ↦ n) N) :=
      (isEquitableRhoLatinRect_const_iff_isLatinRectangle hn le_rfl N).mpr
        (LatinSquare.isLatinSquare_iff_isLatinRectangle.mp (isLatinSquare_iff.mpr hLS))
    rw [isEquitableRhoLatinRect_iff] at hrect; simp only [hcl] at hrect
    refine ⟨fun ℓ ↦ ?_, fun i ℓ ↦ ⟨?_, hrect.2.1 i ℓ⟩, fun j ℓ ↦ ⟨?_, hrect.2.2 j ℓ⟩⟩
    · calc
        (symbolCount N) ℓ = ∑ i : Fin n, (rowSymbolCount N) i ℓ :=
          ((sum_rowSymbolCount_eq_symbolCount N) ℓ).symm
        _ = ∑ _i : Fin n, 1 := Finset.sum_congr rfl fun i _ ↦ by
          classical rw [rowSymbolCount_def, Finset.card_eq_one]
          obtain ⟨j, hj⟩ := (hLS.1 i).surjective ℓ
          refine ⟨j, Finset.ext fun j' ↦ ?_⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun h ↦ (hLS.1 i).injective (h.trans hj.symm), fun h ↦ h ▸ hj⟩
        _ = n := by simp
    · classical obtain ⟨j, hj⟩ := (hLS.1 i).surjective ℓ
      exact_mod_cast (by rw [rowSymbolCount_def, Finset.one_le_card]; exact ⟨j, by simp [hj]⟩ :
        1 ≤ (rowSymbolCount N) i ℓ)
    · classical obtain ⟨i, hi⟩ := (hLS.2 j).surjective ℓ
      exact_mod_cast (by rw [colSymbolCount_def, Finset.one_le_card]; exact ⟨i, by simp [hi]⟩ :
        1 ≤ (colSymbolCount N) j ℓ)

/-- In an equitable `ρ`-Latin square of order `n`, the symbol budgets automatically sum to `n ^ 2`.
-/
theorem IsEquitableRhoLatinSquare.sum_eq_sq {n k : ℕ} {ρ : Fin k → ℕ}
    {N : Matrix (Fin n) (Fin n) (Fin k)} (hN : (IsEquitableRhoLatinSquare ρ N)) :
    ∑ ℓ : Fin k, ρ ℓ = n ^ 2 := by
  simp_rw [← hN.1]; exact (sum_symbolCount_eq_sq N)

/-- Viewing an `r × r` Latin rectangle `M` (`r ≤ n`) as an `n × n` `Option`-valued matrix supported
on the top-left `r × r` corner produces a partial Latin square. -/
theorem isPartialLatinSquare_topLeft_of_isLatinRectangle {r n : ℕ} (_hr : r ≤ n)
    {M : Matrix (Fin r) (Fin r) (Fin n)} (hM : IsLatinRectangle M) :
    IsPartialLatinSquare (of fun i j : Fin n ↦
      if h : i.1 < r ∧ j.1 < r then some (M ⟨i.1, h.1⟩ ⟨j.1, h.2⟩) else none) := by
  refine ⟨fun i j₁ j₂ s h₁ h₂ ↦ ?_, fun j i₁ i₂ s h₁ h₂ ↦ ?_⟩
  · simp only [of_apply] at h₁ h₂; split_ifs at h₁ h₂ with h₁' h₂'
    have hcol : (⟨j₁.1, h₁'.2⟩ : Fin r) = ⟨j₂.1, h₂'.2⟩ :=
      hM.1 ⟨i.1, h₁'.1⟩ ((Option.some.inj h₁).trans (Option.some.inj h₂).symm)
    exact Fin.ext (congrArg (fun x : Fin r ↦ x.1) hcol)
  · simp only [of_apply] at h₁ h₂; split_ifs at h₁ h₂ with h₁' h₂'
    have hrow : (⟨i₁.1, h₁'.1⟩ : Fin r) = ⟨i₂.1, h₂'.1⟩ :=
      hM.2 ⟨j.1, h₁'.2⟩ ((Option.some.inj h₁).trans (Option.some.inj h₂).symm)
    exact Fin.ext (congrArg (fun x : Fin r ↦ x.1) hrow)
end RoundingAndBudgets

/-! ### 3. External Symmetry, Symmetry Off `M`, Top-Left Extension, and Diagonal Tails -/

section SymmetryAndDiagonalTail

/-- An `r × r` array `M` is *externally symmetric* when every symbol `ℓ` occurs the same number of
times in row `i` as in column `i`, for all `i : Fin r`. -/
def IsExternallySymmetric {r : ℕ} {α : Type*} (M : Matrix (Fin r) (Fin r) α) : Prop :=
  ∀ (i : Fin r) (ℓ : α), (rowSymbolCount M) i ℓ = (colSymbolCount M) i ℓ

/-- Characterization of `IsExternallySymmetric`. -/
@[simp, grind =]
lemma isExternallySymmetric_iff {r : ℕ} {α : Type*} (M : Matrix (Fin r) (Fin r) α) :
    (IsExternallySymmetric M) ↔ ∀ (i : Fin r) (ℓ : α), (rowSymbolCount M) i ℓ = (colSymbolCount M) i
      ℓ :=
  Iff.rfl

/-- Every symmetric matrix is externally symmetric. -/
theorem IsSymm.isExternallySymmetric {r : ℕ} {α : Type*} {M : Matrix (Fin r) (Fin r) α}
    (hM : M.IsSymm) : (IsExternallySymmetric M) := by
  intro i ℓ; rw [← (rowSymbolCount_transpose M) i ℓ, hM.eq]

/-- External symmetry does not imply symmetry: the `3 × 3` cyclic Latin square `fun i j ↦ i - j`
on `Fin 3` is externally symmetric (every symbol occurs once in every row and column) but not
symmetric. -/
theorem exists_isExternallySymmetric_not_isSymm :
    ∃ M : Matrix (Fin 3) (Fin 3) (Fin 3), (IsExternallySymmetric M) ∧ ¬ M.IsSymm := by
  refine ⟨of (fun i j : Fin 3 ↦ i - j), fun i ℓ ↦ ?_, fun h ↦ ?_⟩
  · have hrow : (rowSymbolCount (of (fun i j : Fin 3 ↦ i - j))) i ℓ = 1 := by
      rw [rowSymbolCount_def, Finset.card_eq_one]
      refine ⟨i - ℓ, Finset.ext fun j ↦ ?_⟩
      rw [Finset.mem_filter, Finset.mem_singleton]
      simp only [Finset.mem_univ, true_and, of_apply]
      exact ⟨fun hj ↦ by rw [← hj, sub_sub_cancel], fun hj ↦ by rw [hj, sub_sub_cancel]⟩
    have hcol : (colSymbolCount (of (fun i j : Fin 3 ↦ i - j))) i ℓ = 1 := by
      rw [colSymbolCount_def, Finset.card_eq_one]
      refine ⟨ℓ + i, Finset.ext fun r ↦ ?_⟩
      rw [Finset.mem_filter, Finset.mem_singleton]
      simp only [Finset.mem_univ, true_and, of_apply]
      exact ⟨fun hr ↦ by rw [← hr, sub_add_cancel], fun hr ↦ by rw [hr, add_sub_cancel_right]⟩
    rw [hrow, hcol]
  · have h01 := h.apply 0 1; revert h01; decide

/-- An `n × n` matrix `N` extends the `r × r` matrix `M` in the top-left `r × r` corner
(`r ≤ n`) when `N (Fin.castLE hr i) (Fin.castLE hr j) = M i j` for all `i j : Fin r`. -/
def ExtendsTopLeft {r n : ℕ} {α : Type*} (hr : r ≤ n) (M : Matrix (Fin r) (Fin r) α)
    (N : Matrix (Fin n) (Fin n) α) : Prop :=
  ∀ i j : Fin r, N (Fin.castLE hr i) (Fin.castLE hr j) = M i j

/-- Characterization of `ExtendsTopLeft`. -/
@[simp, grind =]
lemma extendsTopLeft_iff {r n : ℕ} {α : Type*} (hr : r ≤ n) (M : Matrix (Fin r) (Fin r) α)
    (N : Matrix (Fin n) (Fin n) α) :
    ExtendsTopLeft hr M N ↔ ∀ i j : Fin r, N (Fin.castLE hr i) (Fin.castLE hr j) = M i j :=
  Iff.rfl

/-- An `n × n` matrix `N` is *symmetric off `M`* (the top-left `r × r` subarray) when
`N i j = N j i` for all cells `(i, j)` with `r ≤ i.1 ∨ r ≤ j.1`. -/
def IsSymmetricOff (r : ℕ) {n : ℕ} {α : Type*} (N : Matrix (Fin n) (Fin n) α) : Prop :=
  ∀ i j : Fin n, (r ≤ i.1 ∨ r ≤ j.1) → N i j = N j i

/-- Characterization of `IsSymmetricOff`. -/
@[simp, grind =]
lemma isSymmetricOff_iff (r : ℕ) {n : ℕ} {α : Type*} (N : Matrix (Fin n) (Fin n) α) :
    (IsSymmetricOff r N) ↔ ∀ i j : Fin n, (r ≤ i.1 ∨ r ≤ j.1) → N i j = N j i := Iff.rfl

/-- Block-matrix characterization of `IsSymmetricOff r`: writing `N` as `[M, A; B, C]` with
`A : Matrix (Fin r) (Fin (n - r)) α`, `B : Matrix (Fin (n - r)) (Fin r) α`, and
`C : Matrix (Fin (n - r)) (Fin (n - r)) α`, `IsSymmetricOff r N` holds iff `B = Aᵀ` and
`C.IsSymm`. -/
theorem isSymmetricOff_iff_blocks {r n : ℕ} {α : Type*} (hr : r ≤ n)
    (N : Matrix (Fin n) (Fin n) α) :
    let A : Matrix (Fin r) (Fin (n - r)) α :=
      of fun i j ↦ N (Fin.castLE hr i) ⟨r + j.1, by omega⟩
    let B : Matrix (Fin (n - r)) (Fin r) α :=
      of fun i j ↦ N ⟨r + i.1, by omega⟩ (Fin.castLE hr j)
    let C : Matrix (Fin (n - r)) (Fin (n - r)) α :=
      of fun i j ↦ N ⟨r + i.1, by omega⟩ ⟨r + j.1, by omega⟩
    (IsSymmetricOff r N) ↔ B = Aᵀ ∧ C.IsSymm := by
  intro A B C
  rw [IsSymm.ext_iff]
  constructor
  · intro h
    refine ⟨Matrix.ext fun i j ↦ h ⟨r + i.1, by omega⟩ (Fin.castLE hr j)
        (Or.inl (Nat.le_add_right r i.1)),
      fun i j ↦ h ⟨r + j.1, by omega⟩ ⟨r + i.1, by omega⟩ (Or.inl (Nat.le_add_right r j.1))⟩
  · rintro ⟨hBA, hCC⟩ i j hij
    have hBA' : ∀ (i : Fin (n - r)) (j : Fin r), B i j = Aᵀ i j :=
      fun i j ↦ congrFun (congrFun hBA i) j
    rcases hij with hi | hj
    · by_cases hj' : r ≤ j.1
      · have hi_eq : (⟨r + (i.1 - r), by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
        have hj_eq : (⟨r + (j.1 - r), by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
        simpa [C, hi_eq, hj_eq] using (hCC ⟨i.1 - r, by omega⟩ ⟨j.1 - r, by omega⟩).symm
      · have hlt : j.1 < r := Nat.lt_of_not_ge hj'
        have hi_eq : (⟨r + (i.1 - r), by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
        have hj_eq : Fin.castLE hr ⟨j.1, hlt⟩ = j := Fin.ext rfl
        simpa [A, B, hi_eq, hj_eq] using hBA' ⟨i.1 - r, by omega⟩ ⟨j.1, hlt⟩
    · by_cases hi' : r ≤ i.1
      · have hi_eq : (⟨r + (i.1 - r), by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
        have hj_eq : (⟨r + (j.1 - r), by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
        simpa [C, hi_eq, hj_eq] using (hCC ⟨i.1 - r, by omega⟩ ⟨j.1 - r, by omega⟩).symm
      · have hlt : i.1 < r := Nat.lt_of_not_ge hi'
        have hj_eq : (⟨r + (j.1 - r), by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
        have hi_eq : Fin.castLE hr ⟨i.1, hlt⟩ = i := Fin.ext rfl
        simpa [A, B, hj_eq, hi_eq] using (hBA' ⟨j.1 - r, by omega⟩ ⟨i.1, hlt⟩).symm

/-- A matrix is symmetric off the empty `0 × 0` rectangle iff it is symmetric. -/
theorem isSymmetricOff_zero_iff_isSymm {n : ℕ} {α : Type*} (N : Matrix (Fin n) (Fin n) α) :
    (IsSymmetricOff 0 N) ↔ N.IsSymm := by
  rw [isSymmetricOff_iff, IsSymm.ext_iff]
  exact ⟨fun h i j ↦ (h i j (Or.inl (Nat.zero_le _))).symm, fun h i j _ ↦ (h i j).symm⟩

/-- If `M` is symmetric, `N` extends `M` in the top-left `r × r` corner, and `N` is symmetric
off `M`, then `N` is symmetric. -/
theorem IsSymm.isSymm_of_extendsTopLeft_isSymmetricOff {r n : ℕ} {α : Type*} {hr : r ≤ n}
    {M : Matrix (Fin r) (Fin r) α} {N : Matrix (Fin n) (Fin n) α}
    (hM : M.IsSymm) (hext : ExtendsTopLeft hr M N) (hoff : (IsSymmetricOff r N)) :
    N.IsSymm := by
  rw [IsSymm.ext_iff]; intro i j
  by_cases hi : r ≤ i.1
  · exact (hoff i j (Or.inl hi)).symm
  · by_cases hj : r ≤ j.1
    · exact (hoff i j (Or.inr hj)).symm
    · have hi' : i.1 < r := Nat.lt_of_not_ge hi
      have hj' : j.1 < r := Nat.lt_of_not_ge hj
      have hi_eq : Fin.castLE hr ⟨i.1, hi'⟩ = i := Fin.ext rfl
      have hj_eq : Fin.castLE hr ⟨j.1, hj'⟩ = j := Fin.ext rfl
      rw [← hi_eq, ← hj_eq, hext ⟨j.1, hj'⟩ ⟨i.1, hi'⟩, hext ⟨i.1, hi'⟩ ⟨j.1, hj'⟩,
        hM.apply ⟨i.1, hi'⟩ ⟨j.1, hj'⟩]

/-- If `M` is externally symmetric, `N` extends `M` in the top-left `r × r` corner, and `N` is
symmetric off `M`, then `N` is externally symmetric. -/
theorem IsExternallySymmetric.isExternallySymmetric_of_extendsTopLeft_isSymmetricOff
    {r n : ℕ} {α : Type*} {hr : r ≤ n} {M : Matrix (Fin r) (Fin r) α}
    {N : Matrix (Fin n) (Fin n) α} (hM : (IsExternallySymmetric M))
    (hext : ExtendsTopLeft hr M N) (hoff : (IsSymmetricOff r N)) :
    (IsExternallySymmetric N) := by
  classical
  intro i ℓ
  by_cases hi : r ≤ i.1
  · rw [rowSymbolCount_def, colSymbolCount_def]; congr 1; ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hoff i j (Or.inl hi)]
  · have hi' : i.1 < r := Nat.lt_of_not_ge hi
    let i₀ : Fin r := ⟨i.1, hi'⟩
    have hi_eq : Fin.castLE hr i₀ = i := Fin.ext rfl
    let A := Finset.univ.filter fun j : Fin n ↦ N i j = ℓ
    let B := Finset.univ.filter fun j : Fin n ↦ N j i = ℓ
    let A₁ := A.filter fun j : Fin n ↦ j.1 < r
    let A₂ := A.filter fun j : Fin n ↦ ¬ j.1 < r
    let B₁ := B.filter fun j : Fin n ↦ j.1 < r
    let B₂ := B.filter fun j : Fin n ↦ ¬ j.1 < r
    have hA_split : A.card = A₁.card + A₂.card :=
      (Finset.card_filter_add_card_filter_not (s := A) (p := fun j : Fin n ↦ j.1 < r)).symm
    have hB_split : B.card = B₁.card + B₂.card :=
      (Finset.card_filter_add_card_filter_not (s := B) (p := fun j : Fin n ↦ j.1 < r)).symm
    have hA₁_eq : A₁.card = (rowSymbolCount M) i₀ ℓ := by
      rw [rowSymbolCount_def]
      refine Finset.card_bij (fun j hj ↦ (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin r))
        (fun j hj ↦ ?_) (fun j₁ _ j₂ _ h ↦ Fin.ext (by
          have hval : (⟨j₁.1, _⟩ : Fin r).1 = (⟨j₂.1, _⟩ : Fin r).1 := congrArg Fin.val h
          exact hval)) (fun j₀ hj₀ ↦ ?_)
      · simp only [A₁, A, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        have hj_eq : Fin.castLE hr ⟨j.1, hj.2⟩ = j := Fin.ext rfl
        rw [← hi_eq, ← hj_eq, hext] at hj; exact hj.1
      · refine ⟨Fin.castLE hr j₀, ?_, Fin.ext rfl⟩
        simp only [A₁, A, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castLE,
          Fin.is_lt, and_true]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₀
        rw [← hi_eq, hext, hj₀]
    have hB₁_eq : B₁.card = (colSymbolCount M) i₀ ℓ := by
      rw [colSymbolCount_def]
      refine Finset.card_bij (fun j hj ↦ (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin r))
        (fun j hj ↦ ?_) (fun j₁ _ j₂ _ h ↦ Fin.ext (by
          have hval : (⟨j₁.1, _⟩ : Fin r).1 = (⟨j₂.1, _⟩ : Fin r).1 := congrArg Fin.val h
          exact hval)) (fun j₀ hj₀ ↦ ?_)
      · simp only [B₁, B, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        have hj_eq : Fin.castLE hr ⟨j.1, hj.2⟩ = j := Fin.ext rfl
        rw [← hi_eq, ← hj_eq, hext] at hj; exact hj.1
      · refine ⟨Fin.castLE hr j₀, ?_, Fin.ext rfl⟩
        simp only [B₁, B, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castLE,
          Fin.is_lt, and_true]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₀
        rw [← hi_eq, hext, hj₀]
    have hA₂_eq_B₂ : A₂ = B₂ := by
      ext j; simp only [A₂, B₂, A, B, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
      exact ⟨fun ⟨hN, hjr⟩ ↦ ⟨(hoff i j (Or.inr hjr)).symm.trans hN, hjr⟩,
        fun ⟨hN, hjr⟩ ↦ ⟨(hoff i j (Or.inr hjr)).trans hN, hjr⟩⟩
    rw [rowSymbolCount_def, colSymbolCount_def]; change A.card = B.card
    rw [hA_split, hB_split, hA₁_eq, hB₁_eq, hA₂_eq_B₂, hM i₀ ℓ]

/-- Number of occurrences of symbol `ℓ` on the main diagonal outside the top-left `r × r`
subarray (`r ≤ i.1`). -/
noncomputable def diagTailCount (r : ℕ) {n : ℕ} {α : Type*}
    (N : Matrix (Fin n) (Fin n) α) (ℓ : α) : ℕ := by
  classical exact (Finset.univ.filter fun i : Fin n ↦ r ≤ i.1 ∧ N i i = ℓ).card

/-- Definitional unfolding of `diagTailCount`. -/
lemma diagTailCount_def (r : ℕ) {n : ℕ} {α : Type*} [DecidableEq α]
    (N : Matrix (Fin n) (Fin n) α) (ℓ : α) :
    (diagTailCount r N) ℓ = (Finset.univ.filter fun i : Fin n ↦ r ≤ i.1 ∧ N i i = ℓ).card := by
  classical simp only [diagTailCount]; congr!

/-- Summing `diagTailCount r N ℓ` over all symbols `ℓ` equals `n - r`. -/
@[simp, grind =]
theorem sum_diagTailCount (r : ℕ) {n : ℕ} {α : Type*} [Fintype α]
    (N : Matrix (Fin n) (Fin n) α) :
    ∑ ℓ : α, (diagTailCount r N) ℓ = n - r := by
  classical
  simp_rw [diagTailCount_def]
  have hfib :
      ∑ ℓ : α, (Finset.univ.filter fun i : Fin n ↦ r ≤ i.1 ∧ N i i = ℓ).card =
        (Finset.univ.filter fun i : Fin n ↦ r ≤ i.1).card := by
    have h1 : ∀ ℓ : α, Finset.univ.filter (fun i : Fin n ↦ r ≤ i.1 ∧ N i i = ℓ) =
        (Finset.univ.filter fun i : Fin n ↦ r ≤ i.1).filter (fun i ↦ N i i = ℓ) := fun ℓ ↦ by
      ext i; simp [and_comm]
    simp_rw [h1]
    exact (Finset.card_eq_sum_card_fiberwise (f := fun i : Fin n ↦ N i i)
      (fun _ _ ↦ Finset.mem_univ _)).symm
  rw [hfib]; symm; rw [← Fintype.card_fin (n - r), ← Finset.card_univ]
  refine Finset.card_bij (fun (k : Fin (n - r)) _ ↦ (⟨r + k.1, by omega⟩ : Fin n))
    (fun k _ ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega)
    (fun _ _ _ _ h ↦ Fin.ext (by have hval := congrArg Fin.val h; dsimp at hval; omega))
    (fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact ⟨⟨i.1 - r, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)

/-- An `n × n` matrix `N` has the prescribed diagonal tail `d` outside the top-left `r × r`
subarray when every symbol `ℓ` appears at least `d ℓ` times on `{ (i, i) | r ≤ i.1 }`. -/
def HasDiagonalTail (r : ℕ) {n k : ℕ} (d : Fin k → ℕ)
    (N : Matrix (Fin n) (Fin n) (Fin k)) : Prop :=
  ∀ ℓ : Fin k, d ℓ ≤ (diagTailCount r N) ℓ

/-- Characterization of `HasDiagonalTail`. -/
@[simp, grind =]
lemma hasDiagonalTail_iff (r : ℕ) {n k : ℕ} (d : Fin k → ℕ)
    (N : Matrix (Fin n) (Fin n) (Fin k)) :
    (HasDiagonalTail r d N) ↔ ∀ ℓ : Fin k, d ℓ ≤ (diagTailCount r N) ℓ := Iff.rfl

/-- An `n × n` matrix `N` has prescribed diagonal `d` when every symbol `ℓ` appears at least
`d ℓ` times on the main diagonal (`r = 0`). -/
def HasPrescribedDiagonal {n k : ℕ} (d : Fin k → ℕ)
    (N : Matrix (Fin n) (Fin n) (Fin k)) : Prop :=
  (HasDiagonalTail 0 d N)

/-- Characterization of `HasPrescribedDiagonal`. -/
@[simp, grind =]
lemma hasPrescribedDiagonal_iff {n k : ℕ} (d : Fin k → ℕ)
    (N : Matrix (Fin n) (Fin n) (Fin k)) :
    (HasPrescribedDiagonal d N) ↔ (HasDiagonalTail 0 d N) := Iff.rfl

/-- When `∑ ℓ, d ℓ = n - r`, `HasDiagonalTail r d N` holds iff `diagTailCount r N ℓ = d ℓ`
for every symbol `ℓ`. -/
theorem hasDiagonalTail_iff_diagTailCount_eq {r n k : ℕ} {d : Fin k → ℕ}
    (hd : ∑ ℓ : Fin k, d ℓ = n - r) (N : Matrix (Fin n) (Fin n) (Fin k)) :
    (HasDiagonalTail r d N) ↔ ∀ ℓ : Fin k, (diagTailCount r N) ℓ = d ℓ := by
  constructor
  · intro h ℓ; by_contra hne
    have hlt : d ℓ < (diagTailCount r N) ℓ := Nat.lt_of_le_of_ne (h ℓ) (Ne.symm hne)
    have hsum_lt : ∑ ℓ' : Fin k, d ℓ' < ∑ ℓ' : Fin k, (diagTailCount r N) ℓ' :=
      Finset.sum_lt_sum (fun ℓ' _ ↦ h ℓ') ⟨ℓ, Finset.mem_univ ℓ, hlt⟩
    rw [hd, (sum_diagTailCount r N)] at hsum_lt; exact (lt_irrefl (n - r)) hsum_lt
  · intro h ℓ; exact (h ℓ).symm.le

/-- Simultaneous row-and-column conjugation of `N` by a permutation `σ` fixing `{i | i.1 < r}`
preserves `ExtendsTopLeft`, `IsSymmetricOff`, `IsEquitableRhoLatinSquare`,
`IsExternallySymmetric`, and `HasDiagonalTail`. -/
theorem isEquitableRhoLatinSquare_conj_perm {r n k : ℕ} {hr : r ≤ n}
    {M : Matrix (Fin r) (Fin r) (Fin k)} {N : Matrix (Fin n) (Fin n) (Fin k)}
    {ρ d : Fin k → ℕ} (σ : Equiv.Perm (Fin n)) (hfix : ∀ i : Fin n, i.1 < r → σ i = i) :
    let N' : Matrix (Fin n) (Fin n) (Fin k) := of fun i j ↦ N (σ i) (σ j)
    (ExtendsTopLeft hr M N → ExtendsTopLeft hr M N') ∧
    ((IsSymmetricOff r N) → (IsSymmetricOff r N')) ∧
    ((IsEquitableRhoLatinSquare ρ N) → (IsEquitableRhoLatinSquare ρ N')) ∧
    ((IsExternallySymmetric N) → (IsExternallySymmetric N')) ∧
    ((HasDiagonalTail r d N) → (HasDiagonalTail r d N')) := by
  intro N'
  have hge_of_ge : ∀ i : Fin n, r ≤ i.1 → r ≤ (σ i).1 := by
    intro i hi; by_contra hlt
    have hlt' : (σ i).1 < r := Nat.lt_of_not_ge hlt
    have hinv := σ.injective (hfix (σ i) hlt')
    rw [hinv] at hlt'; exact absurd hi (not_le_of_gt hlt')
  have hrow : ∀ i ℓ, (rowSymbolCount N') i ℓ = (rowSymbolCount N) (σ i) ℓ := fun i ℓ ↦ by
    simpa [N'] using rowSymbolCount_submatrix_equiv N σ σ (Equiv.refl (Fin k)) i ℓ
  have hcol : ∀ j ℓ, (colSymbolCount N') j ℓ = (colSymbolCount N) (σ j) ℓ := fun j ℓ ↦ by
    simpa [N'] using colSymbolCount_submatrix_equiv N σ σ (Equiv.refl (Fin k)) j ℓ
  have hsym : ∀ ℓ, (symbolCount N') ℓ = (symbolCount N) ℓ := fun ℓ ↦ by
    simpa [N'] using symbolCount_submatrix_equiv N σ σ (Equiv.refl (Fin k)) ℓ
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hext i j
    simp only [N', of_apply, hfix (Fin.castLE hr i) i.2, hfix (Fin.castLE hr j) j.2]
    exact hext i j
  · intro hoff i j hij
    simp only [N', of_apply]
    rcases hij with hi | hj
    · exact hoff (σ i) (σ j) (Or.inl (hge_of_ge i hi))
    · exact hoff (σ i) (σ j) (Or.inr (hge_of_ge j hj))
  · rintro ⟨hs, hrw, hcl⟩
    exact ⟨fun ℓ ↦ (hsym ℓ).trans (hs ℓ),
      fun i ℓ ↦ by simpa only [hrow i ℓ] using hrw (σ i) ℓ,
      fun j ℓ ↦ by simpa only [hcol j ℓ] using hcl (σ j) ℓ⟩
  · intro hext i ℓ; rw [hrow i ℓ, hcol i ℓ]; exact hext (σ i) ℓ
  · intro htail ℓ; refine le_trans (htail ℓ) ?_
    rw [diagTailCount_def, diagTailCount_def]
    refine Finset.card_le_card_of_injOn (fun i ↦ σ.symm i) ?_
      (fun _ _ _ _ h ↦ σ.symm.injective h)
    intro i hi
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    refine ⟨?_, by simp [N', hi.2]⟩
    by_contra hlt
    have hlt' : (σ.symm i).1 < r := Nat.lt_of_not_ge hlt
    have heq := hfix (σ.symm i) hlt'
    rw [σ.apply_symm_apply] at heq; rw [← heq] at hlt'
    exact absurd hi.1 (not_le_of_gt hlt')

/-- Any `N` with `HasDiagonalTail r d` can be conjugated by a permutation fixing `{i | i.1 < r}`
so that a given partial target `t : Fin n → Option (Fin k)` supported on `{i | r ≤ i.1}` with at
most `d ℓ` occurrences of each symbol `ℓ` appears verbatim on the diagonal of the conjugated
matrix. -/
theorem exists_perm_fixing_lt_realizing_diagTail {r n k : ℕ} {d : Fin k → ℕ}
    {N : Matrix (Fin n) (Fin n) (Fin k)} (htail : (HasDiagonalTail r d N))
    (t : Fin n → Option (Fin k)) (ht_lt : ∀ i : Fin n, i.1 < r → t i = none)
    (ht_cnt : ∀ ℓ : Fin k, (Finset.univ.filter fun i : Fin n ↦ t i = some ℓ).card ≤ d ℓ) :
    ∃ σ : Equiv.Perm (Fin n),
      (∀ i : Fin n, i.1 < r → σ i = i) ∧
      ∀ i : Fin n, ∀ ℓ : Fin k, t i = some ℓ → N (σ i) (σ i) = ℓ := by
  classical
  let tailIdx : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ r ≤ i.1
  let targetCells (ℓ : Fin k) : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ t i = some ℓ
  let availCells (ℓ : Fin k) : Finset (Fin n) :=
    Finset.univ.filter fun i : Fin n ↦ r ≤ i.1 ∧ N i i = ℓ
  have hle_avail : ∀ ℓ : Fin k, (targetCells ℓ).card ≤ (availCells ℓ).card := fun ℓ ↦ by
    have hcard : (availCells ℓ).card = (diagTailCount r N) ℓ := by rw [diagTailCount_def]
    rw [hcard]; exact (ht_cnt ℓ).trans (htail ℓ)
  have hsub_target : ∀ ℓ : Fin k, targetCells ℓ ⊆ tailIdx := fun ℓ i hi ↦ by
    simp only [targetCells, tailIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    by_contra hlt; rw [ht_lt i (Nat.lt_of_not_ge hlt)] at hi; exact absurd hi (by simp)
  have hchoose : ∀ ℓ : Fin k, ∃ e : (targetCells ℓ) ↪ (availCells ℓ), True := fun ℓ ↦ by
    have hcard : Fintype.card (targetCells ℓ) ≤ Fintype.card (availCells ℓ) := by
      simpa only [Fintype.card_coe] using hle_avail ℓ
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hcard; exact ⟨f, trivial⟩
  choose e _ using hchoose
  let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ (t i).isSome
  have hS_sub : S ⊆ tailIdx := fun i hi ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Option.isSome_iff_exists] at hi
    obtain ⟨ℓ, hℓ⟩ := hi; exact hsub_target ℓ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hℓ⟩)
  let f : S → Fin n := fun i ↦
    match hti : t i.1 with
    | none => absurd (by have hi := (Finset.mem_filter.mp i.2).2; simp [hti] at hi)
        Bool.false_ne_true
    | some ℓ => (e ℓ ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_univ i.1, hti⟩⟩).1
  have hf_val : ∀ (i : S) (ℓ : Fin k) (hℓ : t i.1 = some ℓ),
      f i = (e ℓ ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_univ i.1, hℓ⟩⟩).1 := by
    intro i ℓ hℓ; dsimp only [f]; split
    · next h => exact False.elim (by rw [h] at hℓ; cases hℓ)
    · next ℓ' h => have hEq : ℓ' = ℓ := Option.some.inj (h.symm.trans hℓ); subst hEq; rfl
  have hf_mem : ∀ i : S, f i ∈ tailIdx := fun i ↦ by
    obtain ⟨ℓ, hℓ⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp i.2).2
    rw [hf_val i ℓ hℓ]
    have hmem := (e ℓ ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_univ i.1, hℓ⟩⟩).2
    simp only [availCells, tailIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hmem ⊢
    exact hmem.1
  have hf_inj : Function.Injective f := by
    intro i₁ i₂ heq
    obtain ⟨ℓ₁, hℓ₁⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp i₁.2).2
    obtain ⟨ℓ₂, hℓ₂⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp i₂.2).2
    have hmem₁ := (e ℓ₁ ⟨i₁.1, Finset.mem_filter.mpr ⟨Finset.mem_univ i₁.1, hℓ₁⟩⟩).2
    have hmem₂ := (e ℓ₂ ⟨i₂.1, Finset.mem_filter.mpr ⟨Finset.mem_univ i₂.1, hℓ₂⟩⟩).2
    simp only [availCells, Finset.mem_filter, Finset.mem_univ, true_and] at hmem₁ hmem₂
    have hℓ_eq : ℓ₁ = ℓ₂ := by
      rw [← hmem₁.2, ← hmem₂.2, ← hf_val i₁ ℓ₁ hℓ₁, ← hf_val i₂ ℓ₂ hℓ₂, heq]
    subst hℓ_eq
    have heq' : e ℓ₁ ⟨i₁.1, Finset.mem_filter.mpr ⟨Finset.mem_univ i₁.1, hℓ₁⟩⟩ =
        e ℓ₁ ⟨i₂.1, Finset.mem_filter.mpr ⟨Finset.mem_univ i₂.1, hℓ₂⟩⟩ :=
      Subtype.ext ((hf_val i₁ ℓ₁ hℓ₁).symm.trans (heq.trans (hf_val i₂ ℓ₁ hℓ₂)))
    have hinj : (⟨i₁.1, Finset.mem_filter.mpr ⟨Finset.mem_univ i₁.1, hℓ₁⟩⟩ : targetCells ℓ₁) =
        ⟨i₂.1, Finset.mem_filter.mpr ⟨Finset.mem_univ i₂.1, hℓ₂⟩⟩ := (e ℓ₁).injective heq'
    exact Subtype.ext (congrArg (fun x : targetCells ℓ₁ ↦ x.1) hinj)
  let T : Finset (Fin n) := Finset.univ.image f
  have hT_sub : T ⊆ tailIdx := fun y hy ↦ by
    rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩; exact hf_mem i
  have hcard_S : (tailIdx \ S).card = (tailIdx \ T).card := by
    rw [Finset.card_sdiff_of_subset hS_sub, Finset.card_sdiff_of_subset hT_sub]
    have hST : S.card = T.card := by
      rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_coe]
    rw [hST]
  let e_comp : ↥(tailIdx \ S) ≃ ↥(tailIdx \ T) :=
    Fintype.equivOfCardEq (by simpa only [Fintype.card_coe] using hcard_S)
  let g : Fin n → Fin n := fun i ↦
    if hiS : i ∈ S then f ⟨i, hiS⟩
    else if hiT : i ∈ tailIdx then (e_comp ⟨i, Finset.mem_sdiff.mpr ⟨hiT, hiS⟩⟩).1
    else i
  have hg_inj : Function.Injective g := by
    intro i₁ i₂ heq
    by_cases hi₁S : i₁ ∈ S <;> by_cases hi₂S : i₂ ∈ S
    · simp only [g, hi₁S, ↓reduceDIte, hi₂S] at heq; exact congrArg Subtype.val (hf_inj heq)
    · exfalso; simp only [g, hi₁S, ↓reduceDIte, hi₂S] at heq
      split_ifs at heq with hi₂T
      · have hmemT : f ⟨i₁, hi₁S⟩ ∈ T := Finset.mem_image_of_mem f (Finset.mem_univ _)
        rw [heq] at hmemT
        exact (Finset.mem_sdiff.mp (e_comp ⟨i₂, Finset.mem_sdiff.mpr ⟨hi₂T, hi₂S⟩⟩).2).2 hmemT
      · have hmem := hf_mem ⟨i₁, hi₁S⟩; rw [heq] at hmem; exact hi₂T hmem
    · exfalso; simp only [g, hi₁S, ↓reduceDIte, hi₂S] at heq
      split_ifs at heq with hi₁T
      · have hmemT : f ⟨i₂, hi₂S⟩ ∈ T := Finset.mem_image_of_mem f (Finset.mem_univ _)
        rw [← heq] at hmemT
        exact (Finset.mem_sdiff.mp (e_comp ⟨i₁, Finset.mem_sdiff.mpr ⟨hi₁T, hi₁S⟩⟩).2).2 hmemT
      · have hmem := hf_mem ⟨i₂, hi₂S⟩; rw [← heq] at hmem; exact hi₁T hmem
    · by_cases hi₁T : i₁ ∈ tailIdx <;> by_cases hi₂T : i₂ ∈ tailIdx
      · simp only [g, hi₁S, ↓reduceDIte, hi₁T, hi₂S, hi₂T] at heq
        have heq1 : (⟨i₁, Finset.mem_sdiff.mpr ⟨hi₁T, hi₁S⟩⟩ : ↥(tailIdx \ S)) =
            ⟨i₂, Finset.mem_sdiff.mpr ⟨hi₂T, hi₂S⟩⟩ := e_comp.injective (Subtype.ext heq)
        exact congrArg Subtype.val heq1
      · exfalso; simp only [g, hi₁S, ↓reduceDIte, hi₁T, hi₂S, hi₂T] at heq
        have hmem := (Finset.mem_sdiff.mp (e_comp ⟨i₁, Finset.mem_sdiff.mpr ⟨hi₁T, hi₁S⟩⟩).2).1
        rw [heq] at hmem; exact hi₂T hmem
      · exfalso; simp only [g, hi₁S, ↓reduceDIte, hi₁T, hi₂S, hi₂T] at heq
        have hmem := (Finset.mem_sdiff.mp (e_comp ⟨i₂, Finset.mem_sdiff.mpr ⟨hi₂T, hi₂S⟩⟩).2).1
        rw [← heq] at hmem; exact hi₁T hmem
      · simp only [g, hi₁S, ↓reduceDIte, hi₁T, hi₂S, hi₂T] at heq; exact heq
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
  refine ⟨σ, fun i hir ↦ ?_, fun i ℓ hti ↦ ?_⟩
  · have hiS : i ∉ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, ht_lt i hir, Option.isSome_none,
        Bool.false_eq_true, not_false_eq_true]
    have hiT : i ∉ tailIdx := by
      simp only [tailIdx, Finset.mem_filter, Finset.mem_univ, true_and, not_le]; exact hir
    simp only [σ, Equiv.ofBijective_apply, g, hiS, ↓reduceDIte, hiT]
  · have hiS : i ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hti, Option.isSome_some]
    have hσi : σ i = f ⟨i, hiS⟩ := by simp only [σ, Equiv.ofBijective_apply, g, hiS, ↓reduceDIte]
    rw [hσi, hf_val ⟨i, hiS⟩ ℓ hti]
    have hmem := (e ℓ ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hti⟩⟩).2
    simp only [availCells, Finset.mem_filter, Finset.mem_univ, true_and] at hmem; exact hmem.2

end SymmetryAndDiagonalTail

/-! ### 4. Forced/Free Symbols, `η_K(i)`, `η_I(ℓ)`, Admissibility, and Conditions (1)–(6) -/

section AdmissibilityAndConditions

/-- A symbol `ℓ` is *forced* for order `n` and budget `ρ` when `n ∣ ρ ℓ`. -/
def IsForcedSymbol (n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (ℓ : Fin k) : Prop := n ∣ ρ ℓ
/-- Characterization of `IsForcedSymbol`. -/
@[simp, grind =] lemma isForcedSymbol_iff (n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (ℓ : Fin k) :
    IsForcedSymbol n ρ ℓ ↔ n ∣ ρ ℓ := Iff.rfl
/-- A symbol `ℓ` is *free* for order `n` and budget `ρ` when `¬ n ∣ ρ ℓ`. -/
def IsFreeSymbol (n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (ℓ : Fin k) : Prop := ¬ n ∣ ρ ℓ
/-- Characterization of `IsFreeSymbol`. -/
@[simp, grind =] lemma isFreeSymbol_iff (n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (ℓ : Fin k) :
    IsFreeSymbol n ρ ℓ ↔ ¬ n ∣ ρ ℓ := Iff.rfl
/-- The finset `Y = {ℓ ∈ [k] | ¬ n ∣ ρ ℓ}` of free symbols. -/
def freeSymbols (n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) : Finset (Fin k) :=
  Finset.univ.filter fun ℓ : Fin k ↦ ¬ n ∣ ρ ℓ
/-- Definitional unfolding of `freeSymbols`. -/
lemma freeSymbols_def (n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) :
    freeSymbols n ρ = Finset.univ.filter fun ℓ : Fin k ↦ ¬ n ∣ ρ ℓ := rfl
/-- Membership in `freeSymbols`. -/
@[simp, grind =] lemma mem_freeSymbols_iff (n : ℕ) {k : ℕ} (ρ : Fin k → ℕ) (ℓ : Fin k) :
    ℓ ∈ freeSymbols n ρ ↔ ¬ n ∣ ρ ℓ := by simp [freeSymbols_def]
/-- `η_K(i)`: the number of free symbols `ℓ ∈ K` occurring strictly fewer than
`⌈(ρ ℓ : ℚ) / n⌉` times in row `i` of `M`. -/
noncomputable def etaRow (n : ℕ) {r k : ℕ} (ρ : Fin k → ℕ) (M : Matrix (Fin r) (Fin r) (Fin k))
    (K : Finset (Fin k)) (i : Fin r) : ℕ :=
  (K.filter fun ℓ : Fin k ↦
    ¬ n ∣ ρ ℓ ∧ ((rowSymbolCount M) i ℓ : ℤ) < ⌈(ρ ℓ : ℚ) / (n : ℚ)⌉).card
/-- Definitional unfolding of `etaRow`. -/
lemma etaRow_def (n : ℕ) {r k : ℕ} (ρ : Fin k → ℕ) (M : Matrix (Fin r) (Fin r) (Fin k))
    (K : Finset (Fin k)) (i : Fin r) :
    (etaRow n ρ M) K i =
      (K.filter fun ℓ : Fin k ↦
        ¬ n ∣ ρ ℓ ∧ ((rowSymbolCount M) i ℓ : ℤ) < ⌈(ρ ℓ : ℚ) / (n : ℚ)⌉).card := rfl
/-- `η_I(ℓ)`: for a free symbol `ℓ`, the number of rows `i ∈ I` in which `ℓ` occurs strictly fewer
than `⌈(ρ ℓ : ℚ) / n⌉` times in `M`; and `0` if `ℓ` is forced (`n ∣ ρ ℓ`). -/
noncomputable def etaSym (n : ℕ) {r k : ℕ} (ρ : Fin k → ℕ) (M : Matrix (Fin r) (Fin r) (Fin k))
    (I : Finset (Fin r)) (ℓ : Fin k) : ℕ :=
  if ¬ n ∣ ρ ℓ then
    (I.filter fun i : Fin r ↦ ((rowSymbolCount M) i ℓ : ℤ) < ⌈(ρ ℓ : ℚ) / (n : ℚ)⌉).card
  else 0
/-- Definitional unfolding of `etaSym`. -/
lemma etaSym_def (n : ℕ) {r k : ℕ} (ρ : Fin k → ℕ) (M : Matrix (Fin r) (Fin r) (Fin k))
    (I : Finset (Fin r)) (ℓ : Fin k) :
    (etaSym n ρ M) I ℓ =
      if ¬ n ∣ ρ ℓ then
        (I.filter fun i : Fin r ↦ ((rowSymbolCount M) i ℓ : ℤ) < ⌈(ρ ℓ : ℚ) / (n : ℚ)⌉).card
      else 0 := rfl
/-- Double-counting identity between `etaRow` and `etaSym`:
`∑ i ∈ I, etaRow n ρ M K i = ∑ ℓ ∈ K, etaSym n ρ M I ℓ`. -/
theorem sum_etaRow_eq_sum_etaSym (n : ℕ) {r k : ℕ} (ρ : Fin k → ℕ)
    (M : Matrix (Fin r) (Fin r) (Fin k)) (I : Finset (Fin r)) (K : Finset (Fin k)) :
    ∑ i ∈ I, (etaRow n ρ M) K i = ∑ ℓ ∈ K, (etaSym n ρ M) I ℓ := by
  simp_rw [etaRow_def, etaSym_def, Finset.card_filter]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  by_cases hdiv : ¬ n ∣ ρ ℓ <;> simp [hdiv]
/-- The finset of symbols `ℓ` for which `ρ ℓ - symbolCount M ℓ - d ℓ` (in `ℤ`) is odd. -/
noncomputable def oddSlackSymbols {r k : ℕ} (ρ d : Fin k → ℕ)
    (M : Matrix (Fin r) (Fin r) (Fin k)) : Finset (Fin k) :=
  Finset.univ.filter fun ℓ : Fin k ↦ ¬ (2 : ℤ) ∣ ((ρ ℓ : ℤ) - (symbolCount M) ℓ - d ℓ)
/-- Definitional unfolding of `oddSlackSymbols`. -/
lemma oddSlackSymbols_def {r k : ℕ} (ρ d : Fin k → ℕ) (M : Matrix (Fin r) (Fin r) (Fin k)) :
    (oddSlackSymbols ρ d M) =
      Finset.univ.filter fun ℓ : Fin k ↦ ¬ (2 : ℤ) ∣ ((ρ ℓ : ℤ) - (symbolCount M) ℓ - d ℓ) := rfl
/-- Membership in `oddSlackSymbols`. -/
@[simp, grind =] lemma mem_oddSlackSymbols_iff {r k : ℕ} (ρ d : Fin k → ℕ)
    (M : Matrix (Fin r) (Fin r) (Fin k)) (ℓ : Fin k) :
    ℓ ∈ (oddSlackSymbols ρ d M) ↔ ¬ (2 : ℤ) ∣ ((ρ ℓ : ℤ) - (symbolCount M) ℓ - d ℓ) := by
  simp [oddSlackSymbols_def]

/-- Budget-tail upper bound `|M_ℓ| + d_ℓ ≤ ρ_ℓ` for all symbols `ℓ`. -/
def NCond0 {r k : ℕ} (ρ d : Fin k → ℕ) (M : Matrix (Fin r) (Fin r) (Fin k)) : Prop :=
  ∀ ℓ : Fin k, (symbolCount M) ℓ + d ℓ ≤ ρ ℓ
/-- Characterization of `NCond0`. -/
@[simp, grind =] lemma nCond0_iff {r k : ℕ} (ρ d : Fin k → ℕ)
    (M : Matrix (Fin r) (Fin r) (Fin k)) :
    (NCond0 ρ d M) ↔ ∀ ℓ : Fin k, (symbolCount M) ℓ + d ℓ ≤ ρ ℓ := Iff.rfl
/-- Residual symbol-count bounds
`(n - r) * ⌊ρ_ℓ / n⌋ ≤ ρ_ℓ - |M_ℓ| ≤ 2 * (n - r) * ⌈ρ_ℓ / n⌉ - d_ℓ` (in `ℤ`) for all `ℓ`. -/
def NCond1 (n : ℕ) {r k : ℕ} (ρ d : Fin k → ℕ) (M : Matrix (Fin r) (Fin r) (Fin k)) : Prop :=
  ∀ ℓ : Fin k,
    ((n : ℤ) - r) * ⌊(ρ ℓ : ℚ) / (n : ℚ)⌋ ≤ (ρ ℓ : ℤ) - (symbolCount M) ℓ ∧
      (ρ ℓ : ℤ) - (symbolCount M) ℓ ≤ 2 * ((n : ℤ) - r) * ⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ - d ℓ
/-- Characterization of `NCond1`. -/
@[simp, grind =] lemma nCond1_iff (n : ℕ) {r k : ℕ} (ρ d : Fin k → ℕ)
    (M : Matrix (Fin r) (Fin r) (Fin k)) :
    (NCond1 n ρ d M) ↔
      ∀ ℓ : Fin k,
        ((n : ℤ) - r) * ⌊(ρ ℓ : ℚ) / (n : ℚ)⌋ ≤ (ρ ℓ : ℤ) - (symbolCount M) ℓ ∧
          (ρ ℓ : ℤ) - (symbolCount M) ℓ ≤ 2 * ((n : ℤ) - r) * ⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ - d ℓ := Iff.rfl
/-- Odd-slack diagonal-capacity bound
`#{ℓ | ¬ 2 ∣ (ρ_ℓ - |M_ℓ| - d_ℓ)} ≤ n - r - ∑ ℓ, d_ℓ` (in `ℤ`). -/
def NCond2 (n : ℕ) {r k : ℕ} (ρ d : Fin k → ℕ) (M : Matrix (Fin r) (Fin r) (Fin k)) : Prop :=
  (((oddSlackSymbols ρ d M)).card : ℤ) ≤ (n : ℤ) - r - ∑ ℓ : Fin k, (d ℓ : ℤ)
/-- Characterization of `NCond2`. -/
@[simp, grind =] lemma nCond2_iff (n : ℕ) {r k : ℕ} (ρ d : Fin k → ℕ)
    (M : Matrix (Fin r) (Fin r) (Fin k)) :
    (NCond2 n ρ d M) ↔
      (((oddSlackSymbols ρ d M)).card : ℤ) ≤ (n : ℤ) - r - ∑ ℓ : Fin k, (d ℓ : ℤ) := Iff.rfl
/-- Odd-slack diagonal-parity condition
`n - r - ∑ ℓ, d_ℓ ≡ #{ℓ | ¬ 2 ∣ (ρ_ℓ - |M_ℓ| - d_ℓ)} [MOD 2]` (as `2 ∣ lhs - rhs` in `ℤ`). -/
def NCond3 (n : ℕ) {r k : ℕ} (ρ d : Fin k → ℕ) (M : Matrix (Fin r) (Fin r) (Fin k)) : Prop :=
  (2 : ℤ) ∣ (((n : ℤ) - r - ∑ ℓ : Fin k, (d ℓ : ℤ)) - ((oddSlackSymbols ρ d M)).card)
/-- Characterization of `NCond3`. -/
@[simp, grind =] lemma nCond3_iff (n : ℕ) {r k : ℕ} (ρ d : Fin k → ℕ)
    (M : Matrix (Fin r) (Fin r) (Fin k)) :
    (NCond3 n ρ d M) ↔
      (2 : ℤ) ∣ (((n : ℤ) - r - ∑ ℓ : Fin k, (d ℓ : ℤ)) - ((oddSlackSymbols ρ d M)).card) := Iff.rfl
/-- A matrix `M` is *equitably `(ρ, d)`-admissible* when `NCond0`, `NCond1`, `NCond2`, and
`NCond3` all hold. -/
def IsEquitablyAdmissible (n : ℕ) {r k : ℕ} (ρ d : Fin k → ℕ)
    (M : Matrix (Fin r) (Fin r) (Fin k)) : Prop :=
  (NCond0 ρ d M) ∧ (NCond1 n ρ d M) ∧ (NCond2 n ρ d M) ∧ (NCond3 n ρ d M)
/-- Characterization of `IsEquitablyAdmissible`. -/
@[simp, grind =] lemma isEquitablyAdmissible_iff (n : ℕ) {r k : ℕ} (ρ d : Fin k → ℕ)
    (M : Matrix (Fin r) (Fin r) (Fin k)) :
    (IsEquitablyAdmissible n ρ d M) ↔
      (NCond0 ρ d M) ∧ (NCond1 n ρ d M) ∧ (NCond2 n ρ d M) ∧ (NCond3 n ρ d M) := Iff.rfl

/-- Whenever `∑ ℓ, ρ ℓ = n ^ 2`, condition `NCond3` holds automatically because
`(n - r - ∑ d) ≡ (n^2 - r^2 - ∑ d) = ∑ (ρ - |M| - d) ≡ #oddSlackSymbols (mod 2)`. -/
theorem nCond3_of_sum_eq_sq {n r k : ℕ} {ρ d : Fin k → ℕ}
    (hρ : ∑ ℓ : Fin k, ρ ℓ = n ^ 2) (M : Matrix (Fin r) (Fin r) (Fin k)) :
    (NCond3 n ρ d M) := by
  rw [nCond3_iff]
  let a : Fin k → ℤ := fun ℓ ↦ (ρ ℓ : ℤ) - (symbolCount M) ℓ - d ℓ
  have hsum_a : ∑ ℓ : Fin k, a ℓ = (n : ℤ) ^ 2 - (r : ℤ) ^ 2 - ∑ ℓ : Fin k, (d ℓ : ℤ) := by
    simp only [a, Finset.sum_sub_distrib]
    have h1 : ∑ ℓ : Fin k, (ρ ℓ : ℤ) = (n : ℤ) ^ 2 := by exact_mod_cast hρ
    have h2 : ∑ ℓ : Fin k, ((symbolCount M) ℓ : ℤ) = (r : ℤ) ^ 2 := by
      exact_mod_cast (sum_symbolCount_eq_sq M)
    rw [h1, h2]
  have hpar_elem : ∀ ℓ : Fin k, (2 : ℤ) ∣ (a ℓ - if ¬ (2 : ℤ) ∣ a ℓ then 1 else 0) := by
    intro ℓ; by_cases h : (2 : ℤ) ∣ a ℓ
    · simp only [h, not_true_eq_false, ↓reduceIte, sub_zero]
    · simp only [h, not_false_eq_true, ↓reduceIte]
      have hrem : 2 * (a ℓ / 2) + a ℓ % 2 = a ℓ := Int.mul_ediv_add_emod (a ℓ) 2
      have hmod_lt : a ℓ % 2 < 2 := Int.emod_lt_of_pos _ (by omega)
      have hmod_ge : 0 ≤ a ℓ % 2 := Int.emod_nonneg _ (by omega)
      have hmod_ne : a ℓ % 2 ≠ 0 := fun hz ↦ h (Int.dvd_of_emod_eq_zero hz)
      exact ⟨a ℓ / 2, by omega⟩
  have hpar_sum : (2 : ℤ) ∣ (∑ ℓ : Fin k, a ℓ - (((oddSlackSymbols ρ d M)).card : ℤ)) := by
    have hcard : (((oddSlackSymbols ρ d M)).card : ℤ) =
        ∑ ℓ : Fin k, (if ¬ (2 : ℤ) ∣ a ℓ then (1 : ℤ) else 0) := by
      rw [oddSlackSymbols_def, Finset.card_filter]; push_cast; rfl
    rw [hcard, ← Finset.sum_sub_distrib]; exact Finset.dvd_sum fun ℓ _ ↦ hpar_elem ℓ
  have hsq_par : ∀ m : ℤ, (2 : ℤ) ∣ (m ^ 2 - m) := by
    intro m; rw [show m ^ 2 - m = m * (m - 1) by ring]
    rcases Int.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · exact ⟨t * (t + t - 1), by ring⟩
    · exact ⟨(2 * t + 1) * t, by ring⟩
  have hdiff : (((n : ℤ) - r - ∑ ℓ : Fin k, (d ℓ : ℤ)) - (((oddSlackSymbols ρ d M)).card : ℤ)) =
        (∑ ℓ : Fin k, a ℓ - (((oddSlackSymbols ρ d M)).card : ℤ)) -
          ((n : ℤ) ^ 2 - n) + ((r : ℤ) ^ 2 - r) := by rw [hsum_a]; ring
  rw [hdiff]; exact dvd_add (dvd_sub hpar_sum (hsq_par (n : ℤ))) (hsq_par (r : ℤ))

/-- Equivalence of `NCond2 ∧ NCond3` with nonnegativity and evenness of
`(n - r - ∑ ℓ, d ℓ - q : ℤ)` where `q = (oddSlackSymbols ρ d M).card`. -/
theorem nCond2_and_nCond3_iff (n : ℕ) {r k : ℕ} (ρ d : Fin k → ℕ)
    (M : Matrix (Fin r) (Fin r) (Fin k)) :
    ((NCond2 n ρ d M) ∧ (NCond3 n ρ d M)) ↔
      0 ≤ (n : ℤ) - r - (∑ ℓ : Fin k, (d ℓ : ℤ)) - (((oddSlackSymbols ρ d M)).card : ℤ) ∧
        Even ((n : ℤ) - r - (∑ ℓ : Fin k, (d ℓ : ℤ)) - (((oddSlackSymbols ρ d M)).card : ℤ)) := by
  rw [nCond2_iff, nCond3_iff, even_iff_two_dvd]; omega

/-- Row-subset bipartite capacity-cut condition: for every `I : Finset (Fin r)`,
`|I| * (∑ ℓ, ⌈ρ_ℓ / n⌉ - n) ≤ ∑ ℓ ∈ freeSymbols n ρ, min (n * ⌈ρ_ℓ / n⌉ - ρ_ℓ) (η_I(ℓ))` in `ℤ`. -/
def NCond4 (n : ℕ) {r k : ℕ} (ρ : Fin k → ℕ) (M : Matrix (Fin r) (Fin r) (Fin k)) : Prop :=
  ∀ I : Finset (Fin r),
    (I.card : ℤ) * (∑ ℓ : Fin k, ⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ - n) ≤
      ∑ ℓ ∈ freeSymbols n ρ,
        min ((n : ℤ) * ⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ - ρ ℓ) ((etaSym n ρ M) I ℓ)

/-- Characterization of `NCond4`. -/
@[simp, grind =]
lemma nCond4_iff (n : ℕ) {r k : ℕ} (ρ : Fin k → ℕ) (M : Matrix (Fin r) (Fin r) (Fin k)) :
    (NCond4 n ρ M) ↔
      ∀ I : Finset (Fin r),
        (I.card : ℤ) * (∑ ℓ : Fin k, ⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ - n) ≤
          ∑ ℓ ∈ freeSymbols n ρ,
            min ((n : ℤ) * ⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ - ρ ℓ) ((etaSym n ρ M) I ℓ) := Iff.rfl

/-- Free-symbol-subset bipartite capacity-cut condition: for every `K ⊆ freeSymbols n ρ`,
the lower-degree sum over `ℓ ∈ K` is at most `∑ i, min (∑ ℓ, ⌈ρ_ℓ / n⌉ - n) (η_K(i))` in `ℤ`. -/
def NCond5 (n : ℕ) {r k : ℕ} (ρ d : Fin k → ℕ) (M : Matrix (Fin r) (Fin r) (Fin k)) : Prop :=
  ∀ K ⊆ freeSymbols n ρ,
    ∑ ℓ ∈ K,
        max ((r : ℤ) * ⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ - ⌊((ρ ℓ : ℚ) + (symbolCount M) ℓ - d ℓ) / 2⌋)
          (max ((r : ℤ) * (⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ - ⌊(ρ ℓ : ℚ) / (n : ℚ)⌋) +
              (n : ℤ) * ⌊(ρ ℓ : ℚ) / (n : ℚ)⌋ - ρ ℓ) 0) ≤
      ∑ i : Fin r, min (∑ ℓ : Fin k, ⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ - n) ((etaRow n ρ M) K i)

/-- Characterization of `NCond5`. -/
@[simp, grind =]
lemma nCond5_iff (n : ℕ) {r k : ℕ} (ρ d : Fin k → ℕ) (M : Matrix (Fin r) (Fin r) (Fin k)) :
    (NCond5 n ρ d M) ↔
      ∀ K ⊆ freeSymbols n ρ,
        ∑ ℓ ∈ K,
            max ((r : ℤ) * ⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ - ⌊((ρ ℓ : ℚ) + (symbolCount M) ℓ - d ℓ) / 2⌋)
              (max ((r : ℤ) * (⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ - ⌊(ρ ℓ : ℚ) / (n : ℚ)⌋) +
                  (n : ℤ) * ⌊(ρ ℓ : ℚ) / (n : ℚ)⌋ - ρ ℓ) 0) ≤
          ∑ i : Fin r, min (∑ ℓ : Fin k, ⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ - n) ((etaRow n ρ M) K i) :=
  Iff.rfl

/-- Deleted-subgraph Heinrich-type criterion over `I : Finset (Fin r)` and `K : Finset (Fin k)`
using exact `ℤ` arithmetic (with complement `Finset.univ \ K`). -/
def HeinrichEquivCond (n : ℕ) {r k : ℕ} (ρ d : Fin k → ℕ)
    (M : Matrix (Fin r) (Fin r) (Fin k)) : Prop :=
  ∀ (I : Finset (Fin r)) (K : Finset (Fin k)),
    ((r : ℤ) - I.card) * (∑ ℓ : Fin k, ⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ - n) +
        ∑ ℓ ∈ Finset.univ \ K, ((n : ℤ) * ⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ - ρ ℓ) ≥
      ∑ i ∈ I, max (∑ ℓ : Fin k, ⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ - n - (etaRow n ρ M) K i) 0 +
        ∑ ℓ ∈ K,
          max ((n : ℤ) * ⌊(ρ ℓ : ℚ) / (n : ℚ)⌋ +
                (r : ℤ) * (⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ - ⌊(ρ ℓ : ℚ) / (n : ℚ)⌋) -
                ρ ℓ - (etaSym n ρ M) I ℓ)
            (max ((r : ℤ) * ⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ -
                ⌊((ρ ℓ : ℚ) + (symbolCount M) ℓ - d ℓ) / 2⌋ - (etaSym n ρ M) I ℓ) 0)

/-- Characterization of `HeinrichEquivCond`. -/
@[simp, grind =]
lemma heinrichEquivCond_iff (n : ℕ) {r k : ℕ} (ρ d : Fin k → ℕ)
    (M : Matrix (Fin r) (Fin r) (Fin k)) :
    (HeinrichEquivCond n ρ d M) ↔
      ∀ (I : Finset (Fin r)) (K : Finset (Fin k)),
        ((r : ℤ) - I.card) * (∑ ℓ : Fin k, ⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ - n) +
            ∑ ℓ ∈ Finset.univ \ K, ((n : ℤ) * ⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ - ρ ℓ) ≥
          ∑ i ∈ I, max (∑ ℓ : Fin k, ⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ - n - (etaRow n ρ M) K i) 0 +
            ∑ ℓ ∈ K,
              max ((n : ℤ) * ⌊(ρ ℓ : ℚ) / (n : ℚ)⌋ +
                    (r : ℤ) * (⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ - ⌊(ρ ℓ : ℚ) / (n : ℚ)⌋) -
                    ρ ℓ - (etaSym n ρ M) I ℓ)
                (max ((r : ℤ) * ⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ -
                    ⌊((ρ ℓ : ℚ) + (symbolCount M) ℓ - d ℓ) / 2⌋ - (etaSym n ρ M) I ℓ) 0) :=
  Iff.rfl

end AdmissibilityAndConditions

/-! ### 5. Section 5 Symmetric Equitable $\boldsymbol{\rho}$-Sudoku Square and Table 1 -/

section Sudoku

/-- Number of occurrences of symbol `ℓ` inside the `(bi, bj)`-th `m × m` sub-square of an
`m ^ 2 × m ^ 2` matrix `N`. -/
def sudokuSubsquareCount (m : ℕ) {k : ℕ} (N : Matrix (Fin (m ^ 2)) (Fin (m ^ 2)) (Fin k))
    (bi bj : Fin m) (ℓ : Fin k) : ℕ :=
  (Finset.univ.filter fun p : Fin m × Fin m ↦
    N ⟨bi.1 * m + p.1.1, by nlinarith [bi.2, p.1.2]⟩
      ⟨bj.1 * m + p.2.1, by nlinarith [bj.2, p.2.2]⟩ = ℓ).card

/-- Definitional unfolding of `sudokuSubsquareCount`. -/
lemma sudokuSubsquareCount_def (m : ℕ) {k : ℕ}
    (N : Matrix (Fin (m ^ 2)) (Fin (m ^ 2)) (Fin k)) (bi bj : Fin m) (ℓ : Fin k) :
    (sudokuSubsquareCount m N) bi bj ℓ =
      (Finset.univ.filter fun p : Fin m × Fin m ↦
        N ⟨bi.1 * m + p.1.1, by nlinarith [bi.2, p.1.2]⟩
          ⟨bj.1 * m + p.2.1, by nlinarith [bj.2, p.2.2]⟩ = ℓ).card := rfl

/-- An `(m ^ 2) × (m ^ 2)` matrix `N` over `Fin k` is an *equitable `ρ`-Sudoku square* if it is
an equitable `ρ`-Latin square and each `m × m` sub-square `(bi, bj)` contains between
`⌊(ρ ℓ : ℚ) / (m ^ 2)⌋` and `⌈(ρ ℓ : ℚ) / (m ^ 2)⌉` copies of each symbol `ℓ`. -/
def IsEquitableSudokuSquare (m : ℕ) {k : ℕ} (ρ : Fin k → ℕ)
    (N : Matrix (Fin (m ^ 2)) (Fin (m ^ 2)) (Fin k)) : Prop :=
  (IsEquitableRhoLatinSquare ρ N) ∧
    ∀ (bi bj : Fin m) (ℓ : Fin k),
      ⌊(ρ ℓ : ℚ) / ((m ^ 2 : ℕ) : ℚ)⌋ ≤ ((sudokuSubsquareCount m N) bi bj ℓ : ℤ) ∧
        ((sudokuSubsquareCount m N) bi bj ℓ : ℤ) ≤ ⌈(ρ ℓ : ℚ) / ((m ^ 2 : ℕ) : ℚ)⌉

/-- Characterization of `IsEquitableSudokuSquare`. -/
@[simp, grind =]
lemma isEquitableSudokuSquare_iff (m : ℕ) {k : ℕ} (ρ : Fin k → ℕ)
    (N : Matrix (Fin (m ^ 2)) (Fin (m ^ 2)) (Fin k)) :
    (IsEquitableSudokuSquare m ρ N) ↔
      (IsEquitableRhoLatinSquare ρ N) ∧
        ∀ (bi bj : Fin m) (ℓ : Fin k),
          ⌊(ρ ℓ : ℚ) / ((m ^ 2 : ℕ) : ℚ)⌋ ≤ ((sudokuSubsquareCount m N) bi bj ℓ : ℤ) ∧
            ((sudokuSubsquareCount m N) bi bj ℓ : ℤ) ≤ ⌈(ρ ℓ : ℚ) / ((m ^ 2 : ℕ) : ℚ)⌉ :=
  Iff.rfl

/-- Row lookup function for the `9 × 9` symmetric equitable `(9, 18, 18, 36)`-Sudoku square. -/
def sudokuTableOneEntry (i j : Fin (3 ^ 2)) : Fin 4 :=
  match i.1 with
  | 0 => (![0, 3, 1, 2, 1, 3, 2, 3, 3] : Fin 9 → Fin 4) j
  | 1 => (![3, 2, 3, 1, 0, 3, 3, 2, 1] : Fin 9 → Fin 4) j
  | 2 => (![1, 3, 2, 3, 3, 2, 3, 1, 0] : Fin 9 → Fin 4) j
  | 3 => (![2, 1, 3, 2, 3, 3, 0, 3, 1] : Fin 9 → Fin 4) j
  | 4 => (![1, 0, 3, 3, 2, 1, 3, 2, 3] : Fin 9 → Fin 4) j
  | 5 => (![3, 3, 2, 3, 1, 0, 1, 3, 2] : Fin 9 → Fin 4) j
  | 6 => (![2, 3, 3, 0, 3, 1, 2, 1, 3] : Fin 9 → Fin 4) j
  | 7 => (![3, 2, 1, 3, 2, 3, 1, 0, 3] : Fin 9 → Fin 4) j
  | _ => (![3, 1, 0, 1, 3, 2, 3, 3, 2] : Fin 9 → Fin 4) j

/-- Explicit `9 × 9` symmetric equitable `(9, 18, 18, 36)`-Sudoku square over `Fin 4`
(`0`-based symbols `0, 1, 2, 3`). -/
def sudokuTableOne : Matrix (Fin (3 ^ 2)) (Fin (3 ^ 2)) (Fin 4) := of sudokuTableOneEntry

/-- Evaluating `sudokuTableOne` at `(i, j)` returns `sudokuTableOneEntry i j`. -/
@[simp, grind =] lemma sudokuTableOne_apply (i j : Fin (3 ^ 2)) :
    sudokuTableOne i j = sudokuTableOneEntry i j := rfl

private lemma sudokuTableOne_rowCount_bounds : ∀ (i : Fin (3 ^ 2)) (ℓ : Fin 4),
    ((![9, 18, 18, 36] ℓ) / 9 : ℕ) ≤
        (∑ j : Fin 9, if sudokuTableOneEntry i j = ℓ then (1 : ℕ) else 0) ∧
      (∑ j : Fin 9, if sudokuTableOneEntry i j = ℓ then (1 : ℕ) else 0) ≤
        (((![9, 18, 18, 36] ℓ) + 8) / 9 : ℕ) := by
  intro i ℓ; fin_cases i <;> fin_cases ℓ <;> decide

private lemma sudokuTableOne_colCount_bounds : ∀ (j : Fin (3 ^ 2)) (ℓ : Fin 4),
    ((![9, 18, 18, 36] ℓ) / 9 : ℕ) ≤
        (∑ i : Fin 9, if sudokuTableOneEntry i j = ℓ then (1 : ℕ) else 0) ∧
      (∑ i : Fin 9, if sudokuTableOneEntry i j = ℓ then (1 : ℕ) else 0) ≤
        (((![9, 18, 18, 36] ℓ) + 8) / 9 : ℕ) := by
  intro j ℓ; fin_cases j <;> fin_cases ℓ <;> decide

private lemma sudokuTableOne_subsquare_bounds : ∀ (bi bj : Fin 3) (ℓ : Fin 4),
    ((![9, 18, 18, 36] ℓ) / 9 : ℕ) ≤
        (∑ p : Fin 3 × Fin 3,
          if sudokuTableOneEntry ⟨bi.1 * 3 + p.1.1, by nlinarith [bi.2, p.1.2]⟩
              ⟨bj.1 * 3 + p.2.1, by nlinarith [bj.2, p.2.2]⟩ = ℓ then (1 : ℕ) else 0) ∧
      (∑ p : Fin 3 × Fin 3,
          if sudokuTableOneEntry ⟨bi.1 * 3 + p.1.1, by nlinarith [bi.2, p.1.2]⟩
              ⟨bj.1 * 3 + p.2.1, by nlinarith [bj.2, p.2.2]⟩ = ℓ then (1 : ℕ) else 0) ≤
        (((![9, 18, 18, 36] ℓ) + 8) / 9 : ℕ) := by
  intro bi bj ℓ; fin_cases bi <;> fin_cases bj <;> fin_cases ℓ <;> decide

private lemma sudokuTableOne_symbolCount_eq : ∀ ℓ : Fin 4,
    (∑ i : Fin 9, ∑ j : Fin 9, if sudokuTableOneEntry i j = ℓ then (1 : ℕ) else 0) =
      ![9, 18, 18, 36] ℓ := by intro ℓ; fin_cases ℓ <;> decide

private lemma sudokuTableOne_symm_entries :
    ∀ i j : Fin (3 ^ 2), sudokuTableOneEntry j i = sudokuTableOneEntry i j := by
  intro i j; fin_cases i <;> fin_cases j <;> rfl

/-- `sudokuTableOne` is symmetric and is an equitable `(9, 18, 18, 36)`-Sudoku square of side
`3 ^ 2 = 9`. -/
theorem isSymm_and_isEquitableSudokuSquare_sudokuTableOne :
    sudokuTableOne.IsSymm ∧ (IsEquitableSudokuSquare 3 ![9, 18, 18, 36] sudokuTableOne) := by
  have hsym : sudokuTableOne.IsSymm := IsSymm.ext sudokuTableOne_symm_entries
  have hfl : ∀ ℓ : Fin 4, ⌊((![9, 18, 18, 36] ℓ : ℕ) : ℚ) / ((3 ^ 2 : ℕ) : ℚ)⌋ =
      ((![9, 18, 18, 36] ℓ / 9 : ℕ) : ℤ) := by intro ℓ; fin_cases ℓ <;> norm_num
  have hcl : ∀ ℓ : Fin 4, ⌈((![9, 18, 18, 36] ℓ : ℕ) : ℚ) / ((3 ^ 2 : ℕ) : ℚ)⌉ =
      ((((![9, 18, 18, 36] ℓ + 8) / 9 : ℕ)) : ℤ) := by intro ℓ; fin_cases ℓ <;> norm_num
  refine ⟨hsym, ⟨⟨fun ℓ ↦ ?_, fun i ℓ ↦ ?_, fun j ℓ ↦ ?_⟩, fun bi bj ℓ ↦ ?_⟩⟩
  · rw [← (sum_rowSymbolCount_eq_symbolCount sudokuTableOne) ℓ]
    have hrow : ∀ i : Fin 9, (rowSymbolCount sudokuTableOne) i ℓ =
        ∑ j : Fin 9, if sudokuTableOneEntry i j = ℓ then (1 : ℕ) else 0 := fun i ↦ by
      rw [rowSymbolCount_def, Finset.card_filter]; rfl
    simp_rw [hrow]; exact sudokuTableOne_symbolCount_eq ℓ
  · rw [hfl ℓ, hcl ℓ, rowSymbolCount_def, Finset.card_filter]
    have hb := sudokuTableOne_rowCount_bounds i ℓ
    exact ⟨by exact_mod_cast hb.1, by exact_mod_cast hb.2⟩
  · rw [hfl ℓ, hcl ℓ, colSymbolCount_def, Finset.card_filter]
    have hb := sudokuTableOne_colCount_bounds j ℓ
    exact ⟨by exact_mod_cast hb.1, by exact_mod_cast hb.2⟩
  · rw [hfl ℓ, hcl ℓ, sudokuSubsquareCount_def, Finset.card_filter]
    have hb := sudokuTableOne_subsquare_bounds bi bj ℓ
    exact ⟨by exact_mod_cast hb.1, by exact_mod_cast hb.2⟩
end Sudoku
end Papers.arxiv_2606_28634
