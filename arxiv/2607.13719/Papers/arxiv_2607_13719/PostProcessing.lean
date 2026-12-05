module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sisi Miao, Laurent Schmalen,
   "Low-Complexity Soft-Aided Error-and-Erasure Decoding for Generalized Product Codes",
   arXiv:2607.13719 (v1), https://arxiv.org/abs/2607.13719v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.BinaryHamming
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2607_13719.DynamicReliability
public import Papers.arxiv_2607_13719.StallPatterns
public import TauCeti.Probability.Distributions.Poisson.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stall Pattern Removal via Post-Processing and Rejection-Sampling Analysis

Formalizes Section VII of Sisi Miao and Laurent Schmalen, *Low-Complexity Soft-Aided
Error-and-Erasure Decoding for Generalized Product Codes* (`arXiv:2607.13719v1`), under standard
Lean axioms:

1. **Error Sets, Syndrome-Marked CNs, and Undetectable Component Errors** (Section VII-A, lines
   757–782, 867–870; Algorithm 6, line 939): `errorPositions2D`, `failedRowCNs`, `failedColCNs`,
   `NoUndetectableComponentErrors`, `failedCNs_eq_involved_iff_noUndetectableComponentErrors`.
2. **Conventional Post-Processing (Theorem 1), Small Stall-Pattern
   Corollary, and Figure 8** (Section VII-A, lines 772–873):
   `flipIntersection`, `eraseIntersection`, `smallKL_row_recovery`, `smallKL_col_recovery`,
   `smallStallPattern_unconditional_recovery`, `fig8_complement_decomposition`.
3. **Soft-Aided Post-Processing (Algorithm 6)** (Section VII-B, lines 875–987):
   `probingIbddMarkedRows`, `probingIbddMarkedCols`, `enlargeMarkedRows`, `enlargeMarkedCols`,
   `shouldSkipPostProcessing`, `useFlipBranch`, `shouldPartialErase`, `applyPartialErasure`,
   `partialEraseCount`, `partialEraseProb`, restricted/regular iEaED sweeps, `postProcessRound`,
   `postProcessTwoRounds`, `postProcessTwoRounds_of_shouldSkipPostProcessing`,
   `postProcessTwoRounds_eq_some_of_smallStallPattern`.
4. **Rejection Sampling and Zero-Count Poisson Bound** (Section VII-C, lines 1006–1046):
   `isHardDecisionError`, `measureReal_isHardDecisionError_eq_bscCrossoverProb`,
   `zeroCountPoissonBerBound`, `le_neg_log_iff_poissonMeasure_singleton_zero_ge`,
   `expected_ber_le_zeroCountPoissonBerBound`, `zeroCountPoissonBerBound_ebch256_bounds`.
5. **Concrete eBCH Product Code Witnesses**: $[8, 4, 4]$ (`ebch8Code`, $t = 1$, $[64, 16, 16]$ PC)
   and $[16, 7, 6]$ (`ebch16Code`, $t = 2$, $[256, 49, 36]$ PC) with nonzero codewords and stalled
   $(t + 1) \times (t + 1)$ error-only stall patterns.

## Source correspondence

- `content.tex`: Section VII-A (lines 755–873), Section VII-B
  (lines 875–987), Section VII-C (lines 1006–1046).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_13719

open Finset MeasureTheory ProbabilityTheory Set TauCeti

/-! ### Section VII-A: Error Sets, Syndrome-Marked CNs, and Undetectable Component Errors -/

section ErrorSetsAndSyndromes

variable {n : ℕ}

/-- The set of erroneous coordinates $\{(i, j) : y_{i,j} \neq x_{i,j}\}$ between `x` and `y`. -/
def errorPositions2D (x y : Fin n × Fin n → ZMod 2) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p ↦ y p ≠ x p

/-- Defining equation for `errorPositions2D`. -/
theorem errorPositions2D_def (x y : Fin n × Fin n → ZMod 2) :
    errorPositions2D x y = Finset.univ.filter fun p ↦ y p ≠ x p := rfl

@[simp, grind =]
theorem mem_errorPositions2D_iff {x y : Fin n × Fin n → ZMod 2} {p : Fin n × Fin n} :
    p ∈ errorPositions2D x y ↔ y p ≠ x p := by simp [errorPositions2D_def]

/-- Over $\mathbb{F}_2$, `y p ≠ x p` is equivalent to `y p = x p + 1`. -/
theorem mem_errorPositions2D_iff_eq_add_one {x y : Fin n × Fin n → ZMod 2} {p : Fin n × Fin n} :
    p ∈ errorPositions2D x y ↔ y p = x p + 1 := by
  rw [mem_errorPositions2D_iff]; generalize y p = a; generalize x p = b; revert a b; decide

/-- Row-slice cardinality of `errorPositions2D x y` equals the row Hamming distance. -/
theorem card_rowSlice_errorPositions2D (x y : Fin n × Fin n → ZMod 2) (i : Fin n) :
    (rowSlice (errorPositions2D x y) i).card =
      hammingDist (fun j ↦ y (i, j)) (fun j ↦ x (i, j)) := by
  simp [rowSlice_def, errorPositions2D_def, hammingDist]

/-- Column-slice cardinality of `errorPositions2D x y` equals the column Hamming distance. -/
theorem card_colSlice_errorPositions2D (x y : Fin n × Fin n → ZMod 2) (j : Fin n) :
    (colSlice (errorPositions2D x y) j).card =
      hammingDist (fun i ↦ y (i, j)) (fun i ↦ x (i, j)) := by
  simp [colSlice_def, errorPositions2D_def, hammingDist]

/-- Row check nodes $\mathcal{M}_{\mathrm{r}} = \{i : \text{row } i \text{ of } \bm{y} \notin C\}$
with nonzero syndrome. -/
noncomputable def failedRowCNs (C : Set (Fin n → ZMod 2))
    (y : Fin n × Fin n → ZMod 2) : Finset (Fin n) := by
  classical exact Finset.univ.filter fun i ↦ (fun j ↦ y (i, j)) ∉ C

theorem failedRowCNs_def (C : Set (Fin n → ZMod 2)) (y : Fin n × Fin n → ZMod 2) :
    failedRowCNs C y = by classical exact Finset.univ.filter fun i ↦ (fun j ↦ y (i, j)) ∉ C := rfl

@[simp, grind =]
theorem mem_failedRowCNs_iff {C : Set (Fin n → ZMod 2)} {y : Fin n × Fin n → ZMod 2} {i : Fin n} :
    i ∈ failedRowCNs C y ↔ (fun j ↦ y (i, j)) ∉ C := by classical simp [failedRowCNs_def]

/-- Column check nodes $\mathcal{M}_{\mathrm{c}} = \{j : \text{col } j \text{ of } \bm{y}
\notin C\}$ with nonzero syndrome. -/
noncomputable def failedColCNs (C : Set (Fin n → ZMod 2))
    (y : Fin n × Fin n → ZMod 2) : Finset (Fin n) := by
  classical exact Finset.univ.filter fun j ↦ (fun i ↦ y (i, j)) ∉ C

theorem failedColCNs_def (C : Set (Fin n → ZMod 2)) (y : Fin n × Fin n → ZMod 2) :
    failedColCNs C y = by classical exact Finset.univ.filter fun j ↦ (fun i ↦ y (i, j)) ∉ C := rfl

@[simp, grind =]
theorem mem_failedColCNs_iff {C : Set (Fin n → ZMod 2)} {y : Fin n × Fin n → ZMod 2} {j : Fin n} :
    j ∈ failedColCNs C y ↔ (fun i ↦ y (i, j)) ∉ C := by classical simp [failedColCNs_def]

/-- Absence of undetectable component-code errors: every erroneous row and column lies outside
`C`. -/
def NoUndetectableComponentErrors (C : Set (Fin n → ZMod 2))
    (x y : Fin n × Fin n → ZMod 2) : Prop :=
  (∀ i : Fin n, (fun j ↦ y (i, j)) ≠ (fun j ↦ x (i, j)) → (fun j ↦ y (i, j)) ∉ C) ∧
    (∀ j : Fin n, (fun i ↦ y (i, j)) ≠ (fun i ↦ x (i, j)) → (fun i ↦ y (i, j)) ∉ C)

@[simp, grind =]
theorem noUndetectableComponentErrors_iff {C : Set (Fin n → ZMod 2)}
    {x y : Fin n × Fin n → ZMod 2} :
    NoUndetectableComponentErrors C x y ↔
      (∀ i : Fin n, (fun j ↦ y (i, j)) ≠ (fun j ↦ x (i, j)) → (fun j ↦ y (i, j)) ∉ C) ∧
        (∀ j : Fin n, (fun i ↦ y (i, j)) ≠ (fun i ↦ x (i, j)) → (fun i ↦ y (i, j)) ∉ C) := Iff.rfl

/-- For `x ∈ productCode C`, absence of undetectable component-code errors is equivalent to exact
identification of the involved rows and columns of `errorPositions2D x y` by `failedRowCNs` and
`failedColCNs`. -/
theorem failedCNs_eq_involved_iff_noUndetectableComponentErrors
    {C : LinearCode (ZMod 2) (Fin n)} {x y : Fin n × Fin n → ZMod 2}
    (hx : x ∈ productCode C) :
    NoUndetectableComponentErrors (C : Set (Fin n → ZMod 2)) x y ↔
      failedRowCNs (C : Set (Fin n → ZMod 2)) y = involvedRows (errorPositions2D x y) ∧
        failedColCNs (C : Set (Fin n → ZMod 2)) y = involvedCols (errorPositions2D x y) := by
  have hrow (i : Fin n) :
      i ∈ involvedRows (errorPositions2D x y) ↔ (fun j ↦ y (i, j)) ≠ fun j ↦ x (i, j) := by
    rw [mem_involvedRows_iff]
    refine ⟨fun ⟨j, hj⟩ heq ↦
      (mem_errorPositions2D_iff.mp (mem_rowSlice_iff.mp hj)) (congrFun heq j), fun hne ↦ ?_⟩
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
    exact ⟨j, mem_rowSlice_iff.mpr (mem_errorPositions2D_iff.mpr hj)⟩
  have hcol (j : Fin n) :
      j ∈ involvedCols (errorPositions2D x y) ↔ (fun i ↦ y (i, j)) ≠ fun i ↦ x (i, j) := by
    rw [mem_involvedCols_iff]
    refine ⟨fun ⟨i, hi⟩ heq ↦
      (mem_errorPositions2D_iff.mp (mem_colSlice_iff.mp hi)) (congrFun heq i), fun hne ↦ ?_⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    exact ⟨i, mem_colSlice_iff.mpr (mem_errorPositions2D_iff.mpr hi)⟩
  rw [noUndetectableComponentErrors_iff]
  refine ⟨fun ⟨hR, hC⟩ ↦ ⟨?_, ?_⟩, fun ⟨hR, hC⟩ ↦
    ⟨fun i hi ↦ mem_failedRowCNs_iff.mp (hR.symm ▸ (hrow i).mpr hi),
      fun j hj ↦ mem_failedColCNs_iff.mp (hC.symm ▸ (hcol j).mpr hj)⟩⟩
  · ext i; rw [mem_failedRowCNs_iff, hrow]
    exact ⟨fun hnot heq ↦ hnot (heq ▸ (mem_productCode_iff.mp hx).1 i), hR i⟩
  · ext j; rw [mem_failedColCNs_iff, hcol]
    exact ⟨fun hnot heq ↦ hnot (heq ▸ (mem_productCode_iff.mp hx).2 j), hC j⟩

end ErrorSetsAndSyndromes

/-!
### Section VII-A: Flip-and-Iterate, Erase-and-Iterate, Theorem 1, Corollary, and Figure 8

Source: `content.tex` lines 772–873.
-/

section ConventionalPostProcessing

variable {n : ℕ}

/-- Flips all bits located at $\mathcal{M}_{\mathrm{r}} \times \mathcal{M}_{\mathrm{c}}$. -/
def flipIntersection (Mr Mc : Finset (Fin n)) (y : Fin n × Fin n → ZMod 2) :
    Fin n × Fin n → ZMod 2 := fun p ↦ if p.1 ∈ Mr ∧ p.2 ∈ Mc then y p + 1 else y p

theorem flipIntersection_def (Mr Mc : Finset (Fin n)) (y : Fin n × Fin n → ZMod 2) :
    flipIntersection Mr Mc y = fun p ↦ if p.1 ∈ Mr ∧ p.2 ∈ Mc then y p + 1 else y p := rfl

@[simp, grind =]
theorem flipIntersection_apply (Mr Mc : Finset (Fin n)) (y : Fin n × Fin n → ZMod 2)
    (p : Fin n × Fin n) :
    flipIntersection Mr Mc y p = if p.1 ∈ Mr ∧ p.2 ∈ Mc then y p + 1 else y p := rfl

/-- Erases (`none`) all bits in $\mathcal{M}_{\mathrm{r}} \times \mathcal{M}_{\mathrm{c}}$ and
retains `some (y p)` elsewhere. -/
def eraseIntersection (Mr Mc : Finset (Fin n)) (y : Fin n × Fin n → ZMod 2) :
    Fin n × Fin n → Option (ZMod 2) :=
  fun p ↦ if p.1 ∈ Mr ∧ p.2 ∈ Mc then none else some (y p)

theorem eraseIntersection_def (Mr Mc : Finset (Fin n)) (y : Fin n × Fin n → ZMod 2) :
    eraseIntersection Mr Mc y = fun p ↦ if p.1 ∈ Mr ∧ p.2 ∈ Mc then none else some (y p) := rfl

@[simp, grind =]
theorem eraseIntersection_apply (Mr Mc : Finset (Fin n)) (y : Fin n × Fin n → ZMod 2)
    (p : Fin n × Fin n) :
    eraseIntersection Mr Mc y p = if p.1 ∈ Mr ∧ p.2 ∈ Mc then none else some (y p) := rfl

/-- Unmarked rows $i \notin \mathcal{M}_{\mathrm{r}}$ of `flipIntersection Mr Mc y` match `x`. -/
theorem row_flipIntersection_eq_of_not_mem {x y : Fin n × Fin n → ZMod 2}
    {Mr Mc : Finset (Fin n)} (hsub : errorPositions2D x y ⊆ Mr ×ˢ Mc)
    {i : Fin n} (hi : i ∉ Mr) :
    (fun j ↦ flipIntersection Mr Mc y (i, j)) = fun j ↦ x (i, j) := by
  ext j; simp only [flipIntersection_apply, hi, false_and, ↓reduceIte]
  by_contra hne; exact hi (Finset.mem_product.mp (hsub (mem_errorPositions2D_iff.mpr hne))).1

/-- Each marked row $i \in \mathcal{M}_{\mathrm{r}}$ has $|\mathcal{M}_{\mathrm{c}}| - r_i$
residual errors after flipping $\mathcal{M}_{\mathrm{r}} \times \mathcal{M}_{\mathrm{c}}$. -/
theorem hammingDist_row_flipIntersection_eq {x y : Fin n × Fin n → ZMod 2}
    {Mr Mc : Finset (Fin n)} (hsub : errorPositions2D x y ⊆ Mr ×ˢ Mc)
    {i : Fin n} (hi : i ∈ Mr) :
    hammingDist (fun j ↦ flipIntersection Mr Mc y (i, j)) (fun j ↦ x (i, j)) =
      Mc.card - (rowSlice (errorPositions2D x y) i).card := by
  have hrow_sub : rowSlice (errorPositions2D x y) i ⊆ Mc := fun j hj ↦
    (Finset.mem_product.mp (hsub (mem_rowSlice_iff.mp hj))).2
  rw [hammingDist, ← Finset.card_sdiff_of_subset hrow_sub]; congr 1; ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, flipIntersection_apply, hi,
    Finset.mem_sdiff, mem_rowSlice_iff, mem_errorPositions2D_iff]
  by_cases hj : j ∈ Mc
  · simp only [hj, ↓reduceIte, true_and]
    generalize y (i, j) = a; generalize x (i, j) = b; revert a b; decide
  · have hnot : ¬ y (i, j) ≠ x (i, j) := fun herr ↦
      hj (hrow_sub (mem_rowSlice_iff.mpr (mem_errorPositions2D_iff.mpr herr)))
    simp [hj, hnot]

/-- Unmarked columns $j \notin \mathcal{M}_{\mathrm{c}}$ of `flipIntersection Mr Mc y` match
`x`. -/
theorem col_flipIntersection_eq_of_not_mem {x y : Fin n × Fin n → ZMod 2}
    {Mr Mc : Finset (Fin n)} (hsub : errorPositions2D x y ⊆ Mr ×ˢ Mc)
    {j : Fin n} (hj : j ∉ Mc) :
    (fun i ↦ flipIntersection Mr Mc y (i, j)) = fun i ↦ x (i, j) := by
  ext i; simp only [flipIntersection_apply, hj, and_false, ↓reduceIte]
  by_contra hne; exact hj (Finset.mem_product.mp (hsub (mem_errorPositions2D_iff.mpr hne))).2

/-- Each marked column $j \in \mathcal{M}_{\mathrm{c}}$ has $|\mathcal{M}_{\mathrm{r}}| - s_j$
residual errors after flipping $\mathcal{M}_{\mathrm{r}} \times \mathcal{M}_{\mathrm{c}}$. -/
theorem hammingDist_col_flipIntersection_eq {x y : Fin n × Fin n → ZMod 2}
    {Mr Mc : Finset (Fin n)} (hsub : errorPositions2D x y ⊆ Mr ×ˢ Mc)
    {j : Fin n} (hj : j ∈ Mc) :
    hammingDist (fun i ↦ flipIntersection Mr Mc y (i, j)) (fun i ↦ x (i, j)) =
      Mr.card - (colSlice (errorPositions2D x y) j).card := by
  have hcol_sub : colSlice (errorPositions2D x y) j ⊆ Mr := fun i hi ↦
    (Finset.mem_product.mp (hsub (mem_colSlice_iff.mp hi))).1
  rw [hammingDist, ← Finset.card_sdiff_of_subset hcol_sub]; congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, flipIntersection_apply, hj, and_true,
    Finset.mem_sdiff, mem_colSlice_iff, mem_errorPositions2D_iff]
  by_cases hi : i ∈ Mr
  · simp only [hi, ↓reduceIte, true_and]
    generalize y (i, j) = a; generalize x (i, j) = b; revert a b; decide
  · have hnot : ¬ y (i, j) ≠ x (i, j) := fun herr ↦
      hi (hcol_sub (mem_colSlice_iff.mpr (mem_errorPositions2D_iff.mpr herr)))
    simp [hi, hnot]

/-- Row erasure and non-erased error bounds after erasing $\mathcal{M}_{\mathrm{r}} \times
\mathcal{M}_{\mathrm{c}}$: $0$ non-erased errors and at most $|\mathcal{M}_{\mathrm{c}}|$
erasures per row. -/
theorem row_eraseIntersection_nonErasedDist_and_erasureCount
    {x y : Fin n × Fin n → ZMod 2} {Mr Mc : Finset (Fin n)}
    (hsub : errorPositions2D x y ⊆ Mr ×ˢ Mc) (i : Fin n) :
    nonErasedDist (fun j ↦ eraseIntersection Mr Mc y (i, j)) (fun j ↦ x (i, j)) = 0 ∧
      erasureCount (fun j ↦ eraseIntersection Mr Mc y (i, j)) ≤ Mc.card := by
  refine ⟨by rw [nonErasedDist_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
             intro j hj; rw [mem_nonErasedErrorPositions_iff, eraseIntersection_apply] at hj
             split_ifs at hj with hmem
             · exact hj.1 rfl
             · exact hj.2 (congrArg some (by
                 by_contra hne
                 exact hmem (Finset.mem_product.mp (hsub (mem_errorPositions2D_iff.mpr hne))))),
    by rw [erasureCount_def]; refine Finset.card_le_card fun j hj ↦ ?_
       rw [mem_erasurePositions_iff, eraseIntersection_apply] at hj
       split_ifs at hj with hmem; exact hmem.2⟩

/-- Column erasure and non-erased error bounds after erasing $\mathcal{M}_{\mathrm{r}} \times
\mathcal{M}_{\mathrm{c}}$: $0$ non-erased errors and at most $|\mathcal{M}_{\mathrm{r}}|$
erasures per column. -/
theorem col_eraseIntersection_nonErasedDist_and_erasureCount
    {x y : Fin n × Fin n → ZMod 2} {Mr Mc : Finset (Fin n)}
    (hsub : errorPositions2D x y ⊆ Mr ×ˢ Mc) (j : Fin n) :
    nonErasedDist (fun i ↦ eraseIntersection Mr Mc y (i, j)) (fun i ↦ x (i, j)) = 0 ∧
      erasureCount (fun i ↦ eraseIntersection Mr Mc y (i, j)) ≤ Mr.card := by
  refine ⟨by rw [nonErasedDist_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
             intro i hi; rw [mem_nonErasedErrorPositions_iff, eraseIntersection_apply] at hi
             split_ifs at hi with hmem
             · exact hi.1 rfl
             · exact hi.2 (congrArg some (by
                 by_contra hne
                 exact hmem (Finset.mem_product.mp (hsub (mem_errorPositions2D_iff.mpr hne))))),
    by rw [erasureCount_def]; refine Finset.card_le_card fun i hi ↦ ?_
       rw [mem_erasurePositions_iff, eraseIntersection_apply] at hi
       split_ifs at hi with hmem; exact hmem.1⟩

/-- Flip-and-iterate row-first recovery on involved row and column sets when $L \le 2t + 1$. -/
theorem flipAndIterate_row_recovery {C : LinearCode (ZMod 2) (Fin n)} {t : ℕ}
    (hd : 2 * t + 1 ≤ (C : Set (Fin n → ZMod 2)).hammingMinDist)
    {x y : Fin n × Fin n → ZMod 2} (hx : x ∈ productCode C)
    (hstall : IsErrorOnlyStallPattern t (errorPositions2D x y))
    (hL : (involvedCols (errorPositions2D x y)).card ≤ 2 * t + 1) :
    ibddRowSweep (C : Set (Fin n → ZMod 2)) t
      (flipIntersection (involvedRows (errorPositions2D x y))
        (involvedCols (errorPositions2D x y)) y) = x ∧
    ibddStep (C : Set (Fin n → ZMod 2)) t
      (flipIntersection (involvedRows (errorPositions2D x y))
        (involvedCols (errorPositions2D x y)) y) = x := by
  have hsub := subset_involvedRows_product_involvedCols (errorPositions2D x y)
  have hrow : ibddRowSweep (C : Set (Fin n → ZMod 2)) t
      (flipIntersection (involvedRows (errorPositions2D x y))
        (involvedCols (errorPositions2D x y)) y) = x := by
    ext ⟨i, j⟩; rw [ibddRowSweep_apply]
    refine congrFun (bdd_eq_of_mem_of_hammingDist_le hd ((mem_productCode_iff.mp hx).1 i) ?_) j
    by_cases hi : i ∈ involvedRows (errorPositions2D x y)
    · rw [hammingDist_row_flipIntersection_eq hsub hi]; have := hstall.1 i hi; omega
    · rw [row_flipIntersection_eq_of_not_mem hsub hi, hammingDist_self]; exact Nat.zero_le t
  exact ⟨hrow, by rw [ibddStep_def, hrow, ibddColSweep_eq_self_of_mem_productCode hd hx]⟩

/-- Flip-and-iterate column-first recovery on involved row and column sets when $K \le 2t + 1$. -/
theorem flipAndIterate_col_recovery {C : LinearCode (ZMod 2) (Fin n)} {t : ℕ}
    (hd : 2 * t + 1 ≤ (C : Set (Fin n → ZMod 2)).hammingMinDist)
    {x y : Fin n × Fin n → ZMod 2} (hx : x ∈ productCode C)
    (hstall : IsErrorOnlyStallPattern t (errorPositions2D x y))
    (hK : (involvedRows (errorPositions2D x y)).card ≤ 2 * t + 1) :
    ibddColSweep (C : Set (Fin n → ZMod 2)) t
      (flipIntersection (involvedRows (errorPositions2D x y))
        (involvedCols (errorPositions2D x y)) y) = x := by
  have hsub := subset_involvedRows_product_involvedCols (errorPositions2D x y)
  ext ⟨i, j⟩; rw [ibddColSweep_apply]
  refine congrFun (bdd_eq_of_mem_of_hammingDist_le hd ((mem_productCode_iff.mp hx).2 j) ?_) i
  by_cases hj : j ∈ involvedCols (errorPositions2D x y)
  · rw [hammingDist_col_flipIntersection_eq hsub hj]; have := hstall.2 j hj; omega
  · rw [col_flipIntersection_eq_of_not_mem hsub hj, hammingDist_self]; exact Nat.zero_le t

/-- Erase-and-iterate row-first recovery via `forneyRowSweep` when $L \le 2t + 1$. -/
theorem eraseAndIterate_row_recovery {C : LinearCode (ZMod 2) (Fin n)} {t dmin : ℕ}
    (hdmin : dmin = 2 * t + 2) (hd : dmin ≤ (C : Set (Fin n → ZMod 2)).hammingMinDist)
    {x y : Fin n × Fin n → ZMod 2} (hx : x ∈ productCode C)
    {Mr Mc : Finset (Fin n)} (hsub : errorPositions2D x y ⊆ Mr ×ˢ Mc)
    (hL : Mc.card ≤ 2 * t + 1) :
    forneyRowSweep (C : Set (Fin n → ZMod 2)) dmin (eraseIntersection Mr Mc y) =
      fun p ↦ some (x p) :=
  forneyRowSweep_eq_some_of_forall_rows hd hx
    (fun i ↦ (row_eraseIntersection_nonErasedDist_and_erasureCount hsub i).1)
    (fun i ↦ by have := (row_eraseIntersection_nonErasedDist_and_erasureCount hsub i).2; omega)

/-- Erase-and-iterate column-first recovery via `forneyColSweep` when $K \le 2t + 1$. -/
theorem eraseAndIterate_col_recovery {C : LinearCode (ZMod 2) (Fin n)} {t dmin : ℕ}
    (hdmin : dmin = 2 * t + 2) (hd : dmin ≤ (C : Set (Fin n → ZMod 2)).hammingMinDist)
    {x y : Fin n × Fin n → ZMod 2} (hx : x ∈ productCode C)
    {Mr Mc : Finset (Fin n)} (hsub : errorPositions2D x y ⊆ Mr ×ˢ Mc)
    (hK : Mr.card ≤ 2 * t + 1) :
    forneyColSweep (C : Set (Fin n → ZMod 2)) dmin (eraseIntersection Mr Mc y) =
      fun p ↦ some (x p) :=
  forneyColSweep_eq_some_of_forall_cols hd hx
    (fun j ↦ (col_eraseIntersection_nonErasedDist_and_erasureCount hsub j).1)
    (fun j ↦ by have := (col_eraseIntersection_nonErasedDist_and_erasureCount hsub j).2; omega)

/-- When $0 < d_{\mathrm{min}} \le d_{\mathrm{min}}(C)$, `forneyRowSweep` fixes `some ∘ x`. -/
theorem forneyRowSweep_some_eq_self_of_mem_productCode {C : LinearCode (ZMod 2) (Fin n)}
    {dmin : ℕ} (hdpos : 0 < dmin) (hd : dmin ≤ (C : Set (Fin n → ZMod 2)).hammingMinDist)
    {x : Fin n × Fin n → ZMod 2} (hx : x ∈ productCode C) :
    forneyRowSweep (C : Set (Fin n → ZMod 2)) dmin (fun p ↦ some (x p)) = fun p ↦ some (x p) :=
  forneyRowSweep_eq_some_of_forall_rows hd hx
    (fun _ ↦ by rw [nonErasedDist_some, hammingDist_self])
    (fun _ ↦ by rw [erasureCount_some]; exact hdpos)

/-- When $0 < d_{\mathrm{min}} \le d_{\mathrm{min}}(C)$, `forneyColSweep` fixes `some ∘ x`. -/
theorem forneyColSweep_some_eq_self_of_mem_productCode {C : LinearCode (ZMod 2) (Fin n)}
    {dmin : ℕ} (hdpos : 0 < dmin) (hd : dmin ≤ (C : Set (Fin n → ZMod 2)).hammingMinDist)
    {x : Fin n × Fin n → ZMod 2} (hx : x ∈ productCode C) :
    forneyColSweep (C : Set (Fin n → ZMod 2)) dmin (fun p ↦ some (x p)) = fun p ↦ some (x p) :=
  forneyColSweep_eq_some_of_forall_cols hd hx
    (fun _ ↦ by rw [nonErasedDist_some, hammingDist_self])
    (fun _ ↦ by rw [erasureCount_some]; exact hdpos)

/-- **Row-first post-processing guarantee for small column count $L \le 2t + 1$**: for a Product
Code with component minimum distance $d_{\mathrm{min}} = 2t + 2 \le d_{\mathrm{min}}(C)$, if
`errorPositions2D x y` is an error-only stall pattern with no undetectable component-code errors
and $|\mathcal{M}_{\mathrm{c}}| \le 2t + 1$, then both flip-and-iterate and erase-and-iterate
recover `x`. -/
theorem smallKL_row_recovery {C : LinearCode (ZMod 2) (Fin n)} {t dmin : ℕ}
    (hdmin : dmin = 2 * t + 2) (hd : dmin ≤ (C : Set (Fin n → ZMod 2)).hammingMinDist)
    {x y : Fin n × Fin n → ZMod 2} (hx : x ∈ productCode C)
    (hstall : IsErrorOnlyStallPattern t (errorPositions2D x y))
    (hno_undetect : NoUndetectableComponentErrors (C : Set (Fin n → ZMod 2)) x y)
    (hL : (failedColCNs (C : Set (Fin n → ZMod 2)) y).card ≤ 2 * t + 1) :
    let Mr := failedRowCNs (C : Set (Fin n → ZMod 2)) y
    let Mc := failedColCNs (C : Set (Fin n → ZMod 2)) y
    ibddRowSweep (C : Set (Fin n → ZMod 2)) t (flipIntersection Mr Mc y) = x ∧
      ibddStep (C : Set (Fin n → ZMod 2)) t (flipIntersection Mr Mc y) = x ∧
      forneyRowSweep (C : Set (Fin n → ZMod 2)) dmin (eraseIntersection Mr Mc y) =
        (fun p ↦ some (x p)) ∧
      forneyColSweep (C : Set (Fin n → ZMod 2)) dmin
        (forneyRowSweep (C : Set (Fin n → ZMod 2)) dmin (eraseIntersection Mr Mc y)) =
        (fun p ↦ some (x p)) := by
  obtain ⟨hMr, hMc⟩ :=
    (failedCNs_eq_involved_iff_noUndetectableComponentErrors hx).mp hno_undetect
  have hL' : (involvedCols (errorPositions2D x y)).card ≤ 2 * t + 1 := by rwa [← hMc]
  dsimp only; rw [hMr, hMc]
  obtain ⟨hflipR, hflipStep⟩ := flipAndIterate_row_recovery (by omega) hx hstall hL'
  have heraseR := eraseAndIterate_row_recovery hdmin hd hx
    (subset_involvedRows_product_involvedCols _) hL'
  exact ⟨hflipR, hflipStep, heraseR,
    by rw [heraseR, forneyColSweep_some_eq_self_of_mem_productCode (by omega) hd hx]⟩

/-- **Column-first post-processing guarantee for small row count $K \le 2t + 1$**: symmetric
counterpart to `smallKL_row_recovery`. -/
theorem smallKL_col_recovery {C : LinearCode (ZMod 2) (Fin n)} {t dmin : ℕ}
    (hdmin : dmin = 2 * t + 2) (hd : dmin ≤ (C : Set (Fin n → ZMod 2)).hammingMinDist)
    {x y : Fin n × Fin n → ZMod 2} (hx : x ∈ productCode C)
    (hstall : IsErrorOnlyStallPattern t (errorPositions2D x y))
    (hno_undetect : NoUndetectableComponentErrors (C : Set (Fin n → ZMod 2)) x y)
    (hK : (failedRowCNs (C : Set (Fin n → ZMod 2)) y).card ≤ 2 * t + 1) :
    let Mr := failedRowCNs (C : Set (Fin n → ZMod 2)) y
    let Mc := failedColCNs (C : Set (Fin n → ZMod 2)) y
    ibddColSweep (C : Set (Fin n → ZMod 2)) t (flipIntersection Mr Mc y) = x ∧
      ibddRowSweep (C : Set (Fin n → ZMod 2)) t
        (ibddColSweep (C : Set (Fin n → ZMod 2)) t (flipIntersection Mr Mc y)) = x ∧
      forneyColSweep (C : Set (Fin n → ZMod 2)) dmin (eraseIntersection Mr Mc y) =
        (fun p ↦ some (x p)) ∧
      forneyRowSweep (C : Set (Fin n → ZMod 2)) dmin
        (forneyColSweep (C : Set (Fin n → ZMod 2)) dmin (eraseIntersection Mr Mc y)) =
        (fun p ↦ some (x p)) := by
  obtain ⟨hMr, hMc⟩ :=
    (failedCNs_eq_involved_iff_noUndetectableComponentErrors hx).mp hno_undetect
  have hK' : (involvedRows (errorPositions2D x y)).card ≤ 2 * t + 1 := by rwa [← hMr]
  have hd_bdd : 2 * t + 1 ≤ (C : Set (Fin n → ZMod 2)).hammingMinDist := by omega
  dsimp only; rw [hMr, hMc]
  have hflipC := flipAndIterate_col_recovery hd_bdd hx hstall hK'
  have heraseC := eraseAndIterate_col_recovery hdmin hd hx
    (subset_involvedRows_product_involvedCols _) hK'
  exact ⟨hflipC, by rw [hflipC, ibddRowSweep_eq_self_of_mem_productCode hd_bdd hx], heraseC,
    by rw [heraseC, forneyRowSweep_some_eq_self_of_mem_productCode (by omega) hd hx]⟩

/-- If an error-only stall pattern $\mathcal{S}$ satisfies $|\mathcal{S}| < (t + 1)
d_{\mathrm{min}}$, then $\max\{K, L\} < d_{\mathrm{min}}$. -/
theorem max_involved_lt_dmin_of_card_lt {t dmin : ℕ}
    {S : Finset (Fin n × Fin n)} (hstall : IsErrorOnlyStallPattern t S)
    (hcard : S.card < (t + 1) * dmin) :
    max (involvedRows S).card (involvedCols S).card < dmin := by
  have hge := card_ge_minStallPatternSize_of_isErrorOnlyStallPattern hstall
  rw [minStallPatternSize_def, mul_comm] at hge
  exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt hge hcard)

/-- Automatic absence of undetectable component-code errors when
$|\mathcal{S}| < (t + 1) d_{\mathrm{min}}$ and $d_{\mathrm{min}} \le d_{\mathrm{min}}(C)$. -/
theorem noUndetectableComponentErrors_of_card_lt {C : LinearCode (ZMod 2) (Fin n)} {t dmin : ℕ}
    (hd : dmin ≤ (C : Set (Fin n → ZMod 2)).hammingMinDist)
    {x y : Fin n × Fin n → ZMod 2} (hx : x ∈ productCode C)
    (hstall : IsErrorOnlyStallPattern t (errorPositions2D x y))
    (hcard : (errorPositions2D x y).card < (t + 1) * dmin) :
    NoUndetectableComponentErrors (C : Set (Fin n → ZMod 2)) x y := by
  have hmax := max_involved_lt_dmin_of_card_lt hstall hcard
  rw [noUndetectableComponentErrors_iff]
  refine ⟨fun i hne hmem ↦ ?_, fun j hne hmem ↦ ?_⟩
  · have hge := hd.trans (Set.hammingMinDist_le hmem ((mem_productCode_iff.mp hx).1 i) hne)
    have hle : hammingDist (fun j ↦ y (i, j)) (fun j ↦ x (i, j)) ≤
        (involvedCols (errorPositions2D x y)).card :=
      card_rowSlice_errorPositions2D x y i ▸ card_rowSlice_le_card_involvedCols _ i
    have := lt_of_le_of_lt (le_max_right _ _) hmax; omega
  · have hge := hd.trans (Set.hammingMinDist_le hmem ((mem_productCode_iff.mp hx).2 j) hne)
    have hle : hammingDist (fun i ↦ y (i, j)) (fun i ↦ x (i, j)) ≤
        (involvedRows (errorPositions2D x y)).card :=
      card_colSlice_errorPositions2D x y j ▸ card_colSlice_le_card_involvedRows _ j
    have := lt_of_le_of_lt (le_max_left _ _) hmax; omega

/-- Under $|\mathcal{S}| < (t + 1) d_{\mathrm{min}}$, the syndrome-marked sets coincide with the
involved rows and columns of $\mathcal{S}$. -/
theorem failedCNs_eq_involved_of_card_lt {C : LinearCode (ZMod 2) (Fin n)} {t dmin : ℕ}
    (hd : dmin ≤ (C : Set (Fin n → ZMod 2)).hammingMinDist)
    {x y : Fin n × Fin n → ZMod 2} (hx : x ∈ productCode C)
    (hstall : IsErrorOnlyStallPattern t (errorPositions2D x y))
    (hcard : (errorPositions2D x y).card < (t + 1) * dmin) :
    failedRowCNs (C : Set (Fin n → ZMod 2)) y = involvedRows (errorPositions2D x y) ∧
      failedColCNs (C : Set (Fin n → ZMod 2)) y = involvedCols (errorPositions2D x y) :=
  (failedCNs_eq_involved_iff_noUndetectableComponentErrors hx).mp
    (noUndetectableComponentErrors_of_card_lt hd hx hstall hcard)

/-- **Unconditional small stall-pattern post-processing recovery**: for $d_{\mathrm{min}} = 2t + 2
\le d_{\mathrm{min}}(C)$, every error-only stall pattern with $|\mathcal{S}| < (t + 1)
d_{\mathrm{min}}$ has no undetectable component-code errors, satisfies
$|\mathcal{M}_{\mathrm{r}}|, |\mathcal{M}_{\mathrm{c}}| \le 2t + 1$, and is recovered by both
flip-and-iterate and erase-and-iterate starting from rows or columns. -/
theorem smallStallPattern_unconditional_recovery {C : LinearCode (ZMod 2) (Fin n)} {t dmin : ℕ}
    (hdmin : dmin = 2 * t + 2) (hd : dmin ≤ (C : Set (Fin n → ZMod 2)).hammingMinDist)
    {x y : Fin n × Fin n → ZMod 2} (hx : x ∈ productCode C)
    (hstall : IsErrorOnlyStallPattern t (errorPositions2D x y))
    (hcard : (errorPositions2D x y).card < (t + 1) * dmin) :
    let Mr := failedRowCNs (C : Set (Fin n → ZMod 2)) y
    let Mc := failedColCNs (C : Set (Fin n → ZMod 2)) y
    NoUndetectableComponentErrors (C : Set (Fin n → ZMod 2)) x y ∧
      Mr.card ≤ 2 * t + 1 ∧ Mc.card ≤ 2 * t + 1 ∧
      ibddRowSweep (C : Set (Fin n → ZMod 2)) t (flipIntersection Mr Mc y) = x ∧
      ibddColSweep (C : Set (Fin n → ZMod 2)) t (flipIntersection Mr Mc y) = x ∧
      forneyRowSweep (C : Set (Fin n → ZMod 2)) dmin (eraseIntersection Mr Mc y) =
        (fun p ↦ some (x p)) ∧
      forneyColSweep (C : Set (Fin n → ZMod 2)) dmin (eraseIntersection Mr Mc y) =
        (fun p ↦ some (x p)) := by
  have hno := noUndetectableComponentErrors_of_card_lt hd hx hstall hcard
  obtain ⟨hMr, hMc⟩ := (failedCNs_eq_involved_iff_noUndetectableComponentErrors hx).mp hno
  have hmax := max_involved_lt_dmin_of_card_lt hstall hcard
  have hK : (failedRowCNs (C : Set (Fin n → ZMod 2)) y).card ≤ 2 * t + 1 := by
    rw [hMr]; have := lt_of_le_of_lt (le_max_left _ _) hmax; omega
  have hL : (failedColCNs (C : Set (Fin n → ZMod 2)) y).card ≤ 2 * t + 1 := by
    rw [hMc]; have := lt_of_le_of_lt (le_max_right _ _) hmax; omega
  obtain ⟨hflipR, -, heraseR, -⟩ := smallKL_row_recovery hdmin hd hx hstall hno hL
  obtain ⟨hflipC, -, heraseC, -⟩ := smallKL_col_recovery hdmin hd hx hstall hno hK
  exact ⟨hno, hK, hL, hflipR, hflipC, heraseR, heraseC⟩

/-- Concrete $K = 6, L = 7$ error-only stall pattern of size $22$ for $t = 2$ on `Fin 6 × Fin 7`
(Figure 8). -/
def fig8Stall67 : Finset (Fin 6 × Fin 7) :=
  {(0, 0), (0, 1), (0, 3), (1, 0), (1, 1), (1, 4), (1, 6), (2, 0), (2, 3), (2, 4), (2, 5),
   (3, 2), (3, 4), (3, 5), (3, 6), (4, 1), (4, 2), (4, 4), (4, 5), (5, 2), (5, 3), (5, 6)}

/-- Complementary $K = 6, L = 6$ error-only stall pattern of size $18$ inside the bit-flipped
complement of `fig8Stall67` (Figure 8). -/
def fig8CompStall66 : Finset (Fin 6 × Fin 7) :=
  {(0, 2), (0, 5), (0, 6), (1, 2), (1, 3), (1, 5), (2, 1), (2, 2), (2, 6),
   (3, 0), (3, 1), (3, 3), (4, 0), (4, 3), (4, 6), (5, 0), (5, 1), (5, 5)}

/-- The two residual errors outside `fig8CompStall66` in column `4`. -/
def fig8CompOutside : Finset (Fin 6 × Fin 7) := {(0, 4), (5, 4)}

/-- Complement decomposition of `fig8Stall67` (Figure 8): a $6 \times 7$ stall pattern of size $22$
for $t = 2$ whose complement is the disjoint union of the $6 \times 6$ stall pattern
`fig8CompStall66` (size $18$) and `fig8CompOutside`. -/
theorem fig8_complement_decomposition :
    IsErrorOnlyStallPattern 2 fig8Stall67 ∧
      (involvedRows fig8Stall67).card = 6 ∧ (involvedCols fig8Stall67).card = 7 ∧
      fig8Stall67.card = 22 ∧ IsErrorOnlyStallPattern 2 fig8CompStall66 ∧
      (involvedRows fig8CompStall66).card = 6 ∧ (involvedCols fig8CompStall66).card = 6 ∧
      fig8CompStall66.card = 18 ∧ Disjoint fig8CompStall66 fig8CompOutside ∧
      (Finset.univ : Finset (Fin 6 × Fin 7)) \ fig8Stall67 =
        fig8CompStall66 ∪ fig8CompOutside := by decide

end ConventionalPostProcessing

/-! ### Section VII-B: Soft-Aided Post-Processing (Algorithm 6) -/

section SoftAidedPostProcessing

variable {n : ℕ}

/-- Row check nodes marked during the probing iBDD step (failing BDD or modifying bits). -/
noncomputable def probingIbddMarkedRows (C : Set (Fin n → ZMod 2)) (t : ℕ)
    (y : Fin n × Fin n → ZMod 2) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i ↦
    bdd C t (fun j ↦ y (i, j)) ∉ C ∨ bdd C t (fun j ↦ y (i, j)) ≠ fun j ↦ y (i, j)

@[simp, grind =]
theorem mem_probingIbddMarkedRows_iff {C : Set (Fin n → ZMod 2)} {t : ℕ}
    {y : Fin n × Fin n → ZMod 2} {i : Fin n} :
    i ∈ probingIbddMarkedRows C t y ↔
      bdd C t (fun j ↦ y (i, j)) ∉ C ∨ bdd C t (fun j ↦ y (i, j)) ≠ fun j ↦ y (i, j) := by
  classical simp [probingIbddMarkedRows]

/-- Column check nodes marked during the probing iBDD step (failing BDD or modifying bits). -/
noncomputable def probingIbddMarkedCols (C : Set (Fin n → ZMod 2)) (t : ℕ)
    (y : Fin n × Fin n → ZMod 2) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun j ↦
    bdd C t (fun i ↦ y (i, j)) ∉ C ∨ bdd C t (fun i ↦ y (i, j)) ≠ fun i ↦ y (i, j)

@[simp, grind =]
theorem mem_probingIbddMarkedCols_iff {C : Set (Fin n → ZMod 2)} {t : ℕ}
    {y : Fin n × Fin n → ZMod 2} {j : Fin n} :
    j ∈ probingIbddMarkedCols C t y ↔
      bdd C t (fun i ↦ y (i, j)) ∉ C ∨ bdd C t (fun i ↦ y (i, j)) ≠ fun i ↦ y (i, j) := by
  classical simp [probingIbddMarkedCols]

private lemma bdd_marked_iff_not_mem {C : Set (Fin n → ZMod 2)} {t : ℕ}
    (hd : 2 * t + 1 ≤ C.hammingMinDist) (w : Fin n → ZMod 2) :
    (bdd C t w ∉ C ∨ bdd C t w ≠ w) ↔ w ∉ C := by
  refine ⟨fun h hm ↦ h.elim (fun hf ↦ by rw [bdd_eq_self_of_mem hd hm] at hf; exact hf hm)
    (fun hne ↦ hne (bdd_eq_self_of_mem hd hm)), fun hnot ↦ ?_⟩
  by_cases heq : bdd C t w = w
  · exact Or.inl (heq.symm ▸ hnot)
  · exact Or.inr heq

/-- When $2t + 1 \le d_{\mathrm{min}}(C)$, `probingIbddMarkedRows` coincides with `failedRowCNs`. -/
theorem probingIbddMarkedRows_eq_failedRowCNs {C : Set (Fin n → ZMod 2)} {t : ℕ}
    (hd : 2 * t + 1 ≤ C.hammingMinDist) (y : Fin n × Fin n → ZMod 2) :
    probingIbddMarkedRows C t y = failedRowCNs C y := by
  ext i; rw [mem_probingIbddMarkedRows_iff, mem_failedRowCNs_iff, bdd_marked_iff_not_mem hd]

/-- When $2t + 1 \le d_{\mathrm{min}}(C)$, `probingIbddMarkedCols` coincides with `failedColCNs`. -/
theorem probingIbddMarkedCols_eq_failedColCNs {C : Set (Fin n → ZMod 2)} {t : ℕ}
    (hd : 2 * t + 1 ≤ C.hammingMinDist) (y : Fin n × Fin n → ZMod 2) :
    probingIbddMarkedCols C t y = failedColCNs C y := by
  ext j; rw [mem_probingIbddMarkedCols_iff, mem_failedColCNs_iff, bdd_marked_iff_not_mem hd]

/-- Subset-based marked-row-CN enlargement when $\mathcal{M}_{\mathrm{r}} = \emptyset$. -/
def enlargeMarkedRows (Mr Mc : Finset (Fin n)) (Fr : Fin n → Finset (Fin n)) : Finset (Fin n) :=
  if Mr = ∅ then Finset.univ.filter fun i ↦ Fr i ⊆ Mc else Mr

/-- When $\mathcal{M}_{\mathrm{r}}$ is nonempty, `enlargeMarkedRows` returns `Mr`. -/
theorem enlargeMarkedRows_of_nonempty {Mr Mc : Finset (Fin n)} (hMr : Mr.Nonempty)
    (Fr : Fin n → Finset (Fin n)) : enlargeMarkedRows Mr Mc Fr = Mr := by
  simp [enlargeMarkedRows, hMr.ne_empty]

/-- Subset-based marked-column-CN enlargement when $\mathcal{M}_{\mathrm{c}} = \emptyset$. -/
def enlargeMarkedCols (Mr Mc : Finset (Fin n)) (Fc : Fin n → Finset (Fin n)) : Finset (Fin n) :=
  if Mc = ∅ then Finset.univ.filter fun j ↦ (Fc j).Nonempty ∧ Fc j ⊆ Mr else Mc

/-- When $\mathcal{M}_{\mathrm{c}}$ is nonempty, `enlargeMarkedCols` returns `Mc`. -/
theorem enlargeMarkedCols_of_nonempty {Mr Mc : Finset (Fin n)} (hMc : Mc.Nonempty)
    (Fc : Fin n → Finset (Fin n)) : enlargeMarkedCols Mr Mc Fc = Mc := by
  simp [enlargeMarkedCols, hMc.ne_empty]

/-- Skip predicate when the marked stall pattern is too large:
$(K > d_{\mathrm{min}} + 2 \land L \ge d_{\mathrm{min}}) \lor
(K \ge d_{\mathrm{min}} \land L > d_{\mathrm{min}} + 2)$. -/
def shouldSkipPostProcessing (dmin K L : ℕ) : Prop :=
  (dmin + 2 < K ∧ dmin ≤ L) ∨ (dmin ≤ K ∧ dmin + 2 < L)

/-- Decidability of `shouldSkipPostProcessing`. -/
instance instDecidableShouldSkipPostProcessing (dmin K L : ℕ) :
    Decidable (shouldSkipPostProcessing dmin K L) := by
  unfold shouldSkipPostProcessing; infer_instance

/-- Factored equivalence for `shouldSkipPostProcessing`. -/
theorem shouldSkipPostProcessing_iff (dmin K L : ℕ) :
    shouldSkipPostProcessing dmin K L ↔
      dmin ≤ K ∧ dmin ≤ L ∧ (dmin + 2 < K ∨ dmin + 2 < L) := by
  unfold shouldSkipPostProcessing; omega

/-- Branch condition selecting deterministic bit-flipping ($K < d_{\mathrm{min}}$ or
$L < d_{\mathrm{min}}$) rather than soft-aided partial erasure. -/
def useFlipBranch (dmin K L : ℕ) : Prop := K < dmin ∨ L < dmin

/-- Decidability of `useFlipBranch`. -/
instance instDecidableUseFlipBranch (dmin K L : ℕ) : Decidable (useFlipBranch dmin K L) := by
  unfold useFlipBranch; infer_instance

/-- For $d_{\mathrm{min}} = 2t + 2$, `useFlipBranch` holds iff $K \le 2t + 1 \lor L \le 2t + 1$. -/
theorem useFlipBranch_iff_le_two_mul_add_one {t dmin K L : ℕ} (hdmin : dmin = 2 * t + 2) :
    useFlipBranch dmin K L ↔ K ≤ 2 * t + 1 ∨ L ≤ 2 * t + 1 := by unfold useFlipBranch; omega

/-- Whenever `useFlipBranch dmin K L` holds, post-processing is not skipped. -/
theorem not_shouldSkipPostProcessing_of_useFlipBranch {dmin K L : ℕ}
    (h : useFlipBranch dmin K L) : ¬ shouldSkipPostProcessing dmin K L := by
  unfold useFlipBranch at h; rw [shouldSkipPostProcessing_iff]; omega

/-- Soft-aided partial-erasure criterion $R \ge 2 D$. -/
def shouldPartialErase (R D : ℕ) : Prop := 2 * D ≤ R

/-- Decidability of `shouldPartialErase`. -/
instance instDecidableShouldPartialErase (R D : ℕ) : Decidable (shouldPartialErase R D) := by
  unfold shouldPartialErase; infer_instance

/-- Soft-aided partial-erasure operator on a 2D binary array: erases each intersection bit
$p \in \mathcal{M}_{\mathrm{r}} \times \mathcal{M}_{\mathrm{c}}$ with $R_p \ge 2 D_p$. -/
def applyPartialErasure (Mr Mc : Finset (Fin n)) (R D : Fin n × Fin n → ℕ)
    (y : Fin n × Fin n → ZMod 2) : Fin n × Fin n → Option (ZMod 2) :=
  fun p ↦ if p.1 ∈ Mr ∧ p.2 ∈ Mc ∧ shouldPartialErase (R p) (D p) then none else some (y p)

@[simp, grind =]
theorem applyPartialErasure_apply (Mr Mc : Finset (Fin n)) (R D : Fin n × Fin n → ℕ)
    (y : Fin n × Fin n → ZMod 2) (p : Fin n × Fin n) :
    applyPartialErasure Mr Mc R D y p =
      if p.1 ∈ Mr ∧ p.2 ∈ Mc ∧ shouldPartialErase (R p) (D p) then none else some (y p) := rfl

/-- Number of draw outcomes $R \in \{0, \ldots, 2^q - 1\}$ triggering partial erasure $R \ge 2D$. -/
def partialEraseCount (q D : ℕ) : ℕ := ((Finset.range (2 ^ q)).filter fun R ↦ 2 * D ≤ R).card

/-- Closed-form evaluation `partialEraseCount q D = 2 ^ q - 2 * D`. -/
@[simp, grind =]
theorem partialEraseCount_eq (q D : ℕ) : partialEraseCount q D = 2 ^ q - 2 * D := by
  have hf : ((Finset.range (2 ^ q)).filter fun R ↦ 2 * D ≤ R) = Finset.Ico (2 * D) (2 ^ q) := by
    ext R; simp [Finset.mem_Ico, and_comm]
  rw [partialEraseCount, hf, Nat.card_Ico]

/-- Probability $\Pr(R \ge 2D) = \frac{\max(0, 2^q - 2D)}{2^q}$ that a bit with DRS $D$ is
erased. -/
noncomputable def partialEraseProb (q D : ℕ) : ℝ := (partialEraseCount q D : ℝ) / (2 ^ q : ℝ)

/-- Partial-erasure probability is antitone in the bit reliability score $D$. -/
theorem antitone_partialEraseProb (q : ℕ) : Antitone (partialEraseProb q) := fun _ _ hle ↦ by
  simp only [partialEraseProb, partialEraseCount_eq]
  exact div_le_div_of_nonneg_right
    (by exact_mod_cast Nat.sub_le_sub_left (Nat.mul_le_mul_left 2 hle) (2 ^ q)) (by positivity)

/-- Minimum reliability score $D = 0$ yields partial-erasure probability $1$. -/
@[simp]
theorem partialEraseProb_zero (q : ℕ) : partialEraseProb q 0 = 1 := by
  simp only [partialEraseProb, partialEraseCount_eq, mul_zero, Nat.sub_zero, Nat.cast_pow,
    Nat.cast_ofNat]; exact div_self (by positivity)

/-- Any bit with $2 D \ge 2^q$ is preserved with probability $1$ (erased with probability $0$). -/
theorem partialEraseProb_eq_zero_of_le {q D : ℕ} (hD : 2 ^ q ≤ 2 * D) :
    partialEraseProb q D = 0 := by simp [partialEraseProb, partialEraseCount_eq,
      Nat.sub_eq_zero_of_le hD]

/-- Ternary-array intersection bit-flipping operator. -/
def flipIntersectionTernary (Mr Mc : Finset (Fin n)) (z : Fin n × Fin n → Option (ZMod 2)) :
    Fin n × Fin n → Option (ZMod 2) :=
  fun p ↦ if p.1 ∈ Mr ∧ p.2 ∈ Mc then (z p).map (· + 1) else z p

/-- On `some ∘ y`, `flipIntersectionTernary` agrees with `some ∘ flipIntersection Mr Mc y`. -/
theorem flipIntersectionTernary_some (Mr Mc : Finset (Fin n)) (y : Fin n × Fin n → ZMod 2) :
    flipIntersectionTernary Mr Mc (fun p ↦ some (y p)) =
      fun p ↦ some (flipIntersection Mr Mc y p) := by
  ext p; dsimp only [flipIntersectionTernary]; rw [flipIntersection_apply]; split_ifs <;> rfl

/-- Ternary-array soft-aided partial-erasure operator. -/
def applyPartialErasureTernary (Mr Mc : Finset (Fin n)) (R D : Fin n × Fin n → ℕ)
    (z : Fin n × Fin n → Option (ZMod 2)) : Fin n × Fin n → Option (ZMod 2) :=
  fun p ↦ if p.1 ∈ Mr ∧ p.2 ∈ Mc ∧ shouldPartialErase (R p) (D p) then none else z p

/-- Restricted row iEaED sweep updating only rows in $\mathcal{M}_{\mathrm{r}}$ via component
`eaedStep` with miscorrection detection disabled (`useMD = false`). -/
noncomputable def ieaedRowSweepRestricted (C : Set (Fin n → ZMod 2)) (t dmin Jmax : ℕ)
    (Mr : Finset (Fin n)) (Pr : Fin n → ℕ → Fin n → ZMod 2) (D : Fin n × Fin n → ℕ)
    (z : Fin n × Fin n → Option (ZMod 2)) : Fin n × Fin n → Option (ZMod 2) :=
  fun p ↦
    if p.1 ∈ Mr then
      let row := fun j ↦ z (p.1, j)
      (eaedStep C t dmin false (fun j ↦ D (p.1, j)) 0 0
        (eaedPatternsFromPairs Jmax row ((List.range (max 1 Jmax)).map (Pr p.1))) row).1 p.2
    else z p

/-- Restricted column iEaED sweep updating only columns in $\mathcal{M}_{\mathrm{c}}$ via component
`eaedStep` with miscorrection detection disabled (`useMD = false`). -/
noncomputable def ieaedColSweepRestricted (C : Set (Fin n → ZMod 2)) (t dmin Jmax : ℕ)
    (Mc : Finset (Fin n)) (Pc : Fin n → ℕ → Fin n → ZMod 2) (D : Fin n × Fin n → ℕ)
    (z : Fin n × Fin n → Option (ZMod 2)) : Fin n × Fin n → Option (ZMod 2) :=
  fun p ↦
    if p.2 ∈ Mc then
      let col := fun i ↦ z (i, p.2)
      (eaedStep C t dmin false (fun i ↦ D (i, p.2)) 0 0
        (eaedPatternsFromPairs Jmax col ((List.range (max 1 Jmax)).map (Pc p.2))) col).1 p.1
    else z p

/-- One restricted iEaED iteration updating rows in $\mathcal{M}_{\mathrm{r}}$ then columns in
$\mathcal{M}_{\mathrm{c}}$ (`useMD = false`, Algorithm 6 Line 20). -/
noncomputable def ieaedStepRestricted (C : Set (Fin n → ZMod 2)) (t dmin Jmax : ℕ)
    (Mr Mc : Finset (Fin n)) (Pr Pc : Fin n → ℕ → Fin n → ZMod 2) (D : Fin n × Fin n → ℕ)
    (z : Fin n × Fin n → Option (ZMod 2)) : Fin n × Fin n → Option (ZMod 2) :=
  ieaedColSweepRestricted C t dmin Jmax Mc Pc D
    (ieaedRowSweepRestricted C t dmin Jmax Mr Pr D z)

/-- One regular iEaED iteration updating all rows then all columns (`useMD = false`, Algorithm 6
Line 21). -/
noncomputable def ieaedStep (C : Set (Fin n → ZMod 2)) (t dmin Jmax : ℕ)
    (Pr Pc : Fin n → ℕ → Fin n → ZMod 2) (D : Fin n × Fin n → ℕ)
    (z : Fin n × Fin n → Option (ZMod 2)) : Fin n × Fin n → Option (ZMod 2) :=
  ieaedStepRestricted C t dmin Jmax Finset.univ Finset.univ Pr Pc D z

private lemma eaedStep_some_range (C : Set (Fin n → ZMod 2)) (t dmin Jmax : ℕ)
    (D : Fin n → ℕ) (f : ℕ → Fin n → ZMod 2) (r : Fin n → ZMod 2) :
    (eaedStep C t dmin false D 0 0
      (eaedPatternsFromPairs Jmax (fun k ↦ some (r k)) ((List.range (max 1 Jmax)).map f))
      (fun k ↦ some (r k))).1 = fun k ↦ some (bdd C t r k) := by
  have hpos : max 1 Jmax = (max 1 Jmax - 1) + 1 := by omega
  have htake : ((List.range (max 1 Jmax)).map f).take 1 = [f 0] := by
    rw [hpos, List.range_succ_eq_map]; rfl
  rw [eaedPatternsFromPairs_def, erasureCount_some, eaedListSize_zero, htake,
    expandPatternPairs_of_erasureCount_eq_zero (erasureCount_some r),
    eaedStep_eq_bdd_of_erasureFree]

/-- Syndrome-failed row check nodes of a ternary array `z`. -/
noncomputable def failedRowCNsTernary (C : Set (Fin n → ZMod 2))
    (z : Fin n × Fin n → Option (ZMod 2)) : Finset (Fin n) := by
  classical exact Finset.univ.filter fun i ↦ ¬ ∃ c ∈ C, (fun j ↦ z (i, j)) = fun j ↦ some (c j)

/-- Syndrome-failed column check nodes of a ternary array `z`. -/
noncomputable def failedColCNsTernary (C : Set (Fin n → ZMod 2))
    (z : Fin n × Fin n → Option (ZMod 2)) : Finset (Fin n) := by
  classical exact Finset.univ.filter fun j ↦ ¬ ∃ c ∈ C, (fun i ↦ z (i, j)) = fun i ↦ some (c i)

/-- An erasure-free valid product codeword `some ∘ x` has no failed row or column CNs. -/
theorem failedCNsTernary_some_eq_empty_of_mem_productCode {C : LinearCode (ZMod 2) (Fin n)}
    {x : Fin n × Fin n → ZMod 2} (hx : x ∈ productCode C) :
    failedRowCNsTernary (C : Set (Fin n → ZMod 2)) (fun p ↦ some (x p)) = ∅ ∧
      failedColCNsTernary (C : Set (Fin n → ZMod 2)) (fun p ↦ some (x p)) = ∅ := by
  classical
  refine ⟨?_, ?_⟩
  · ext i; simp only [failedRowCNsTernary, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.notMem_empty, iff_false, not_not]
    exact ⟨fun j ↦ x (i, j), (mem_productCode_iff.mp hx).1 i, rfl⟩
  · ext j; simp only [failedColCNsTernary, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.notMem_empty, iff_false, not_not]
    exact ⟨fun i ↦ x (i, j), (mem_productCode_iff.mp hx).2 j, rfl⟩

/-- One post-processing round (Algorithm 6, Lines 13–21): skip check, flip or soft-aided partial
erasure on `Mr ×ˢ Mc`, restricted iEaED iteration on `Mr`/`Mc`, and regular iEaED iteration. -/
noncomputable def postProcessRound (C : Set (Fin n → ZMod 2)) (t dmin Jmax : ℕ)
    (Mr Mc : Finset (Fin n)) (P : Fin 4 → Fin n → ℕ → Fin n → ZMod 2)
    (R D : Fin n × Fin n → ℕ) (z : Fin n × Fin n → Option (ZMod 2)) :
    Fin n × Fin n → Option (ZMod 2) :=
  if shouldSkipPostProcessing dmin Mr.card Mc.card then z
  else
    let zMod :=
      if useFlipBranch dmin Mr.card Mc.card then flipIntersectionTernary Mr Mc z
      else applyPartialErasureTernary Mr Mc R D z
    ieaedStep C t dmin Jmax (P 2) (P 3) D
      (ieaedStepRestricted C t dmin Jmax Mr Mc (P 0) (P 1) D zMod)

/-- Complete two-round soft-aided post-processing procedure (Algorithm 6) on a hard-decision array
`y`, returning `some ∘ yProbe` immediately on probing convergence (Lines 3–5) or Round-1 skip
(Lines 13–14). -/
noncomputable def postProcessTwoRounds (C : Set (Fin n → ZMod 2)) (t dmin Jmax : ℕ)
    (Fr Fc : Fin n → Finset (Fin n)) (P₁ P₂ : Fin 4 → Fin n → ℕ → Fin n → ZMod 2)
    (R₁ R₂ D : Fin n × Fin n → ℕ) (y : Fin n × Fin n → ZMod 2) :
    Fin n × Fin n → Option (ZMod 2) :=
  let yRow := ibddRowSweep C t y
  let yProbe := ibddColSweep C t yRow
  let Mr₀ := probingIbddMarkedRows C t y
  let Mc₀ := probingIbddMarkedCols C t yRow
  if Mr₀ = ∅ ∧ Mc₀ = ∅ then fun p ↦ some (yProbe p)
  else
    let Mr₁ := enlargeMarkedRows Mr₀ Mc₀ Fr
    let Mc₁ := enlargeMarkedCols Mr₁ Mc₀ Fc
    if shouldSkipPostProcessing dmin Mr₁.card Mc₁.card then fun p ↦ some (yProbe p)
    else
      let z₁ := postProcessRound C t dmin Jmax Mr₁ Mc₁ P₁ R₁ D (fun p ↦ some (yProbe p))
      postProcessRound C t dmin Jmax
        (failedRowCNsTernary C z₁) (failedColCNsTernary C z₁) P₂ R₂ D z₁

/-- Round-1 skip early return (Algorithm 6, Lines 13–14): when the enlarged marked sets satisfy
`shouldSkipPostProcessing`, `postProcessTwoRounds` returns `some ∘ yProbe` immediately without
entering Round 2. -/
theorem postProcessTwoRounds_of_shouldSkipPostProcessing
    (C : Set (Fin n → ZMod 2)) (t dmin Jmax : ℕ)
    (Fr Fc : Fin n → Finset (Fin n)) (P₁ P₂ : Fin 4 → Fin n → ℕ → Fin n → ZMod 2)
    (R₁ R₂ D : Fin n × Fin n → ℕ) (y : Fin n × Fin n → ZMod 2)
    (hskip : shouldSkipPostProcessing dmin
      (enlargeMarkedRows (probingIbddMarkedRows C t y)
        (probingIbddMarkedCols C t (ibddRowSweep C t y)) Fr).card
      (enlargeMarkedCols
        (enlargeMarkedRows (probingIbddMarkedRows C t y)
          (probingIbddMarkedCols C t (ibddRowSweep C t y)) Fr)
        (probingIbddMarkedCols C t (ibddRowSweep C t y)) Fc).card) :
    postProcessTwoRounds C t dmin Jmax Fr Fc P₁ P₂ R₁ R₂ D y =
      fun p ↦ some (ibddColSweep C t (ibddRowSweep C t y) p) := by
  simp only [postProcessTwoRounds, hskip, ↓reduceIte]; split_ifs <;> rfl

/-- End-to-end recovery guarantee for two-round soft-aided post-processing on small error-only
stall patterns: for $d_{\mathrm{min}} = 2t + 2 \le d_{\mathrm{min}}(C)$, any stalled nonempty
error-only stall pattern with $|\mathcal{S}| < (t + 1) d_{\mathrm{min}}$ does not skip, enters the
deterministic flip branch, and recovers `fun p ↦ some (x p)`. -/
theorem postProcessTwoRounds_eq_some_of_smallStallPattern
    {C : LinearCode (ZMod 2) (Fin n)} {t dmin : ℕ} (Jmax : ℕ)
    (hdmin : dmin = 2 * t + 2) (hd : dmin ≤ (C : Set (Fin n → ZMod 2)).hammingMinDist)
    {x y : Fin n × Fin n → ZMod 2} (hx : x ∈ productCode C)
    (hne : (errorPositions2D x y).Nonempty)
    (hstall : IsErrorOnlyStallPattern t (errorPositions2D x y))
    (hcard : (errorPositions2D x y).card < (t + 1) * dmin)
    (hrow_stall : ibddRowSweep (C : Set (Fin n → ZMod 2)) t y = y)
    (hcol_stall : ibddColSweep (C : Set (Fin n → ZMod 2)) t y = y)
    (Fr Fc : Fin n → Finset (Fin n)) (P₁ P₂ : Fin 4 → Fin n → ℕ → Fin n → ZMod 2)
    (R₁ R₂ D : Fin n × Fin n → ℕ) :
    let Mr := failedRowCNs (C : Set (Fin n → ZMod 2)) y
    let Mc := failedColCNs (C : Set (Fin n → ZMod 2)) y
    ¬ shouldSkipPostProcessing dmin Mr.card Mc.card ∧
      useFlipBranch dmin Mr.card Mc.card ∧
      postProcessTwoRounds (C : Set (Fin n → ZMod 2)) t dmin Jmax Fr Fc P₁ P₂ R₁ R₂ D y =
        fun p ↦ some (x p) := by
  intro Mr Mc
  have hd_bdd : 2 * t + 1 ≤ (C : Set (Fin n → ZMod 2)).hammingMinDist := by omega
  have hdpos : 0 < dmin := by omega
  obtain ⟨hMr, hMc⟩ := failedCNs_eq_involved_of_card_lt hd hx hstall hcard
  have hmax := max_involved_lt_dmin_of_card_lt hstall hcard
  have hK_lt : Mr.card < dmin := (show Mr = _ from hMr) ▸ lt_of_le_of_lt (le_max_left _ _) hmax
  have hL_lt : Mc.card < dmin := (show Mc = _ from hMc) ▸ lt_of_le_of_lt (le_max_right _ _) hmax
  have hflip : useFlipBranch dmin Mr.card Mc.card := Or.inl hK_lt
  have hnoskip := not_shouldSkipPostProcessing_of_useFlipBranch hflip
  refine ⟨hnoskip, hflip, ?_⟩
  obtain ⟨⟨i₀, j₀⟩, hp₀⟩ := hne
  have hMr_ne : Mr.Nonempty :=
    (show Mr = _ from hMr) ▸ ⟨i₀, mem_involvedRows_iff.mpr ⟨j₀, mem_rowSlice_iff.mpr hp₀⟩⟩
  have hMc_ne : Mc.Nonempty :=
    (show Mc = _ from hMc) ▸ ⟨j₀, mem_involvedCols_iff.mpr ⟨i₀, mem_colSlice_iff.mpr hp₀⟩⟩
  have hsub : errorPositions2D x y ⊆ Mr ×ˢ Mc :=
    (show Mr = _ from hMr) ▸ (show Mc = _ from hMc) ▸ subset_involvedRows_product_involvedCols _
  have hz₁_row : ieaedRowSweepRestricted (C : Set (Fin n → ZMod 2)) t dmin Jmax Mr (P₁ 0) D
      (flipIntersectionTernary Mr Mc (fun p ↦ some (y p))) = fun p ↦ some (x p) := by
    rw [flipIntersectionTernary_some]; funext ⟨i, j⟩; dsimp only [ieaedRowSweepRestricted]
    by_cases hi : i ∈ Mr
    · simp only [hi, ↓reduceIte, eaedStep_some_range]
      have hri := hstall.1 i (hMr ▸ hi)
      have hdist : hammingDist (fun k ↦ flipIntersection Mr Mc y (i, k))
          (fun k ↦ x (i, k)) ≤ t := by rw [hammingDist_row_flipIntersection_eq hsub hi]; omega
      have hbdd := bdd_eq_of_mem_of_hammingDist_le hd_bdd ((mem_productCode_iff.mp hx).1 i) hdist
      exact congrArg some (congrFun hbdd j)
    · simp only [hi, ↓reduceIte]
      exact congrArg some (congrFun (row_flipIntersection_eq_of_not_mem hsub hi) j)
  have hrow_fix (Mr' : Finset (Fin n)) (Pr : Fin n → ℕ → Fin n → ZMod 2) :
      ieaedRowSweepRestricted (C : Set (Fin n → ZMod 2)) t dmin Jmax Mr' Pr D
        (fun p ↦ some (x p)) = fun p ↦ some (x p) := by
    funext ⟨i, j⟩; dsimp only [ieaedRowSweepRestricted]; split_ifs
    · rw [eaedStep_some_range]
      exact congrArg some (congrFun (bdd_eq_of_mem_of_hammingDist_le hd_bdd
        ((mem_productCode_iff.mp hx).1 i) (by simp)) j)
    · rfl
  have hcol_fix (Mc' : Finset (Fin n)) (Pc : Fin n → ℕ → Fin n → ZMod 2) :
      ieaedColSweepRestricted (C : Set (Fin n → ZMod 2)) t dmin Jmax Mc' Pc D
        (fun p ↦ some (x p)) = fun p ↦ some (x p) := by
    funext ⟨i, j⟩; dsimp only [ieaedColSweepRestricted]; split_ifs
    · rw [eaedStep_some_range]
      exact congrArg some (congrFun (bdd_eq_of_mem_of_hammingDist_le hd_bdd
        ((mem_productCode_iff.mp hx).2 j) (by simp)) i)
    · rfl
  have hz₁ : postProcessRound (C : Set (Fin n → ZMod 2)) t dmin Jmax Mr Mc P₁ R₁ D
      (fun p ↦ some (y p)) = fun p ↦ some (x p) := by
    dsimp only [postProcessRound, ieaedStep, ieaedStepRestricted]
    simp only [hnoskip, ↓reduceIte, hflip, hz₁_row, hcol_fix, hrow_fix]
  have hz₂ : postProcessRound (C : Set (Fin n → ZMod 2)) t dmin Jmax ∅ ∅ P₂ R₂ D
      (fun p ↦ some (x p)) = fun p ↦ some (x p) := by
    have hns0 : ¬ shouldSkipPostProcessing dmin 0 0 := by rw [shouldSkipPostProcessing_iff]; omega
    have hfl0 : useFlipBranch dmin 0 0 := Or.inl hdpos
    have hflip0 : flipIntersectionTernary (∅ : Finset (Fin n)) ∅ (fun p ↦ some (x p)) =
        fun p ↦ some (x p) := by funext p; simp [flipIntersectionTernary]
    dsimp only [postProcessRound, ieaedStep, ieaedStepRestricted]
    simp only [Finset.card_empty, hns0, ↓reduceIte, hfl0, hflip0, hrow_fix, hcol_fix]
  dsimp only [postProcessTwoRounds]
  rw [hrow_stall, hcol_stall, probingIbddMarkedRows_eq_failedRowCNs hd_bdd y,
    probingIbddMarkedCols_eq_failedColCNs hd_bdd y]
  have hne0 : ¬ (Mr = ∅ ∧ Mc = ∅) := fun h ↦ hMr_ne.ne_empty h.1
  simp only [show failedRowCNs (C : Set (Fin n → ZMod 2)) y = Mr from rfl,
    show failedColCNs (C : Set (Fin n → ZMod 2)) y = Mc from rfl, hne0, ↓reduceIte,
    enlargeMarkedRows_of_nonempty hMr_ne, enlargeMarkedCols_of_nonempty hMc_ne, hnoskip, hz₁]
  obtain ⟨hfr0, hfc0⟩ := failedCNsTernary_some_eq_empty_of_mem_productCode hx
  rw [hfr0, hfc0, hz₂]

end SoftAidedPostProcessing

/-! ### Section VII-C: Rejection-Sampling Evaluation and Zero-Count Poisson Confidence Bound -/

section RejectionSamplingAndPoissonBound

/-- Conditioned hard-decision error event $\psi(\mu(x) + r) \neq x$ for rejection sampling. -/
def isHardDecisionError (x : ZMod 2) (r : ℝ) : Prop := hardDecision (bpskMod x + r) ≠ x

/-- For $x = 0$, a hard-decision error occurs if and only if $r < -1$. -/
@[simp, grind =]
theorem isHardDecisionError_zero_iff (r : ℝ) : isHardDecisionError 0 r ↔ r < -1 := by
  dsimp only [isHardDecisionError]; rw [bpskMod_zero, hardDecision_def]; split_ifs with h
  · simp [not_lt.mpr (by linarith : -1 ≤ r)]
  · exact iff_of_true (by decide) (by linarith)

/-- For $x = 1$, a hard-decision error occurs if and only if $1 \le r$. -/
@[simp, grind =]
theorem isHardDecisionError_one_iff (r : ℝ) : isHardDecisionError 1 r ↔ 1 ≤ r := by
  dsimp only [isHardDecisionError]; rw [bpskMod_one, hardDecision_def]; split_ifs with h
  · exact iff_of_true (by decide) (by linarith)
  · simp [not_le.mpr (by linarith : r < 1)]

/-- Rejection-sampling acceptance probability under $r \sim \mathcal{N}(0, \sigma^2)$ ($\sigma > 0$)
equals `bscCrossoverProb σ` for every $x \in \mathbb{F}_2$. -/
theorem measureReal_isHardDecisionError_eq_bscCrossoverProb {σ : ℝ} (x : ZMod 2) (hσ : 0 < σ) :
    (gaussianReal 0 (awgnStdVar σ)).real {r : ℝ | isHardDecisionError x r} = bscCrossoverProb σ :=
  measureReal_hardDecision_ne_eq_bscCrossoverProb x hσ

/-- Rejection-sampling acceptance probability is strictly positive for $\sigma > 0$. -/
theorem measureReal_isHardDecisionError_pos {σ : ℝ} (x : ZMod 2) (hσ : 0 < σ) :
    0 < (gaussianReal 0 (awgnStdVar σ)).real {r : ℝ | isHardDecisionError x r} := by
  rw [measureReal_isHardDecisionError_eq_bscCrossoverProb x hσ]; exact bscCrossoverProb_pos σ

/-- One-sided $(1 - \alpha)$ zero-count Poisson BER upper bound
$\frac{(-\ln \alpha) \cdot e_{\mathrm{event}}}{N \cdot M_{\mathrm{blocks}}}$. -/
noncomputable def zeroCountPoissonBerBound (α errBitsPerEvent blockLength numBlocks : ℝ) : ℝ :=
  (-Real.log α) * errBitsPerEvent / (blockLength * numBlocks)

/-- For $0 < \alpha < 1$ and positive parameters, `zeroCountPoissonBerBound` is positive. -/
theorem zeroCountPoissonBerBound_pos {α errBitsPerEvent blockLength numBlocks : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (herr : 0 < errBitsPerEvent)
    (hN : 0 < blockLength) (hM : 0 < numBlocks) :
    0 < zeroCountPoissonBerBound α errBitsPerEvent blockLength numBlocks := by
  dsimp only [zeroCountPoissonBerBound]
  have : 0 < -Real.log α := neg_pos.mpr (Real.log_neg hα₀ hα₁); positivity

/-- One-sided zero-count Poisson confidence bound on `ProbabilityTheory.poissonMeasure`:
$\Pr_{N \sim \mathrm{Po}(r)}(N = 0) \ge \alpha \iff r \le -\ln \alpha$ for $\alpha > 0$. -/
theorem le_neg_log_iff_poissonMeasure_singleton_zero_ge (r : NNReal) {α : ℝ} (hα : 0 < α) :
    (poissonMeasure r).real {0} ≥ α ↔ (r : ℝ) ≤ -Real.log α := by
  rw [TauCeti.Probability.poissonMeasure_real_singleton_zero, ge_iff_le]
  nth_rw 1 [← Real.exp_log hα]; rw [Real.exp_le_exp]
  constructor <;> intro h <;> linarith

/-- **Zero-count Poisson expected-BER upper bound**: if the event count follows `poissonMeasure r`
with $\Pr(N = 0) \ge \alpha$ ($\alpha > 0$), then the expected BER is bounded above by
`zeroCountPoissonBerBound α errBitsPerEvent blockLength numBlocks`. -/
theorem expected_ber_le_zeroCountPoissonBerBound {r : NNReal}
    {α errBitsPerEvent blockLength numBlocks : ℝ}
    (hα : 0 < α) (hzero : (poissonMeasure r).real {0} ≥ α)
    (herr : 0 ≤ errBitsPerEvent) (hN : 0 < blockLength) (hM : 0 < numBlocks) :
    (∫ n : ℕ, (n : ℝ) ∂poissonMeasure r) * errBitsPerEvent / (blockLength * numBlocks) ≤
      zeroCountPoissonBerBound α errBitsPerEvent blockLength numBlocks := by
  rw [TauCeti.Probability.integral_natCast_poissonMeasure, zeroCountPoissonBerBound]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right ((le_neg_log_iff_poissonMeasure_singleton_zero_ge r hα).mp hzero)
      herr) (by positivity)

private lemma log_twenty_bounds : (2995 : ℝ) / 1000 < Real.log 20 ∧ Real.log 20 < 3 := by
  have hexp3 : Real.exp (3 : ℝ) = Real.exp 1 ^ 3 := by
    rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, Real.exp_add, Real.exp_add]; ring
  refine ⟨?_, ?_⟩
  · rw [Real.lt_log_iff_exp_lt (by norm_num), show (2995 : ℝ) / 1000 = 3 - 1 / 200 by norm_num,
      Real.exp_sub, hexp3, div_lt_iff₀ (Real.exp_pos _)]
    have hnum := pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by norm_num : 3 ≠ 0)
    linarith [Real.add_one_le_exp ((1 : ℝ) / 200)]
  · rw [Real.log_lt_iff_lt_exp (by norm_num), hexp3]
    have hpow := pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by norm_num : 3 ≠ 0)
    linarith [show (20 : ℝ) < (2.7182818283 : ℝ) ^ 3 by norm_num]

/-- Numerical verification of the $95\%$ one-sided zero-count Poisson BER upper bound at
$\alpha = 1/20$, $e_{\mathrm{event}} = 36$, $N = 65536$,
$M_{\mathrm{blocks}} = 1.5503 \times 10^{11}$. -/
theorem zeroCountPoissonBerBound_ebch256_bounds :
    1.06 * (10 : ℝ) ^ (-14 : ℤ) < zeroCountPoissonBerBound (1 / 20) 36 65536 (15503 * 10 ^ 7) ∧
      zeroCountPoissonBerBound (1 / 20) 36 65536 (15503 * 10 ^ 7) <
        1.07 * (10 : ℝ) ^ (-14 : ℤ) := by
  have hlog : -Real.log ((1 : ℝ) / 20) = Real.log 20 := by rw [one_div, Real.log_inv, neg_neg]
  obtain ⟨hlow, hhigh⟩ := log_twenty_bounds; rw [zeroCountPoissonBerBound, hlog]
  constructor <;> norm_num at hlow hhigh ⊢ <;> linarith

end RejectionSamplingAndPoissonBound

section ConcreteEBCHWitnesses

/-- General stalling lemma for minimum $(t + 1) \times (t + 1)$ error-only stall patterns when
$2t + 2 \le d_{\mathrm{min}}(C)$: flipping $R \times M_{\mathrm{c}}$ on `x ∈ productCode C`
leaves `ibddRowSweep`, `ibddColSweep`, and `ibddStep` unchanged. -/
theorem ibdd_stalls_of_product_grid {n t : ℕ} {C : LinearCode (ZMod 2) (Fin n)}
    (hd : 2 * t + 2 ≤ (C : Set (Fin n → ZMod 2)).hammingMinDist)
    {x : Fin n × Fin n → ZMod 2} (hx : x ∈ productCode C)
    {R Mc : Finset (Fin n)} (hR : R.card = t + 1) (hMc : Mc.card = t + 1) :
    let y := flipIntersection R Mc x
    errorPositions2D x y = R ×ˢ Mc ∧ ibddRowSweep (C : Set (Fin n → ZMod 2)) t y = y ∧
      ibddColSweep (C : Set (Fin n → ZMod 2)) t y = y ∧
      ibddStep (C : Set (Fin n → ZMod 2)) t y = y := by
  intro y
  have herr : errorPositions2D x y = R ×ˢ Mc := by
    ext ⟨i, j⟩; simp only [mem_errorPositions2D_iff, y, flipIntersection_apply, Finset.mem_product]
    split_ifs with h
    · exact iff_of_true (by generalize x (i, j) = a; revert a; decide) h
    · exact iff_of_false (not_not.mpr rfl) h
  have hstall : IsErrorOnlyStallPattern t (errorPositions2D x y) :=
    herr ▸ (isMinErrorOnlyStallPattern_product hR hMc).1
  have hnomisc {u v : Fin n → ZMod 2} (hu : u ∈ C) (huv : hammingDist v u ≤ t + 1) :
      ¬ isBddMiscorrection (C : Set (Fin n → ZMod 2)) t u v := fun ⟨c, hc, hne, _⟩ ↦ by
    have := hd.trans (Set.hammingMinDist_le hu hc hne.symm)
    have := hammingDist_triangle u v c; rw [hammingDist_comm u v] at this; omega
  have hrow_eq : ibddRowSweep (C : Set (Fin n → ZMod 2)) t y = y := by
    funext ⟨i, j⟩; rw [ibddRowSweep_apply]; dsimp only
    refine congrFun (bdd_row_eq_self_of_isErrorOnlyStallPattern hx hstall
      (hnomisc ((mem_productCode_iff.mp hx).1 i) ?_)) j
    rw [← card_rowSlice_errorPositions2D, herr]
    have hs : rowSlice (R ×ˢ Mc) i = if i ∈ R then Mc else ∅ := by
      ext k; by_cases hi : i ∈ R <;> simp [mem_rowSlice_iff, hi]
    rw [hs]; split_ifs <;> simp [hMc]
  have hcol_eq : ibddColSweep (C : Set (Fin n → ZMod 2)) t y = y := by
    funext ⟨i, j⟩; rw [ibddColSweep_apply]; dsimp only
    refine congrFun (bdd_col_eq_self_of_isErrorOnlyStallPattern hx hstall
      (hnomisc ((mem_productCode_iff.mp hx).2 j) ?_)) i
    rw [← card_colSlice_errorPositions2D, herr]
    have hs : colSlice (R ×ˢ Mc) j = if j ∈ Mc then R else ∅ := by
      ext k; by_cases hj : j ∈ Mc <;> simp [mem_colSlice_iff, hj]
    rw [hs]; split_ifs <;> simp [hR]
  exact ⟨herr, hrow_eq, hcol_eq, by rw [ibddStep_def, hrow_eq, hcol_eq]⟩

private lemma ebch_witness_of_product_grid {n t dmin : ℕ} (Jmax : ℕ)
    {C : LinearCode (ZMod 2) (Fin n)}
    (hdmin : dmin = 2 * t + 2) (hd : dmin ≤ (C : Set (Fin n → ZMod 2)).hammingMinDist)
    {x₀ : Fin n × Fin n → ZMod 2} (hx₀ : x₀ ∈ productCode C) (hx₀_ne : x₀ ≠ 0)
    {R Mc : Finset (Fin n)} (hR : R.card = t + 1) (hMc : Mc.card = t + 1)
    (Fr Fc : Fin n → Finset (Fin n)) (P₁ P₂ : Fin 4 → Fin n → ℕ → Fin n → ZMod 2)
    (R₁ R₂ D : Fin n × Fin n → ℕ) :
    let y₀ := flipIntersection R Mc x₀
    let Mr := failedRowCNs (C : Set (Fin n → ZMod 2)) y₀
    let Mc' := failedColCNs (C : Set (Fin n → ZMod 2)) y₀
    x₀ ∈ productCode C ∧ x₀ ≠ 0 ∧
      ibddStep (C : Set (Fin n → ZMod 2)) t y₀ = y₀ ∧
      IsErrorOnlyStallPattern t (errorPositions2D x₀ y₀) ∧
      NoUndetectableComponentErrors (C : Set (Fin n → ZMod 2)) x₀ y₀ ∧
      Mr.card ≤ 2 * t + 1 ∧ Mc'.card ≤ 2 * t + 1 ∧
      ibddRowSweep (C : Set (Fin n → ZMod 2)) t (flipIntersection Mr Mc' y₀) = x₀ ∧
      forneyRowSweep (C : Set (Fin n → ZMod 2)) dmin (eraseIntersection Mr Mc' y₀) =
        (fun p ↦ some (x₀ p)) ∧
      postProcessTwoRounds (C : Set (Fin n → ZMod 2)) t dmin Jmax Fr Fc P₁ P₂ R₁ R₂ D y₀ =
        (fun p ↦ some (x₀ p)) := by
  intro y₀ Mr Mc'
  obtain ⟨herr, hrow_st, hcol_st, hstep_st⟩ := ibdd_stalls_of_product_grid (by omega) hx₀ hR hMc
  have hstall : IsErrorOnlyStallPattern t (errorPositions2D x₀ y₀) := by
    rw [herr]; exact (isMinErrorOnlyStallPattern_product hR hMc).1
  have hne : (errorPositions2D x₀ y₀).Nonempty := by
    rw [herr]
    exact Finset.Nonempty.product (Finset.card_pos.mp (by omega)) (Finset.card_pos.mp (by omega))
  have hcard : (errorPositions2D x₀ y₀).card < (t + 1) * dmin := by
    rw [herr, Finset.card_product, hR, hMc, hdmin]; nlinarith
  obtain ⟨hno, hMr, hMc', hflipR, _, heraseR, _⟩ :=
    smallStallPattern_unconditional_recovery hdmin hd hx₀ hstall hcard
  obtain ⟨_, _, hpp⟩ := postProcessTwoRounds_eq_some_of_smallStallPattern Jmax hdmin hd hx₀ hne
    hstall hcard hrow_st hcol_st Fr Fc P₁ P₂ R₁ R₂ D
  exact ⟨hx₀, hx₀_ne, hstep_st, hstall, hno, hMr, hMc', hflipR, heraseR, hpp⟩

private lemma isEven_reindex {ι κ : Type*} [Fintype ι] [Fintype κ]
    {C : LinearCode (ZMod 2) ι} (e : κ ≃ ι) (hC : BinaryCode.IsEven C) :
    BinaryCode.IsEven (reindex C e) := by
  rw [BinaryCode.isEven_iff]
  intro x hx; obtain ⟨w, hw, hwx⟩ := mem_reindex.mp hx
  rw [show x = w ∘ e from funext fun j ↦ (hwx j).symm, e.hammingNorm_comp]
  exact BinaryCode.isEven_iff.mp hC w hw

/-- Explicit coordinate bijection `Fin 8 ≃ (Fin 3 → ZMod 2)` via binary expansion. -/
def fin8EquivBitVec3 : Fin 8 ≃ (Fin 3 → ZMod 2) where
  toFun k i := ((k.1 / 2 ^ i.1) % 2 : ℕ)
  invFun v := ⟨(v 0).val + 2 * (v 1).val + 4 * (v 2).val, by
    have := ZMod.val_lt (v 0); have := ZMod.val_lt (v 1); have := ZMod.val_lt (v 2); omega⟩
  left_inv := by decide
  right_inv := by decide

/-- The $[8, 4, 4]$ eBCH component code ($t = 1$) on `Fin 8`, reindexed from
`TauCeti.extendedBinaryHammingCode 3`. -/
noncomputable def ebch8Code : LinearCode (ZMod 2) (Fin 8) :=
  reindex (extendedBinaryHammingCode 3) fin8EquivBitVec3

/-- Parameters and evenness of `ebch8Code`: $[8, 4, 4]$ even code with
$d_{\mathrm{min}} = 4 = \mathrm{ebchDesignedDist}\,1$. -/
theorem ebch8Code_parameters :
    Module.finrank (ZMod 2) ebch8Code = 4 ∧
      (ebch8Code : Set (Fin 8 → ZMod 2)).hammingMinDist = ebchDesignedDist 1 ∧
      BinaryCode.IsEven ebch8Code :=
  ⟨by rw [ebch8Code, finrank_reindex, finrank_extendedBinaryHammingCode]; decide,
    by rw [ebch8Code, hammingMinDist_reindex,
      hammingMinDist_extendedBinaryHammingCode (by decide), ebchDesignedDist_def],
    isEven_reindex fin8EquivBitVec3 (isEven_extendedBinaryHammingCode 3)⟩

/-- The product code `productCode ebch8Code` has exact parameters $[64, 16, 16]$. -/
theorem ebch8_productCode_parameters :
    Fintype.card (Fin 8 × Fin 8) = 64 ∧
      Module.finrank (ZMod 2) (productCode ebch8Code) = 16 ∧
      (productCode ebch8Code : Set (Fin 8 × Fin 8 → ZMod 2)).hammingMinDist = 16 := by
  obtain ⟨hdim, hdist, _⟩ := ebch8Code_parameters
  obtain ⟨hN, hK, hD⟩ := productCode_parameters
    (fun hbot : ebch8Code = ⊥ ↦ by rw [hbot, finrank_bot] at hdim; omega)
  rw [hdim] at hK; rw [hdist, ebchDesignedDist_def] at hD; exact ⟨hN, hK, hD⟩

/-- Concrete weight-4 codeword of `ebch8Code` supported on `{0, 1, 2, 3}`. -/
def ebch8Word : Fin 8 → ZMod 2 := fun j ↦ if j.1 < 4 then 1 else 0

/-- `ebch8Word` is a nonzero codeword of `ebch8Code`. -/
theorem ebch8Word_mem_and_ne_zero : ebch8Word ∈ ebch8Code ∧ ebch8Word ≠ 0 := by
  refine ⟨?_, fun h0 ↦ by have := congrFun h0 0; revert this; decide⟩
  rw [ebch8Code, mem_reindex]
  exact ⟨ebch8Word ∘ fin8EquivBitVec3.symm, by rw [mem_extendedBinaryHammingCode_iff]; decide,
    fun j ↦ by simp⟩

/-- Concrete $[8, 4, 4]$ eBCH product code ($[64, 16, 16]$, $t = 1$) joint non-vacuity witness on
a nonzero codeword and stalled $2 \times 2$ minimum error-only stall pattern. -/
theorem ebch8_witness_recovery (Jmax : ℕ) (Fr Fc : Fin 8 → Finset (Fin 8))
    (P₁ P₂ : Fin 4 → Fin 8 → ℕ → Fin 8 → ZMod 2) (R₁ R₂ D : Fin 8 × Fin 8 → ℕ) :
    let x₀ := outerProductWord ebch8Word ebch8Word
    let y₀ := flipIntersection ({0, 1} : Finset (Fin 8)) ({0, 1} : Finset (Fin 8)) x₀
    let Mr := failedRowCNs (ebch8Code : Set (Fin 8 → ZMod 2)) y₀
    let Mc := failedColCNs (ebch8Code : Set (Fin 8 → ZMod 2)) y₀
    x₀ ∈ productCode ebch8Code ∧ x₀ ≠ 0 ∧
      ibddStep (ebch8Code : Set (Fin 8 → ZMod 2)) 1 y₀ = y₀ ∧
      IsErrorOnlyStallPattern 1 (errorPositions2D x₀ y₀) ∧
      NoUndetectableComponentErrors (ebch8Code : Set (Fin 8 → ZMod 2)) x₀ y₀ ∧
      Mr.card ≤ 3 ∧ Mc.card ≤ 3 ∧
      ibddRowSweep (ebch8Code : Set (Fin 8 → ZMod 2)) 1 (flipIntersection Mr Mc y₀) = x₀ ∧
      forneyRowSweep (ebch8Code : Set (Fin 8 → ZMod 2)) 4 (eraseIntersection Mr Mc y₀) =
        (fun p ↦ some (x₀ p)) ∧
      postProcessTwoRounds (ebch8Code : Set (Fin 8 → ZMod 2)) 1 4 Jmax Fr Fc P₁ P₂ R₁ R₂ D y₀ =
        (fun p ↦ some (x₀ p)) :=
  ebch_witness_of_product_grid Jmax (t := 1) (dmin := 4) rfl
    (by rw [ebch8Code_parameters.2.1, ebchDesignedDist_def])
    (outerProductWord_mem_productCode ebch8Word_mem_and_ne_zero.1 ebch8Word_mem_and_ne_zero.1)
    (fun h0 ↦ by
      have := congrFun h0 (0, 0)
      simp only [outerProductWord_apply, ebch8Word, Fin.val_zero, Pi.zero_apply] at this
      revert this; decide)
    (by decide) (by decide) Fr Fc P₁ P₂ R₁ R₂ D

/-- Primitive polynomial $p(X) = X^4 + X + 1 \in \mathbb{F}_2[X]$. -/
noncomputable def primPoly4 : Polynomial (ZMod 2) := Polynomial.X ^ 4 + Polynomial.X + 1

/-- Generator polynomial $g(X) = X^8 + X^7 + X^6 + X^4 + 1 \in \mathbb{F}_2[X]$ of the
$[15, 7, 5]$ narrow-sense binary BCH code ($t = 2$). -/
noncomputable def bch15GenPoly : Polynomial (ZMod 2) :=
  Polynomial.X ^ 8 + Polynomial.X ^ 7 + Polynomial.X ^ 6 + Polynomial.X ^ 4 + 1

/-- Parity-check polynomial $h(X) = X^7 + X^6 + X^4 + 1 \in \mathbb{F}_2[X]$ with
$g(X) h(X) = X^{15} - 1$. -/
noncomputable def bch15CheckPoly : Polynomial (ZMod 2) :=
  Polynomial.X ^ 7 + Polynomial.X ^ 6 + Polynomial.X ^ 4 + 1

private lemma zmod2_two_eq_zero : (2 : Polynomial (ZMod 2)) = 0 := by
  change ((2 : ℕ) : Polynomial (ZMod 2)) = 0
  rw [← Polynomial.C_eq_natCast, show ((2 : ℕ) : ZMod 2) = 0 by decide, map_zero]

private lemma zmod2_neg_one : (-1 : Polynomial (ZMod 2)) = 1 :=
  neg_eq_iff_add_eq_zero.mpr (by rw [one_add_one_eq_two]; exact zmod2_two_eq_zero)

private lemma bch15GenPoly_mul_checkPoly :
    bch15GenPoly * bch15CheckPoly = Polynomial.X ^ 15 - 1 := by
  rw [bch15GenPoly, bch15CheckPoly, sub_eq_add_neg, zmod2_neg_one]
  linear_combination (Polynomial.X ^ 14 + Polynomial.X ^ 13 + Polynomial.X ^ 12 +
    Polynomial.X ^ 11 + Polynomial.X ^ 10 + Polynomial.X ^ 8 + Polynomial.X ^ 7 +
    Polynomial.X ^ 6 + Polynomial.X ^ 4) * zmod2_two_eq_zero

private lemma bch15GenPoly_eq_primPoly4_mul : bch15GenPoly =
    primPoly4 * (Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1) := by
  rw [bch15GenPoly, primPoly4]
  linear_combination -(Polynomial.X ^ 5 + Polynomial.X ^ 4 + Polynomial.X ^ 3 +
    Polynomial.X ^ 2 + Polynomial.X) * zmod2_two_eq_zero

private lemma primPoly4_natDegree : primPoly4.natDegree = 4 := by
  rw [primPoly4, add_assoc]
  have h1 : (Polynomial.X + 1 : Polynomial (ZMod 2)).natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) (by simp))
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [Polynomial.natDegree_X_pow]; omega),
    Polynomial.natDegree_X_pow]

private lemma bch15GenPoly_natDegree : bch15GenPoly.natDegree = 8 := by
  rw [bch15GenPoly, show Polynomial.X ^ 8 + Polynomial.X ^ 7 + Polynomial.X ^ 6 +
      Polynomial.X ^ 4 + 1 = Polynomial.X ^ 8 + (Polynomial.X ^ 7 + Polynomial.X ^ 6 +
        Polynomial.X ^ 4 + 1) by ring]
  have hle : (Polynomial.X ^ 7 + Polynomial.X ^ 6 + Polynomial.X ^ 4 + 1 :
      Polynomial (ZMod 2)).natDegree ≤ 7 :=
    (Polynomial.natDegree_add_le _ _).trans <| max_le ((Polynomial.natDegree_add_le _ _).trans <|
      max_le ((Polynomial.natDegree_add_le _ _).trans (max_le (by simp) (by simp))) (by simp))
      (by simp)
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [Polynomial.natDegree_X_pow]; omega),
    Polynomial.natDegree_X_pow]

private lemma zmod2_leadingCoeff_eq_one {f : Polynomial (ZMod 2)} {d : ℕ} (hd : f.natDegree = d)
    (hd0 : 0 < d) : f.coeff d = 1 := by
  have hne : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr
    (fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hd; omega)
  simpa [Polynomial.leadingCoeff, hd] using (by decide : ∀ c : ZMod 2, c ≠ 0 → c = 1) _ hne

private lemma primPoly4_irreducible : Irreducible primPoly4 := by
  have hp0 : primPoly4 ≠ 0 := fun h0 ↦ by
    have := primPoly4_natDegree; rw [h0, Polynomial.natDegree_zero] at this; omega
  refine ⟨fun hu ↦ by
    have := Polynomial.natDegree_eq_zero_of_isUnit hu; rw [primPoly4_natDegree] at this; omega,
    fun a b hab ↦ ?_⟩
  by_contra h; push Not at h; obtain ⟨ha_nu, hb_nu⟩ := h
  have ha0 : a ≠ 0 := fun h0 ↦ hp0 (by simp [hab, h0])
  have hb0 : b ≠ 0 := fun h0 ↦ hp0 (by simp [hab, h0])
  have hpos {q : Polynomial (ZMod 2)} (hq0 : q ≠ 0) (hq : ¬ IsUnit q) : 1 ≤ q.natDegree := by
    by_contra hlt; exact hq (Polynomial.isUnit_iff_degree_eq_zero.mpr
      ((Polynomial.natDegree_eq_zero_iff_degree_le_zero.mp (by omega)).antisymm
        (Polynomial.zero_le_degree_iff.mpr hq0)))
  have hsum : a.natDegree + b.natDegree = 4 := by
    rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, primPoly4_natDegree]
  have hno_lin (q : Polynomial (ZMod 2)) (hq1 : q.natDegree = 1) (hdvd : q ∣ primPoly4) :
      False := by
    have hlc := zmod2_leadingCoeff_eq_one hq1 (by decide)
    have hq_eq : q = Polynomial.X + Polynomial.C (q.coeff 0) := by
      ext k; rcases k with _ | _ | k
      · simp [Polynomial.coeff_X]
      · simp [Polynomial.coeff_X, hlc]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; simp [Polynomial.coeff_X]
    generalize q.coeff 0 = c₀ at hq_eq; obtain ⟨r, hr⟩ := hdvd
    have hev := congrArg (Polynomial.eval c₀) hr; rw [primPoly4, Polynomial.eval_mul, hq_eq] at hev
    simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_one] at hev
    have hchk : ∀ c : ZMod 2, c + c = 0 ∧ c ^ 4 + c + 1 ≠ 0 := by decide
    rw [(hchk c₀).1, zero_mul] at hev; exact (hchk c₀).2 hev
  have hquad {g : Polynomial (ZMod 2)} (hg : g.natDegree = 2) : g =
      Polynomial.X ^ 2 + Polynomial.C (g.coeff 1) * Polynomial.X + Polynomial.C (g.coeff 0) := by
    have hlc := zmod2_leadingCoeff_eq_one hg (by decide)
    ext k; rcases k with _ | _ | _ | k
    · simp [Polynomial.coeff_X_pow, Polynomial.coeff_X]
    · simp [Polynomial.coeff_X_pow]
    · simp [Polynomial.coeff_X_pow, hlc]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; simp [Polynomial.coeff_X_pow]
  have := hpos ha0 ha_nu; have := hpos hb0 hb_nu
  rcases (by omega : a.natDegree = 1 ∨ b.natDegree = 1 ∨ (a.natDegree = 2 ∧ b.natDegree = 2)) with
    ha1 | hb1 | ⟨ha2, hb2⟩
  · exact hno_lin a ha1 ⟨b, hab⟩
  · exact hno_lin b hb1 ⟨a, hab.trans (mul_comm a b)⟩
  · have ha_eq := hquad ha2; have hb_eq := hquad hb2
    generalize a.coeff 0 = a₀ at ha_eq; generalize a.coeff 1 = a₁ at ha_eq
    generalize b.coeff 0 = b₀ at hb_eq; generalize b.coeff 1 = b₁ at hb_eq
    have hmul : primPoly4 = Polynomial.X ^ 4 + Polynomial.C (a₁ + b₁) * Polynomial.X ^ 3 +
        Polynomial.C (a₀ + a₁ * b₁ + b₀) * Polynomial.X ^ 2 +
        Polynomial.C (a₁ * b₀ + a₀ * b₁) * Polynomial.X + Polynomial.C (a₀ * b₀) := by
      rw [hab, ha_eq, hb_eq]; simp only [map_add, map_mul]; ring
    have hc (k : ℕ) := congrArg (fun f : Polynomial (ZMod 2) ↦ f.coeff k) hmul
    have h0 := hc 0; have h1 := hc 1; have h2 := hc 2; have h3 := hc 3
    simp only [primPoly4, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_one] at h0 h1 h2 h3
    exact (by decide : ∀ a₀ a₁ b₀ b₁ : ZMod 2, ¬ ((1 : ZMod 2) = a₀ * b₀ ∧
      (1 : ZMod 2) = a₁ * b₀ + a₀ * b₁ ∧ (0 : ZMod 2) = a₀ + a₁ * b₁ + b₀ ∧
      (0 : ZMod 2) = a₁ + b₁)) a₀ a₁ b₀ b₁
      ⟨by simpa using h0, by simpa using h1, by simpa using h2, by simpa using h3⟩

/-- The $[15, 7, 5]$ narrow-sense binary BCH code ($t = 2$) generated by `bch15GenPoly`. -/
noncomputable def bch15Code : LinearCode (ZMod 2) (Fin 15) := cyclicCodeOfGenPoly 15 bch15GenPoly

private lemma bch15Code_parameters :
    Module.finrank (ZMod 2) bch15Code = 7 ∧
      (bch15Code : Set (Fin 15 → ZMod 2)).hammingMinDist = 5 := by
  have hdvd15 : bch15GenPoly ∣ Polynomial.X ^ 15 - 1 :=
    ⟨bch15CheckPoly, bch15GenPoly_mul_checkPoly.symm⟩
  have hfin : Module.finrank (ZMod 2) bch15Code = 7 := by
    rw [bch15Code, finrank_cyclicCodeOfGenPoly hdvd15, bch15GenPoly_natDegree]
  have hne_bot : bch15Code ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hfin; omega
  have h5_le : 5 ≤ (bch15Code : Set (Fin 15 → ZMod 2)).hammingMinDist := by
    have : Fact (Irreducible primPoly4) := ⟨primPoly4_irreducible⟩
    let β : AdjoinRoot primPoly4 := AdjoinRoot.root primPoly4
    have hβ_p : Polynomial.aeval β primPoly4 = 0 := by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    have hβ_g : Polynomial.aeval β bch15GenPoly = 0 := by
      rw [bch15GenPoly_eq_primPoly4_mul, map_mul, hβ_p, zero_mul]
    have hβ15 : β ^ 15 = 1 := by
      have h0 : Polynomial.aeval β (Polynomial.X ^ 15 - 1 : Polynomial (ZMod 2)) = 0 := by
        rw [← bch15GenPoly_mul_checkPoly, map_mul, hβ_g, zero_mul]
      simpa [map_sub, map_pow, map_one, sub_eq_zero] using h0
    have hno_low (f : Polynomial (ZMod 2)) (hf0 : f ≠ 0) (hdeg : f.natDegree < 4) :
        Polynomial.aeval β f ≠ 0 := fun h0 ↦ by
      have := Polynomial.natDegree_le_of_dvd
        (AdjoinRoot.mk_eq_zero.mp (AdjoinRoot.aeval_eq f ▸ h0)) hf0
      rw [primPoly4_natDegree] at this; omega
    have hβ3 : β ^ 3 ≠ 1 := fun h1 ↦ hno_low (Polynomial.X ^ 3 - 1)
      (fun hz ↦ by simpa [Polynomial.coeff_one] using congrArg (fun f ↦ f.coeff 3) hz)
      ((Polynomial.natDegree_sub_le _ _).trans_lt (by simp))
      (by simpa [map_sub, map_pow, map_one, sub_eq_zero] using h1)
    have hβ5 : β ^ 5 ≠ 1 := fun h1 ↦ by
      have hrem : (Polynomial.X ^ 5 - 1 : Polynomial (ZMod 2)) =
          Polynomial.X * primPoly4 + (Polynomial.X ^ 2 + Polynomial.X + 1) := by
        rw [primPoly4, sub_eq_add_neg, zmod2_neg_one]
        linear_combination -(Polynomial.X ^ 2 + Polynomial.X) * zmod2_two_eq_zero
      have h5 : Polynomial.aeval β (Polynomial.X ^ 5 - 1 : Polynomial (ZMod 2)) = 0 := by
        simpa [map_sub, map_pow, map_one, sub_eq_zero] using h1
      rw [hrem, map_add, map_mul, hβ_p, mul_zero, zero_add] at h5
      have hdeg2 : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2)).natDegree ≤ 2 :=
        (Polynomial.natDegree_add_le _ _).trans
          (max_le ((Polynomial.natDegree_add_le _ _).trans (max_le (by simp) (by simp))) (by simp))
      exact hno_low _ (fun hz ↦ by
        simpa [Polynomial.coeff_one] using congrArg (fun f ↦ f.coeff 0) hz) (by omega) h5
    have hprim : IsPrimitiveRoot β 15 := by
      rw [IsPrimitiveRoot.iff_def]; refine ⟨hβ15, fun l hl ↦ ?_⟩
      have hd15 := orderOf_dvd_of_pow_eq_one hβ15
      have hchk : ∀ d : ℕ, d ≤ 15 → d ∣ 15 → ¬ d ∣ 3 → ¬ d ∣ 5 → d = 15 := fun d _ ↦ by
        interval_cases d <;> decide
      have hord15 : orderOf β = 15 := hchk (orderOf β) (Nat.le_of_dvd (by decide) hd15) hd15
        (fun h ↦ hβ3 (orderOf_dvd_iff_pow_eq_one.mp h))
        (fun h ↦ hβ5 (orderOf_dvd_iff_pow_eq_one.mp h))
      exact hord15 ▸ orderOf_dvd_of_pow_eq_one hl
    have h2e : (2 : AdjoinRoot primPoly4) = 0 := by
      have hmap := congrArg (algebraMap (ZMod 2) (AdjoinRoot primPoly4))
        (show ((2 : ℕ) : ZMod 2) = 0 by decide)
      rw [map_natCast, map_zero] at hmap; simpa using hmap
    have hp_sq (z : AdjoinRoot primPoly4) (hz : Polynomial.aeval z primPoly4 = 0) :
        Polynomial.aeval (z ^ 2) primPoly4 = 0 := by
      have hev (u : AdjoinRoot primPoly4) : Polynomial.aeval u primPoly4 = u ^ 4 + u + 1 := by
        change Polynomial.aeval u (Polynomial.X ^ 4 + Polynomial.X + 1) = _; simp
      rw [hev] at hz ⊢; linear_combination (z ^ 4 + z + 1) * hz - (z ^ 5 + z ^ 4 + z) * h2e
    have hβ2_g : Polynomial.aeval (β ^ 2) bch15GenPoly = 0 := by
      rw [bch15GenPoly_eq_primPoly4_mul, map_mul, hp_sq β hβ_p, zero_mul]
    have hβ4_g : Polynomial.aeval (β ^ 4) bch15GenPoly = 0 := by
      rw [bch15GenPoly_eq_primPoly4_mul, map_mul, show β ^ 4 = (β ^ 2) ^ 2 by ring,
        hp_sq (β ^ 2) (hp_sq β hβ_p), zero_mul]
    have hβ3_g : Polynomial.aeval (β ^ 3) bch15GenPoly = 0 := by
      rw [bch15GenPoly_eq_primPoly4_mul, map_mul]
      have hfac : (β ^ 3 - 1) * Polynomial.aeval (β ^ 3) (Polynomial.X ^ 4 + Polynomial.X ^ 3 +
          Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2)) = 0 := by
        simp only [map_add, map_pow, map_one, Polynomial.aeval_X]
        calc (β ^ 3 - 1) * ((β ^ 3) ^ 4 + (β ^ 3) ^ 3 + (β ^ 3) ^ 2 + β ^ 3 + 1)
            = β ^ 15 - 1 := by ring
          _ = 0 := by rw [hβ15, sub_self]
      rw [(mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hβ3), mul_zero]
    have hroots : ∀ j : ℕ, j < 2 * 2 → Polynomial.aeval (β ^ (1 + (j : ℤ))) bch15GenPoly = 0 := by
      intro j hj; rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
      · simpa using hβ_g
      · simpa [show (1 : ℤ) + (1 : ℕ) = (2 : ℕ) by rfl] using hβ2_g
      · simpa [show (1 : ℤ) + (2 : ℕ) = (3 : ℕ) by rfl] using hβ3_g
      · simpa [show (1 : ℤ) + (3 : ℕ) = (4 : ℕ) by rfl] using hβ4_g
    simpa [bch15Code, bchDesignedDist_def] using
      bchDesignedDist_le_hammingMinDist_cyclicCodeOfGenPoly (t := 2)
        (by simpa [bch15Code] using hne_bot) hprim hroots
  have hle_5 : (bch15Code : Set (Fin 15 → ZMod 2)).hammingMinDist ≤ 5 := by
    let w : Fin 15 → ZMod 2 := polyToCodeword 15 bch15GenPoly
    have hw_mem : w ∈ bch15Code := by
      rw [bch15Code, mem_cyclicCodeOfGenPoly,
        codewordToPoly_polyToCodeword_of_natDegree_lt (by rw [bch15GenPoly_natDegree]; decide)]
    have hw_apply (i : Fin 15) : w i = if i.1 ∈ ({0, 4, 6, 7, 8} : Finset ℕ) then 1 else 0 := by
      change bch15GenPoly.coeff i.1 = _; rw [bch15GenPoly]
      simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_one]
      have hi : i.1 < 15 := i.2; interval_cases i.1 <;> decide
    have hw_ne : w ≠ 0 := fun h0 ↦ by
      have h := congrFun h0 0; rw [hw_apply] at h; revert h; decide
    have hw_norm : hammingNorm w = 5 := by
      have hfilt : (Finset.univ.filter fun i : Fin 15 ↦ w i ≠ 0) =
          ({0, 4, 6, 7, 8} : Finset (Fin 15)) := by
        ext i; rw [Finset.mem_filter, hw_apply]; revert i; decide
      change (Finset.univ.filter fun i : Fin 15 ↦ w i ≠ 0).card = 5; rw [hfilt]; decide
    rw [← hw_norm]; exact Set.hammingMinDist_le_hammingNorm bch15Code.zero_mem hw_mem hw_ne
  exact ⟨hfin, le_antisymm hle_5 h5_le⟩

/-- The $[16, 7, 6]$ eBCH component code ($t = 2$) on `Fin 16`, obtained by parity-extending
`bch15Code` and reindexing along `finSuccEquiv 15`. -/
noncomputable def ebch16Code : LinearCode (ZMod 2) (Fin 16) :=
  reindex (parityExtension bch15Code) (finSuccEquiv 15)

/-- Parameters and evenness of `ebch16Code`: $[16, 7, 6]$ even code with
$d_{\mathrm{min}} = 6 = \mathrm{ebchDesignedDist}\,2$. -/
theorem ebch16Code_parameters :
    Module.finrank (ZMod 2) ebch16Code = 7 ∧
      (ebch16Code : Set (Fin 16 → ZMod 2)).hammingMinDist = ebchDesignedDist 2 ∧
      BinaryCode.IsEven ebch16Code := by
  obtain ⟨hfin15, hdist15⟩ := bch15Code_parameters
  have hne15 : bch15Code ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hfin15; omega
  exact ⟨by rw [ebch16Code, finrank_reindex, finrank_parityExtension, hfin15],
    by rw [ebch16Code, hammingMinDist_reindex,
      hammingMinDist_parityExtension_of_odd hne15 (by rw [hdist15]; exact ⟨2, rfl⟩),
      hdist15, ebchDesignedDist_def],
    isEven_reindex (finSuccEquiv 15) (BinaryCode.isEven_parityExtension bch15Code)⟩

/-- The product code `productCode ebch16Code` has exact parameters $[256, 49, 36]$. -/
theorem ebch16_productCode_parameters :
    Fintype.card (Fin 16 × Fin 16) = 256 ∧
      Module.finrank (ZMod 2) (productCode ebch16Code) = 49 ∧
      (productCode ebch16Code : Set (Fin 16 × Fin 16 → ZMod 2)).hammingMinDist = 36 := by
  obtain ⟨hdim, hdist, _⟩ := ebch16Code_parameters
  obtain ⟨hN, hK, hD⟩ := productCode_parameters
    (fun hbot : ebch16Code = ⊥ ↦ by rw [hbot, finrank_bot] at hdim; omega)
  rw [hdim] at hK; rw [hdist, ebchDesignedDist_def] at hD; exact ⟨hN, hK, hD⟩

/-- Concrete weight-6 codeword of `ebch16Code` from parity-extending `bch15GenPoly`. -/
noncomputable def ebch16Word : Fin 16 → ZMod 2 :=
  fun i ↦ parityExtend (polyToCodeword 15 bch15GenPoly) (finSuccEquiv 15 i)

private lemma ebch16Word_one : ebch16Word (1 : Fin 16) = 1 := by
  have hval : finSuccEquiv 15 (1 : Fin 16) = some (0 : Fin 15) := by decide
  rw [ebch16Word, hval, parityExtend_some, polyToCodeword_apply, Fin.val_zero, bch15GenPoly]
  simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_one]; decide

/-- `ebch16Word` is a nonzero codeword of `ebch16Code`. -/
theorem ebch16Word_mem_and_ne_zero : ebch16Word ∈ ebch16Code ∧ ebch16Word ≠ 0 := by
  have hw15 : polyToCodeword 15 bch15GenPoly ∈ bch15Code := by
    rw [bch15Code, mem_cyclicCodeOfGenPoly,
      codewordToPoly_polyToCodeword_of_natDegree_lt (by rw [bch15GenPoly_natDegree]; decide)]
  refine ⟨?_, fun h0 ↦ by
    have h1 := congrFun h0 (1 : Fin 16); rw [ebch16Word_one] at h1; revert h1; decide⟩
  rw [ebch16Code, mem_reindex]
  exact ⟨parityExtend (polyToCodeword 15 bch15GenPoly),
    by rw [parityExtension_def]; exact Submodule.mem_map_of_mem hw15, fun _ ↦ rfl⟩

/-- Concrete $[16, 7, 6]$ eBCH product code ($[256, 49, 36]$, $t = 2$) joint non-vacuity witness on
a nonzero codeword and stalled $3 \times 3$ minimum error-only stall pattern. -/
theorem ebch16_witness_recovery (Jmax : ℕ) (Fr Fc : Fin 16 → Finset (Fin 16))
    (P₁ P₂ : Fin 4 → Fin 16 → ℕ → Fin 16 → ZMod 2) (R₁ R₂ D : Fin 16 × Fin 16 → ℕ) :
    let x₀ := outerProductWord ebch16Word ebch16Word
    let y₀ := flipIntersection ({0, 1, 2} : Finset (Fin 16)) ({0, 1, 2} : Finset (Fin 16)) x₀
    let Mr := failedRowCNs (ebch16Code : Set (Fin 16 → ZMod 2)) y₀
    let Mc := failedColCNs (ebch16Code : Set (Fin 16 → ZMod 2)) y₀
    x₀ ∈ productCode ebch16Code ∧ x₀ ≠ 0 ∧
      ibddStep (ebch16Code : Set (Fin 16 → ZMod 2)) 2 y₀ = y₀ ∧
      IsErrorOnlyStallPattern 2 (errorPositions2D x₀ y₀) ∧
      NoUndetectableComponentErrors (ebch16Code : Set (Fin 16 → ZMod 2)) x₀ y₀ ∧
      Mr.card ≤ 5 ∧ Mc.card ≤ 5 ∧
      ibddRowSweep (ebch16Code : Set (Fin 16 → ZMod 2)) 2 (flipIntersection Mr Mc y₀) = x₀ ∧
      forneyRowSweep (ebch16Code : Set (Fin 16 → ZMod 2)) 6 (eraseIntersection Mr Mc y₀) =
        (fun p ↦ some (x₀ p)) ∧
      postProcessTwoRounds (ebch16Code : Set (Fin 16 → ZMod 2)) 2 6 Jmax Fr Fc P₁ P₂ R₁ R₂ D y₀ =
        (fun p ↦ some (x₀ p)) :=
  ebch_witness_of_product_grid Jmax (t := 2) (dmin := 6) rfl
    (by rw [ebch16Code_parameters.2.1, ebchDesignedDist_def])
    (outerProductWord_mem_productCode ebch16Word_mem_and_ne_zero.1 ebch16Word_mem_and_ne_zero.1)
    (fun h0 ↦ by
      have h11 := congrFun h0 (1, 1)
      simp only [outerProductWord_apply, ebch16Word_one, Pi.zero_apply] at h11; revert h11; decide)
    (by decide) (by decide) Fr Fc P₁ P₂ R₁ R₂ D

end ConcreteEBCHWitnesses

end Papers.arxiv_2607_13719
