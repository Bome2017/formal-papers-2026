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

public import Papers.arxiv_2606_28634.LoopColoring

import Papers.arxiv_2606_28634.BipartiteClaims
import Papers.arxiv_2606_28634.DetachmentBridge
import Papers.arxiv_2606_28634.HeinrichCriterion

/-!
# The Andersen–Hoffman Theorem for Equitable Rectangles

Assembly of the main extension theorem and its equivalent deleted-subgraph,
symmetric, and looped complete-graph coloring formulations from *The Andersen-Hoffman Theorem for
Equitable Rectangles* (`arXiv:2606.28634v1`), together with an explicit non-symmetric benchmark
extension witness exercising free and forced symbol budgets and a strictly partial diagonal tail.

## Main declarations

All declarations in this file live in `namespace Papers.arxiv_2606_28634`:

- `exists_equitableRhoLatinSquare_extends_iff`: necessary and sufficient conditions for extending
  an externally symmetric `r × r` equitable $\boldsymbol{\rho}$-Latin rectangle in the top-left
  corner to an `n × n` equitable $\boldsymbol{\rho}$-Latin square symmetric off `M` with prescribed
  diagonal tail $\boldsymbol{d}$.
- `exists_equitableRhoLatinSquare_extends_iff_heinrich`: equivalent characterization replacing
  `NCond4` and `NCond5` by `HeinrichEquivCond`.
- `exists_symm_equitableRhoLatinSquare_extends_iff`: specialization to symmetric `r × r` equitable
  $\boldsymbol{\rho}$-Latin rectangles and symmetric `n × n` extensions.
- `exists_almostRegularColoring_extends_iff_admissible`: Baranyai-type characterization of when a
  partial `k`-edge-coloring of the looped complete graph $\mathbb{K}_r$ extends to an
  almost-regular `k`-edge-coloring of $\mathbb{K}_n$ with prescribed loop-tail counts.
- `benchmarkCyclicThree`, `benchmarkCyclicThree_def`, `benchmarkCyclicThree_apply`,
  `exists_nonSymm_equitableRhoLatinSquare_extension_benchmark`: explicit non-symmetric, externally
  symmetric `3 × 3` cyclic array over `Fin 3` and joint non-vacuity witness for
  `(n = 5, r = 3, k = 3, ρ = ![4, 6, 15], d = ![1, 0, 0])`.

## Source correspondence

`arXiv_The_Andersen_Hoffman_Theorem_for_Equitable_Rectangles.tex`
(`arXiv:2606.28634v1`):
- Section 1 & Section 3 (`\label{mainthm}`, lines 182--189, and Section 3 proof, lines 240--515):
  `exists_equitableRhoLatinSquare_extends_iff`, `benchmarkCyclicThree`,
  `exists_nonSymm_equitableRhoLatinSquare_extension_benchmark`.
- Section 3, Remark 3.1 (`\label{mainthm}` and `\label{rmkequivcond}`, lines 517--526):
  `exists_equitableRhoLatinSquare_extends_iff_heinrich`.
- Sections 1 & 3 (lines 64, 144, 191--193):
  `exists_symm_equitableRhoLatinSquare_extends_iff`,
  `exists_almostRegularColoring_extends_iff_admissible`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_28634

open Matrix

/-! ### 1. Main Extension Characterizations -/

section MainTheorems

/-- An externally symmetric `r × r` equitable `ρ`-Latin rectangle `M` of order `n` (`1 ≤ n`,
`r ≤ n`) extends in the top-left `r × r` corner to an `n × n` equitable `ρ`-Latin square `N`
symmetric off `M` with prescribed diagonal tail `d` (`IsSymbolBudget n ρ`,
`IsDiagonalTail n r d`) if and only if `M` is equitably `(ρ, d)`-admissible and satisfies the
bipartite capacity-cut conditions `NCond4` and `NCond5`. -/
theorem exists_equitableRhoLatinSquare_extends_iff {n r k : ℕ}
    (hn : 1 ≤ n) (hr : r ≤ n) {ρ d : Fin k → ℕ}
    (hρ : IsSymbolBudget n ρ) (hd : IsDiagonalTail n r d)
    {M : Matrix (Fin r) (Fin r) (Fin k)}
    (hM_symm : (IsExternallySymmetric M)) (hM_rect : (IsEquitableRhoLatinRect n ρ M)) :
    (∃ N : Matrix (Fin n) (Fin n) (Fin k),
      ExtendsTopLeft hr M N ∧ (IsSymmetricOff r N) ∧
        (IsEquitableRhoLatinSquare ρ N) ∧ (HasDiagonalTail r d N)) ↔
      (IsEquitablyAdmissible n ρ d M) ∧ (NCond4 n ρ M) ∧ (NCond5 n ρ d M) := by
  rcases eq_or_lt_of_le hr with rfl | hrlt
  · have hLHS :
        (∃ N : Matrix (Fin r) (Fin r) (Fin k),
          ExtendsTopLeft hr M N ∧ (IsSymmetricOff r N) ∧
            (IsEquitableRhoLatinSquare ρ N) ∧ (HasDiagonalTail r d N)) ↔
          (IsEquitableRhoLatinSquare ρ M) ∧ (HasDiagonalTail r d M) := by
      constructor
      · rintro ⟨N, hext, -, hN, htail⟩
        have hNM : N = M := Matrix.ext fun i j ↦ by
          simpa using (extendsTopLeft_iff hr M N).mp hext i j
        exact hNM ▸ ⟨hN, htail⟩
      · rintro ⟨hM_sq, htail⟩
        refine ⟨M, (extendsTopLeft_iff hr M M).mpr fun i j ↦ by simp,
          (isSymmetricOff_iff r M).mpr fun i j hij ↦ ?_, hM_sq, htail⟩
        rcases hij with hi | hj <;> omega
    exact hLHS.trans
      (isEquitableRhoLatinSquare_and_hasDiagonalTail_iff_of_eq hn hρ hd hM_symm hM_rect)
  · constructor
    · rintro ⟨N, hext, hoff, hN, htail⟩
      have hadm : (IsEquitablyAdmissible n ρ d M) :=
        isEquitablyAdmissible_of_extends hn hr hρ hext hoff hN htail
      have h1 : (NCond1 n ρ d M) := ((isEquitablyAdmissible_iff n ρ d M).mp hadm).2.1
      have hdiff :=
        (exists_extends_iff_diffCompletionColoring hrlt.le hM_symm).mp ⟨N, hext, hoff, hN, htail⟩
      have hamalg := (exists_diffCompletionColoring_iff_amalgCompletionColoring hrlt M).mp hdiff
      have htheta :=
        (exists_amalgCompletionColoring_iff_thetaMatrix hn hrlt hρ hd hadm).mp hamalg
      exact ⟨hadm, (exists_thetaMatrix_iff_nCond4_and_nCond5 hn hrlt hρ hM_rect h1).mp htheta⟩
    · rintro ⟨hadm, h45⟩
      have h1 : (NCond1 n ρ d M) := ((isEquitablyAdmissible_iff n ρ d M).mp hadm).2.1
      have htheta := (exists_thetaMatrix_iff_nCond4_and_nCond5 hn hrlt hρ hM_rect h1).mpr h45
      have hamalg :=
        (exists_amalgCompletionColoring_iff_thetaMatrix hn hrlt hρ hd hadm).mpr htheta
      have hdiff := (exists_diffCompletionColoring_iff_amalgCompletionColoring hrlt M).mpr hamalg
      exact (exists_extends_iff_diffCompletionColoring hrlt.le hM_symm).mpr hdiff

/-- Characterization of top-left extension of an externally symmetric `r × r` equitable `ρ`-Latin
rectangle `M` (`1 ≤ n`, `r ≤ n`, `IsSymbolBudget n ρ`, `IsDiagonalTail n r d`) to an `n × n`
equitable `ρ`-Latin square symmetric off `M` with diagonal tail `d` in terms of equitable
`(ρ, d)`-admissibility and the deleted-subgraph condition `HeinrichEquivCond`. -/
theorem exists_equitableRhoLatinSquare_extends_iff_heinrich {n r k : ℕ}
    (hn : 1 ≤ n) (hr : r ≤ n) {ρ d : Fin k → ℕ}
    (hρ : IsSymbolBudget n ρ) (hd : IsDiagonalTail n r d)
    {M : Matrix (Fin r) (Fin r) (Fin k)}
    (hM_symm : (IsExternallySymmetric M)) (hM_rect : (IsEquitableRhoLatinRect n ρ M)) :
    (∃ N : Matrix (Fin n) (Fin n) (Fin k),
      ExtendsTopLeft hr M N ∧ (IsSymmetricOff r N) ∧
        (IsEquitableRhoLatinSquare ρ N) ∧ (HasDiagonalTail r d N)) ↔
      (IsEquitablyAdmissible n ρ d M) ∧ (HeinrichEquivCond n ρ d M) :=
  (exists_equitableRhoLatinSquare_extends_iff hn hr hρ hd hM_symm hM_rect).trans
    (isEquitablyAdmissible_and_nCond4_and_nCond5_iff_heinrichEquivCond hn hr hρ M)

/-! ### 2. Symmetric Specialization and $\mathbb{K}_r \to \mathbb{K}_n$ Loop-Coloring Extension -/

/-- Symmetric specialization: a symmetric `r × r` equitable `ρ`-Latin rectangle `M` (`1 ≤ n`,
`r ≤ n`, `IsSymbolBudget n ρ`, `IsDiagonalTail n r d`) extends in the top-left `r × r` corner to a
symmetric `n × n` equitable `ρ`-Latin square `N` with prescribed diagonal tail `d` if and only if
`M` is equitably `(ρ, d)`-admissible and satisfies `NCond4` and `NCond5`. -/
theorem exists_symm_equitableRhoLatinSquare_extends_iff {n r k : ℕ}
    (hn : 1 ≤ n) (hr : r ≤ n) {ρ d : Fin k → ℕ}
    (hρ : IsSymbolBudget n ρ) (hd : IsDiagonalTail n r d)
    {M : Matrix (Fin r) (Fin r) (Fin k)}
    (hM_symm : M.IsSymm) (hM_rect : (IsEquitableRhoLatinRect n ρ M)) :
    (∃ N : Matrix (Fin n) (Fin n) (Fin k),
      N.IsSymm ∧ ExtendsTopLeft hr M N ∧
        (IsEquitableRhoLatinSquare ρ N) ∧ (HasDiagonalTail r d N)) ↔
      (IsEquitablyAdmissible n ρ d M) ∧ (NCond4 n ρ M) ∧ (NCond5 n ρ d M) := by
  refine Iff.trans ?_
    (exists_equitableRhoLatinSquare_extends_iff hn hr hρ hd
      (IsSymm.isExternallySymmetric hM_symm) hM_rect)
  constructor
  · rintro ⟨N, hN_symm, hext, hN_sq, htail⟩
    exact ⟨N, hext, (isSymmetricOff_iff r N).mpr fun i j _ ↦ hN_symm.apply j i, hN_sq, htail⟩
  · rintro ⟨N, hext, hoff, hN_sq, htail⟩
    exact ⟨N, IsSymm.isSymm_of_extendsTopLeft_isSymmetricOff hM_symm hext hoff, hext, hN_sq, htail⟩

/-- Looped complete-graph coloring extension characterization: a partial `k`-edge-coloring `c₀` of
the looped complete graph $\mathbb{K}_r$ for target order `n` and budget `ρ` (`1 ≤ n`, `r ≤ n`,
`IsSymbolBudget n ρ`, `IsDiagonalTail n r d`) extends to an almost-regular `k`-edge-coloring of
$\mathbb{K}_n$ with loop-tail counts `d` if and only if its associated symmetric `r × r` matrix
`M = ((symmMatrixEquivSym2Coloring r (Fin k)).symm c₀).1` is equitably `(ρ, d)`-admissible and
satisfies `NCond4` and `NCond5`. -/
theorem exists_almostRegularColoring_extends_iff_admissible {n r k : ℕ}
    (hn : 1 ≤ n) (hr : r ≤ n) {ρ d : Fin k → ℕ}
    (hρ : IsSymbolBudget n ρ) (hd : IsDiagonalTail n r d)
    {c₀ : Sym2 (Fin r) → Fin k}
    (hc₀ : IsPartialColoringCompleteLooped n ρ c₀) :
    let M := ((symmMatrixEquivSym2Coloring r (Fin k)).symm c₀).1
    (∃ c : Sym2 (Fin n) → Fin k,
      ColoringExtendsCompleteLooped hr c₀ c ∧
        IsAlmostRegularColoringCompleteLooped n ρ c ∧ HasLoopTailCounts r d c) ↔
      (IsEquitablyAdmissible n ρ d M) ∧ (NCond4 n ρ M) ∧ (NCond5 n ρ d M) :=
  (exists_almostRegularColoring_extends_iff hr ρ d c₀).trans
    (exists_symm_equitableRhoLatinSquare_extends_iff hn hr hρ hd
      ((symmMatrixEquivSym2Coloring r (Fin k)).symm c₀).2
      ((isPartialColoringCompleteLooped_iff_isEquitableRhoLatinRect n ρ c₀).mp hc₀))

end MainTheorems

/-! ### 3. Non-Symmetric Benchmark Extension Witness -/

section BenchmarkWitness

/-- The non-symmetric, externally symmetric `3 × 3` cyclic Latin square `(i, j) ↦ i - j` over
`Fin 3`. -/
def benchmarkCyclicThree : Matrix (Fin 3) (Fin 3) (Fin 3) :=
  Matrix.of fun i j ↦ i - j

/-- Definitional unfolding of `benchmarkCyclicThree`. -/
lemma benchmarkCyclicThree_def :
    benchmarkCyclicThree = Matrix.of fun i j ↦ i - j :=
  rfl

@[simp, grind =]
lemma benchmarkCyclicThree_apply (i j : Fin 3) :
    benchmarkCyclicThree i j = i - j :=
  rfl

private def benchmarkExtensionFiveEntry (i j : Fin 5) : Fin 3 :=
  if h : i.1 < 3 ∧ j.1 < 3 then ⟨i.1, h.1⟩ - ⟨j.1, h.2⟩
  else if 3 ≤ i.1 ∧ 3 ≤ j.1 then
    if i.1 = 3 ∧ j.1 = 3 then 0 else 1
  else 2

private def benchmarkExtensionFive : Matrix (Fin 5) (Fin 5) (Fin 3) :=
  Matrix.of benchmarkExtensionFiveEntry

private lemma benchmark_ceil_and_floor (ℓ : Fin 3) :
    ⌊((![4, 6, 15] : Fin 3 → ℕ) ℓ : ℚ) / ((5 : ℕ) : ℚ)⌋ = ((![0, 1, 3] : Fin 3 → ℕ) ℓ : ℤ) ∧
      ⌈((![4, 6, 15] : Fin 3 → ℕ) ℓ : ℚ) / ((5 : ℕ) : ℚ)⌉ = ((![1, 2, 3] : Fin 3 → ℕ) ℓ : ℤ) := by
  fin_cases ℓ <;> norm_num

private lemma benchmarkExtensionFive_isEquitableRhoLatinSquare :
    (IsEquitableRhoLatinSquare ![4, 6, 15] benchmarkExtensionFive) := by
  rw [isEquitableRhoLatinSquare_iff]
  refine ⟨fun ℓ ↦ ?_, fun i ℓ ↦ ?_, fun j ℓ ↦ ?_⟩
  · rw [symbolCount_def]; fin_cases ℓ <;> decide
  · rw [(benchmark_ceil_and_floor ℓ).1, (benchmark_ceil_and_floor ℓ).2, rowSymbolCount_def]
    fin_cases i <;> fin_cases ℓ <;> decide
  · rw [(benchmark_ceil_and_floor ℓ).1, (benchmark_ceil_and_floor ℓ).2, colSymbolCount_def]
    fin_cases j <;> fin_cases ℓ <;> decide

/-- Intended-domain joint non-vacuity witness on `(n = 5, r = 3, k = 3, ρ = ![4, 6, 15],
d = ![1, 0, 0], M = benchmarkCyclicThree)` combining free symbols (`0, 1`), a forced symbol (`2`),
budgets exceeding `n`, a non-symmetric externally symmetric `3 × 3` rectangle, and a strictly
partial non-zero diagonal tail (`0 < ∑ d < 5 - 3`): all hypotheses and necessary conditions hold
simultaneously and `benchmarkCyclicThree` extends to a `5 × 5` equitable `![4, 6, 15]`-Latin square
symmetric off `3` with diagonal tail `![1, 0, 0]`. -/
theorem exists_nonSymm_equitableRhoLatinSquare_extension_benchmark :
    IsSymbolBudget 5 ![4, 6, 15] ∧
      IsDiagonalTail 5 3 ![1, 0, 0] ∧
      (IsExternallySymmetric benchmarkCyclicThree) ∧
      ¬ benchmarkCyclicThree.IsSymm ∧
      (IsEquitableRhoLatinRect 5 ![4, 6, 15] benchmarkCyclicThree) ∧
      (IsEquitablyAdmissible 5 ![4, 6, 15] ![1, 0, 0] benchmarkCyclicThree) ∧
      (NCond4 5 ![4, 6, 15] benchmarkCyclicThree) ∧
      (NCond5 5 ![4, 6, 15] ![1, 0, 0] benchmarkCyclicThree) ∧
      ∃ N : Matrix (Fin 5) (Fin 5) (Fin 3),
        ExtendsTopLeft (Nat.le_add_right 3 2) benchmarkCyclicThree N ∧
          (IsSymmetricOff 3 N) ∧
          (IsEquitableRhoLatinSquare ![4, 6, 15] N) ∧
          (HasDiagonalTail 3 ![1, 0, 0] N) := by
  have hbud : IsSymbolBudget 5 ![4, 6, 15] :=
    (isSymbolBudget_iff 5 ![4, 6, 15]).mpr ⟨fun ℓ ↦ by fin_cases ℓ <;> decide, by decide⟩
  have htail : IsDiagonalTail 5 3 ![1, 0, 0] := by rw [isDiagonalTail_iff]; decide
  have hext_symm : (IsExternallySymmetric benchmarkCyclicThree) := by
    rw [isExternallySymmetric_iff]; intro i ℓ
    rw [rowSymbolCount_def, colSymbolCount_def]; fin_cases i <;> fin_cases ℓ <;> decide
  have hnot_symm : ¬ benchmarkCyclicThree.IsSymm := fun h ↦ by
    have h01 := h.apply 0 1; revert h01; decide
  have hrect : (IsEquitableRhoLatinRect 5 ![4, 6, 15] benchmarkCyclicThree) := by
    rw [isEquitableRhoLatinRect_iff]
    refine ⟨fun ℓ ↦ ?_, fun i ℓ ↦ ?_, fun j ℓ ↦ ?_⟩
    · rw [symbolCount_def]; fin_cases ℓ <;> decide
    · rw [(benchmark_ceil_and_floor ℓ).2, rowSymbolCount_def]
      fin_cases i <;> fin_cases ℓ <;> decide
    · rw [(benchmark_ceil_and_floor ℓ).2, colSymbolCount_def]
      fin_cases j <;> fin_cases ℓ <;> decide
  have hN_witness :
      ∃ N : Matrix (Fin 5) (Fin 5) (Fin 3),
        ExtendsTopLeft (by decide : 3 ≤ 5) benchmarkCyclicThree N ∧
          (IsSymmetricOff 3 N) ∧
          (IsEquitableRhoLatinSquare ![4, 6, 15] N) ∧
          (HasDiagonalTail 3 ![1, 0, 0] N) :=
    ⟨benchmarkExtensionFive,
      (extendsTopLeft_iff (by decide : 3 ≤ 5) benchmarkCyclicThree benchmarkExtensionFive).mpr
        fun i j ↦ by fin_cases i <;> fin_cases j <;> decide,
      (isSymmetricOff_iff 3 benchmarkExtensionFive).mpr fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> revert hij <;> decide,
      benchmarkExtensionFive_isEquitableRhoLatinSquare,
      (hasDiagonalTail_iff 3 ![1, 0, 0] benchmarkExtensionFive).mpr fun ℓ ↦ by
        rw [diagTailCount_def]; fin_cases ℓ <;> decide⟩
  obtain ⟨hadm, h4, h5⟩ :=
    (exists_equitableRhoLatinSquare_extends_iff (by decide) (by decide : 3 ≤ 5)
      hbud htail hext_symm hrect).mp hN_witness
  exact ⟨hbud, htail, hext_symm, hnot_symm, hrect, hadm, h4, h5,
    (exists_equitableRhoLatinSquare_extends_iff (by decide) (by decide : 3 ≤ 5)
      hbud htail hext_symm hrect).mpr ⟨hadm, h4, h5⟩⟩

end BenchmarkWitness

end Papers.arxiv_2606_28634
