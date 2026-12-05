module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Zhu, "On a Conjecture of D. B.
   Shapiro", arXiv:2606.10391, https://arxiv.org/abs/2606.10391. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_10391/README.md.
-/

public import PaperLib.LinearAlgebra.QuadraticForm.YiuCompositionUniqueness
public import Papers.arxiv_2606_10391.YiuMatrix

/-!
# Orthogonal Uniqueness of `[10, 10, 16]_ℤ` Composition Formulas

This module combines Yiu's 1987 combinatorial classification of consistently signed `10 × 10`
intercalate matrices (`Matrix.yiu_intercalate_ten_sixteen_unique`) with the signing-uniqueness
theorem `Papers.arxiv_2606_10391.yiuSign_unique` and permutation/sign-flip equivalence
`Papers.arxiv_2606_10391.formulaEquiv_intBilinOfFinMatrix` to establish the `[10, 10, 16]_ℤ`
uniqueness statement invoked at the opening of Section 4 of Jun Zhu's *On a Conjecture of D. B.
Shapiro* (`arXiv:2606.10391`):

- Every `[10, 10, 16]_ℤ` integer composition formula `B` has real extension orthogonally
  equivalent (`FormulaEquiv`) to `yiuBilin`.
- No `[10, 10, n]_ℤ` composition formula exists for `n < 16`, and the minimal integer composition
  dimension satisfies `intCompositionMin 10 10 = 16` (`10 *ℤ 10 = 16`).

## Main declarations

- `Papers.arxiv_2606_10391.exists_perm_yiuIntercalate_of_isConsistentlySigned`: every
  consistently signed `M : Matrix (Fin 10) (Fin 10) (Fin 16)` is permutation-isotopic to
  `Matrix.yiuIntercalateMatrix` via `p, q : Equiv.Perm (Fin 10)` and `π : Equiv.Perm (Fin 16)`.
- `Papers.arxiv_2606_10391.formulaEquiv_yiuBilin_of_isIntComposition`: every `[10, 10, 16]_ℤ`
  integer composition formula `B` satisfies `FormulaEquiv (realOfIntBilin B) yiuBilin`.
- `Papers.arxiv_2606_10391.not_existsIntComposition_ten_ten_lt_sixteen`: no `[10, 10, n]_ℤ`
  composition formula exists for `n < 16`.
- `Papers.arxiv_2606_10391.intCompositionMin_ten_ten`: `intCompositionMin 10 10 = 16`.

## Source correspondence

- `On_a_Conjecture_of_Shapiro.tex`:
  - Section 2, line 129 & Section 4, lines 209–210 (citing `[Yiu1987]`):
    `formulaEquiv_yiuBilin_of_isIntComposition`, `intCompositionMin_ten_ten`.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace Papers.arxiv_2606_10391

/-- Every consistently signed `Fin 16`-valued `10 × 10` intercalate matrix is permutation-isotopic
to `Matrix.yiuIntercalateMatrix` via permutations `p, q : Equiv.Perm (Fin 10)` and
`π : Equiv.Perm (Fin 16)`. -/
theorem exists_perm_yiuIntercalate_of_isConsistentlySigned
    {M : Matrix (Fin 10) (Fin 10) (Fin 16)} {ε : Fin 10 → Fin 10 → ℤ}
    (hI : M.IsIntercalate) (hε : M.IsConsistentlySigned ε) :
    ∃ (p q : Equiv.Perm (Fin 10)) (π : Equiv.Perm (Fin 16)),
      ∀ i j, M i j = π (Matrix.yiuIntercalateMatrix (p i) (q j)) := by
  have hc : M.colorCount ≤ 16 := by
    rw [Matrix.colorCount_def]
    exact le_trans (Finset.card_le_univ _) (by simp)
  obtain ⟨p, q, π₀, hπ₀, hM⟩ :=
    PaperLib.Matrix.yiu_intercalate_ten_sixteen_unique M ε hI hε hc
  let π : Equiv.Perm (Fin 16) := Equiv.ofBijective π₀ (Finite.injective_iff_bijective.mp hπ₀)
  exact ⟨p, q, π, hM⟩

/-- **Yiu's `[10, 10, 16]_ℤ` Formula Uniqueness**: every `[10, 10, 16]_ℤ` integer composition
formula `B` has real extension orthogonally equivalent (`FormulaEquiv`) to `yiuBilin`. -/
theorem formulaEquiv_yiuBilin_of_isIntComposition
    {B : (Fin 10 → ℤ) →ₗ[ℤ] (Fin 10 → ℤ) →ₗ[ℤ] (Fin 16 → ℤ)}
    (hB : IsIntComposition B) :
    FormulaEquiv (realOfIntBilin B) yiuBilin := by
  obtain ⟨M, ε, rfl, hI, hε⟩ := eq_intBilinOfFinMatrix_of_isIntComposition hB
  obtain ⟨p, q, π, hM⟩ := exists_perm_yiuIntercalate_of_isConsistentlySigned hI hε
  let ε' : Fin 10 → Fin 10 → ℤ := fun i j ↦ ε (p.symm i) (q.symm j)
  have hsub_ε : (M.submatrix p.symm q.symm).IsConsistentlySigned ε' :=
    hε.submatrix p.symm.injective q.symm.injective
  have hmap_ε : ((M.submatrix p.symm q.symm).map π.symm).IsConsistentlySigned ε' :=
    hsub_ε.map π.symm.injective
  have hM_yiu : (M.submatrix p.symm q.symm).map π.symm = Matrix.yiuIntercalateMatrix :=
    Matrix.ext fun i j ↦ by
      simp [hM (p.symm i) (q.symm j)]
  rw [hM_yiu] at hmap_ε
  have hequiv1 :
      FormulaEquiv
        (realOfIntBilin (intBilinOfFinMatrix M ε))
        (realOfIntBilin (intBilinOfFinMatrix Matrix.yiuIntercalateMatrix ε')) := by
    refine formulaEquiv_intBilinOfFinMatrix M Matrix.yiuIntercalateMatrix ε ε'
      p q π.symm (fun _ ↦ 1) (fun _ ↦ Or.inl rfl) (fun _ ↦ 1) (fun _ ↦ Or.inl rfl)
      (fun _ ↦ 1) (fun _ ↦ Or.inl rfl) (fun i j ↦ ?_) (fun i j ↦ ?_)
    · rw [hM i j, Equiv.symm_apply_apply]
    · simp [ε']
  exact hequiv1.trans (formulaEquiv_yiuBilin_of_isConsistentlySigned hmap_ε)

/-- No `[10, 10, n]_ℤ` integer composition formula exists when `n < 16`. -/
theorem not_existsIntComposition_ten_ten_lt_sixteen {n : ℕ} (hn : n < 16) :
    ¬ ExistsIntComposition 10 10 n := by
  intro h
  obtain ⟨M, ε, hI, hc, hε⟩ := (existsIntComposition_iff_exists_consistentlySigned 10 10 n).mp h
  have hge := PaperLib.Matrix.not_exists_isConsistentlySigned_ten_lt_sixteen hI hε
  omega

/-- `10 *ℤ 10 = 16`: the minimal target dimension of a `10 × 10` integer composition formula is
`16`. -/
theorem intCompositionMin_ten_ten : intCompositionMin 10 10 = 16 := by
  have hle : intCompositionMin 10 10 ≤ 16 :=
    intCompositionMin_le ⟨yiuIntBilin, isIntComposition_yiuIntBilin⟩
  have hge : 16 ≤ intCompositionMin 10 10 := by
    by_contra hlt
    exact not_existsIntComposition_ten_ten_lt_sixteen (Nat.lt_of_not_ge hlt)
      (existsIntComposition_intCompositionMin 10 10)
  omega

end Papers.arxiv_2606_10391

end
