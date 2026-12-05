module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Beata Deregowska, Barbara Lewandowska,
   "From Sidelnikov-Welch bounds to projection constants", arXiv:2609.29422,
   https://arxiv.org/abs/2609.29422. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_29422.ParsevalEstimate
public import Papers.arxiv_2609_29422.ComplementaryFrame
public import PaperLib.Analysis.Normed.FoucartSkrzypek

/-!
# Maximal Relative and Absolute Projection-Constant Bounds (Theorems 1.1–1.4)

This module assembles Theorems 1.1, 1.2, 1.3, and 1.4 of Deregowska and Lewandowska's paper
*From Sidelnikov-Welch bounds to projection constants* (`arXiv:2609.29422`), connecting the
Parseval-frame estimates of `ParsevalEstimate.lean` to the canonical maximal projection constants
`NormedSpace.maxRelProjConstOf` and `NormedSpace.maxProjConstOf` via the `[RCLike 𝕜]`
Foucart–Skrzypek variational characterization (`PaperLib.Analysis.Normed.FoucartSkrzypek`),
under standard Lean axioms.

## Main results

- `Papers.arxiv_2609_29422.maxRelProjConstOf_isGreatest_parseval`,
  `Papers.arxiv_2609_29422.maxRelProjConstOf_eq_sSup_parseval`: Theorem 1.1
  (Chalmers–Lewicki / Foucart–Skrzypek variational formula for `λ_𝕜(m, N)`).
- `Papers.arxiv_2609_29422.maxRelProjConstOf_le_welchProjBound`,
  `Papers.arxiv_2609_29422.hasETF_iff_maxRelProjConstOf_eq_welchProjBound`: Theorem 1.2
  (König–Lewis–Lin / Foucart–Skrzypek upper bound `λ_𝕜(m, N) ≤ δ_{m,N}` and ETF equality
  characterization).
- `Papers.arxiv_2609_29422.maxProjConstOf_real_le`,
  `Papers.arxiv_2609_29422.maxProjConstOf_complex_le`: Theorem 1.3
  (König–Tomczak-Jaegermann upper bounds on `λ_ℝ(m)` and `λ_ℂ(m)` for `m > 1`).
- `Papers.arxiv_2609_29422.maxProjConstOf_real_eq_of_hasMaximalRealETF`,
  `Papers.arxiv_2609_29422.maxProjConstOf_complex_eq_of_hasMaximalComplexETF`: Theorem 1.4
  (exact evaluation of `λ_ℝ(m)` and `λ_ℂ(m)` when a maximal ETF exists in `ℝ^m` or `ℂ^m`).
-/

public section

namespace Papers.arxiv_2609_29422

open scoped BigOperators InnerProductSpace Matrix

section Theorem1_1

/-- Theorem 1.1 (greatest-element form): for `1 ≤ m ≤ N` and `[RCLike 𝕜]`, the maximal relative
projection constant `λ_𝕜(m, N)` is the maximum of `∑_{i,j} t_i t_j ‖(Uᴴ * U)_{ij}‖` over all
Parseval frames `U : Matrix (Fin m) (Fin N) 𝕜` (`U * Uᴴ = 1`) and feasible weights
`t : Fin N → ℝ` (`t_i ≥ 0`, `‖t‖₂ = 1`). -/
theorem maxRelProjConstOf_isGreatest_parseval {𝕜 : Type*} [RCLike 𝕜] {m N : ℕ}
    (hm : 1 ≤ m) (hmN : m ≤ N) :
    IsGreatest
      {c : ℝ | ∃ (U : Matrix (Fin m) (Fin N) 𝕜) (t : Fin N → ℝ),
        U * Uᴴ = 1 ∧ Matrix.IsFeasibleWeight t ∧
        c = ∑ i : Fin N, ∑ j : Fin N, t i * t j * ‖(Uᴴ * U) i j‖}
      (NormedSpace.maxRelProjConstOf 𝕜 m N) := by
  simpa only [Matrix.parsevalGramAbsSum_def] using
    NormedSpace.isGreatest_parsevalGramAbsSum_maxRelProjConstOf (𝕜 := 𝕜) hm hmN

/-- Theorem 1.1 (supremum form): for `1 ≤ m ≤ N` and `[RCLike 𝕜]`, `λ_𝕜(m, N)` equals the
supremum of `∑_{i,j} t_i t_j ‖(Uᴴ * U)_{ij}‖` over Parseval frames `U * Uᴴ = 1` and feasible
weights `t`. -/
theorem maxRelProjConstOf_eq_sSup_parseval {𝕜 : Type*} [RCLike 𝕜] {m N : ℕ}
    (hm : 1 ≤ m) (hmN : m ≤ N) :
    NormedSpace.maxRelProjConstOf 𝕜 m N =
      sSup {c : ℝ | ∃ (U : Matrix (Fin m) (Fin N) 𝕜) (t : Fin N → ℝ),
        U * Uᴴ = 1 ∧ Matrix.IsFeasibleWeight t ∧
        c = ∑ i : Fin N, ∑ j : Fin N, t i * t j * ‖(Uᴴ * U) i j‖} := by
  simpa only [Matrix.parsevalGramAbsSum_def] using
    NormedSpace.maxRelProjConstOf_eq_sSup_parsevalGramAbsSum (𝕜 := 𝕜) hm hmN

end Theorem1_1

section Theorem1_2

/-- Theorem 1.2 (upper bound): for `1 ≤ m ≤ N` and `[RCLike 𝕜]`, the maximal relative projection
constant satisfies `λ_𝕜(m, N) ≤ δ_{m,N}`. -/
theorem maxRelProjConstOf_le_welchProjBound {𝕜 : Type*} [RCLike 𝕜] {m N : ℕ}
    (hm : 1 ≤ m) (hmN : m ≤ N) :
    NormedSpace.maxRelProjConstOf 𝕜 m N ≤ welchProjBound m N := by
  obtain ⟨U, t, hU, ht, hatt⟩ :=
    NormedSpace.exists_parseval_feasibleWeight_attaining_maxRelProjConstOf (𝕜 := 𝕜) hm hmN
  rw [← hatt, Matrix.parsevalGramAbsSum_def]
  exact parseval_gram_abs_sum_le_welchProjBound hm hmN hU ht

/-- Theorem 1.2 (ETF equality characterization): for `1 ≤ m ≤ N` and `[RCLike 𝕜]`, there exists
an equiangular tight frame of `N` vectors in `𝕜^m` if and only if
`λ_𝕜(m, N) = δ_{m,N}`. -/
theorem hasETF_iff_maxRelProjConstOf_eq_welchProjBound {𝕜 : Type*} [RCLike 𝕜] {m N : ℕ}
    (hm : 1 ≤ m) (hmN : m ≤ N) :
    HasETF 𝕜 m N ↔ NormedSpace.maxRelProjConstOf 𝕜 m N = welchProjBound m N := by
  constructor
  · intro hETF
    obtain ⟨U, t, hU, ht, heq⟩ :=
      (exists_parseval_gram_abs_sum_eq_welchProjBound_iff_hasETF (𝕜 := 𝕜) hm hmN).mpr hETF
    refine le_antisymm (maxRelProjConstOf_le_welchProjBound hm hmN) ?_
    rw [← heq, ← Matrix.parsevalGramAbsSum_def]
    exact Matrix.parsevalGramAbsSum_le_maxRelProjConstOf hmN hU ht
  · intro heq
    obtain ⟨U, t, hU, ht, hatt⟩ :=
      NormedSpace.exists_parseval_feasibleWeight_attaining_maxRelProjConstOf (𝕜 := 𝕜) hm hmN
    refine (exists_parseval_gram_abs_sum_eq_welchProjBound_iff_hasETF (𝕜 := 𝕜) hm hmN).mp ?_
    refine ⟨U, t, hU, ht, ?_⟩
    rw [← Matrix.parsevalGramAbsSum_def, hatt, heq]

end Theorem1_2

section Theorem1_3

/-- Theorem 1.3(i) (König–Tomczak-Jaegermann real upper bound): for `m > 1`,
`λ_ℝ(m) ≤ (2 / (m + 1)) * (1 + ((m - 1) / 2) * √(m + 2))`. -/
theorem maxProjConstOf_real_le {m : ℕ} (hm : 1 < m) :
    NormedSpace.maxProjConstOf ℝ m ≤
      (2 / ((m : ℝ) + 1)) * (1 + (((m : ℝ) - 1) / 2) * Real.sqrt ((m : ℝ) + 2)) := by
  have hLUB := NormedSpace.isLUB_maxRelProjConstOf ℝ (by omega : 1 ≤ m)
  refine hLUB.2 ?_
  rintro _ ⟨⟨N, hN⟩, -, rfl⟩
  obtain ⟨U, t, hU, ht, hatt⟩ :=
    NormedSpace.exists_parseval_feasibleWeight_attaining_maxRelProjConstOf (𝕜 := ℝ)
      (by omega : 1 ≤ m) hN
  dsimp only
  rw [← hatt, Matrix.parsevalGramAbsSum_def]
  exact parseval_gram_abs_sum_le_ktj_real hm hU ht.nonneg (le_of_eq ht.sum_sq)

/-- Theorem 1.3(ii) (König–Tomczak-Jaegermann complex upper bound): for `m > 1`,
`λ_ℂ(m) ≤ (1 / m) * (1 + (m - 1) * √(m + 1))`. -/
theorem maxProjConstOf_complex_le {m : ℕ} (hm : 1 < m) :
    NormedSpace.maxProjConstOf ℂ m ≤
      (1 / (m : ℝ)) * (1 + ((m : ℝ) - 1) * Real.sqrt ((m : ℝ) + 1)) := by
  have hLUB := NormedSpace.isLUB_maxRelProjConstOf ℂ (by omega : 1 ≤ m)
  refine hLUB.2 ?_
  rintro _ ⟨⟨N, hN⟩, -, rfl⟩
  obtain ⟨U, t, hU, ht, hatt⟩ :=
    NormedSpace.exists_parseval_feasibleWeight_attaining_maxRelProjConstOf (𝕜 := ℂ)
      (by omega : 1 ≤ m) hN
  dsimp only
  rw [← hatt, Matrix.parsevalGramAbsSum_def]
  exact parseval_gram_abs_sum_le_ktj_complex hm hU ht.nonneg (le_of_eq ht.sum_sq)

end Theorem1_3

section Theorem1_4

/-- Theorem 1.4(i): for `m > 1`, if there exists a maximal real ETF in `ℝ^m`, then
`λ_ℝ(m) = (2 / (m + 1)) * (1 + ((m - 1) / 2) * √(m + 2))`. -/
theorem maxProjConstOf_real_eq_of_hasMaximalRealETF {m : ℕ} (hm : 1 < m)
    (hETF : HasMaximalRealETF m) :
    NormedSpace.maxProjConstOf ℝ m =
      (2 / ((m : ℝ) + 1)) * (1 + (((m : ℝ) - 1) / 2) * Real.sqrt ((m : ℝ) + 2)) := by
  refine le_antisymm (maxProjConstOf_real_le hm) ?_
  have hm2 : 2 ≤ m := hm
  have hmM : m ≤ maximalETFCountReal m := by
    rw [maximalETFCountReal_apply]
    have hmul : 2 * m ≤ m * (m + 1) := by nlinarith
    omega
  have hrel : NormedSpace.maxRelProjConstOf ℝ m (maximalETFCountReal m) =
      welchProjBound m (maximalETFCountReal m) :=
    (hasETF_iff_maxRelProjConstOf_eq_welchProjBound (𝕜 := ℝ) (by omega : 1 ≤ m) hmM).mp
      ((hasMaximalRealETF_iff m).mp hETF)
  calc (2 / ((m : ℝ) + 1)) * (1 + (((m : ℝ) - 1) / 2) * Real.sqrt ((m : ℝ) + 2))
      = welchProjBound m (maximalETFCountReal m) := (welchProjBound_maximalETFCountReal hm2).symm
    _ = NormedSpace.maxRelProjConstOf ℝ m (maximalETFCountReal m) := hrel.symm
    _ ≤ NormedSpace.maxProjConstOf ℝ m := NormedSpace.maxRelProjConstOf_le_maxProjConstOf hmM

/-- Theorem 1.4(ii): for `m > 1`, if there exists a maximal complex ETF in `ℂ^m`, then
`λ_ℂ(m) = (1 / m) * (1 + (m - 1) * √(m + 1))`. -/
theorem maxProjConstOf_complex_eq_of_hasMaximalComplexETF {m : ℕ} (hm : 1 < m)
    (hETF : HasMaximalComplexETF m) :
    NormedSpace.maxProjConstOf ℂ m =
      (1 / (m : ℝ)) * (1 + ((m : ℝ) - 1) * Real.sqrt ((m : ℝ) + 1)) := by
  refine le_antisymm (maxProjConstOf_complex_le hm) ?_
  have hm2 : 2 ≤ m := hm
  have hmM : m ≤ maximalETFCountComplex m := by
    rw [maximalETFCountComplex_apply]
    nlinarith
  have hrel : NormedSpace.maxRelProjConstOf ℂ m (maximalETFCountComplex m) =
      welchProjBound m (maximalETFCountComplex m) :=
    (hasETF_iff_maxRelProjConstOf_eq_welchProjBound (𝕜 := ℂ) (by omega : 1 ≤ m) hmM).mp
      ((hasMaximalComplexETF_iff m).mp hETF)
  calc (1 / (m : ℝ)) * (1 + ((m : ℝ) - 1) * Real.sqrt ((m : ℝ) + 1))
      = welchProjBound m (maximalETFCountComplex m) :=
          (welchProjBound_maximalETFCountComplex hm2).symm
    _ = NormedSpace.maxRelProjConstOf ℂ m (maximalETFCountComplex m) := hrel.symm
    _ ≤ NormedSpace.maxProjConstOf ℂ m := NormedSpace.maxRelProjConstOf_le_maxProjConstOf hmM

end Theorem1_4

end Papers.arxiv_2609_29422
