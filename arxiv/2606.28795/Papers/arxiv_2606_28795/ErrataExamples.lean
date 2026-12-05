module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li-Chun Zhang, Siu-Ming Tam, Luis
   Sanguiao-Sande, Wesley Yung, Anders Holmberg, "On design-unbiased algorithmic Machine
   Learning", arXiv:2606.28795 (v1), https://arxiv.org/abs/2606.28795v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_28795.Defs
public import Papers.arxiv_2606_28795.ToyExample
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Errata Counterexamples for `arXiv:2606.28795v1`

This module provides compiling finite-population counterexamples demonstrating three algebraic
discrepancies in Example 2 and Appendices C and D of Zhang, Tam, Sanguiao-Sande, Yung, and
Holmberg (`arXiv:2606.28795v1`) alongside their exact corrected formulas:

1. **Example 2 (`designUnbiasML.tex`, lines 258–260)**: The leading denominator is written as
   `N - 1` instead of `N`, and the equal-split (`n₁ = n₂`) residual-tuned bias is written as
   `(N - 1)⁻¹ (5 n / (4 (N - 1)) - 1)` instead of `(2 - N) / (2 N (N - 1))`.
2. **Appendix C (`designUnbiasML.tex`, line 756)**: The Horvitz–Thompson variance estimator for
   `B(s₁) = N⁻¹ ∑_{i ∉ s} e_i(s₁)` is written without the leading `N⁻²` factor, inflating its
   expectation by `N²` (`2 / 9` instead of `Var_s(B(s₁) | s₁) = 1 / 72` when `N = 4`, `n₁ = 1`,
   `n₂ = 2`).
3. **Appendix D (`designUnbiasML.tex`, line 819)**: The Monte Carlo sample variance formula places
   the outer summation `∑_{t=1}^T` inside the square rather than outside the squared deviations,
   evaluating to `1 / 4` instead of `1 / 2` on `(0, 1)` and `0` instead of `2` on `(1, -1)` at
   `T = 2`.

## Main declarations

- `Papers.arxiv_2606_28795.counterexample_example2_toy_bias_formulas`: Counterexample for the
  closed-form bias expressions in Example 2 (`designUnbiasML.tex:258–260`).
- `Papers.arxiv_2606_28795.counterexample_appendixC_ht_var_scaling`: Counterexample for the
  missing `N⁻²` scaling in Appendix C (`designUnbiasML.tex:756`).
- `Papers.arxiv_2606_28795.counterexample_appendixD_mc_var_sum_placement`: Counterexample for the
  summation placement in Appendix D (`designUnbiasML.tex:819`).

## Source correspondence

- `designUnbiasML.tex` (`arXiv:2606.28795v1`), Example 2 (lines
  258–260), Appendix C (line 756), and Appendix D (line 819).

## Formalization Notes

- All three results in this module document compiled source discrepancies in `arXiv:2606.28795v1`
  and verify the corresponding repaired expressions. See `README.md#formalization-notes`.
-/

public section

open Finset

namespace Papers.arxiv_2606_28795

/-- Counterexample to the unscaled Horvitz–Thompson variance expression in Appendix C
(`designUnbiasML.tex:756`): on `U = Fin 4` (`N = 4`, `n₁ = 1`, `n₂ = 2`, `s₁ = {3}`,
`e = ![1, 0, 0, 0]`), the unscaled double sum
`∑ i ∈ s₂, ∑ j ∈ s₂, (1 - (π₂ᵢ * π₂ⱼ) / π₂ᵢⱼ) * e i * e j` has conditional expectation `2 / 9`
under uniform 2-subsets `s₂ ⊆ U \ s₁`, whereas `Var_s(B(s₁) | s₁) = 1 / 72` (off by `N² = 16`).
Multiplying by `N⁻²` restores unbiasedness with expectation `1 / 72`. -/
theorem counterexample_appendixC_ht_var_scaling :
    let e : Fin 4 → ℝ := ![1, 0, 0, 0]
    let rem : Finset (Fin 4) := {0, 1, 2}
    let pi2i : ℝ := (2 : ℝ) / 3
    let pi2ij : Fin 4 → Fin 4 → ℝ := fun i j ↦ if i = j then pi2i else (1 : ℝ) / 3
    let unscaledHT : Finset (Fin 4) → ℝ := fun s₂ ↦
      ∑ i ∈ s₂, ∑ j ∈ s₂, (1 - (pi2i * pi2i) / pi2ij i j) * e i * e j
    let scaledHT : Finset (Fin 4) → ℝ := fun s₂ ↦ (1 / (4 : ℝ) ^ 2) * unscaledHT s₂
    let bCond : Finset (Fin 4) → ℝ := fun s₂ ↦ (1 / (4 : ℝ)) * ∑ i ∈ rem \ s₂, e i
    let meanBCond : ℝ := (3 : ℝ)⁻¹ * ∑ s₂ ∈ rem.powersetCard 2, bCond s₂
    let varBCond : ℝ := (3 : ℝ)⁻¹ * ∑ s₂ ∈ rem.powersetCard 2, (bCond s₂ - meanBCond) ^ 2
    ((3 : ℝ)⁻¹ * ∑ s₂ ∈ rem.powersetCard 2, unscaledHT s₂ = 2 / 9) ∧
      (varBCond = 1 / 72) ∧
      ((3 : ℝ)⁻¹ * ∑ s₂ ∈ rem.powersetCard 2, unscaledHT s₂ = (4 : ℝ) ^ 2 * varBCond) ∧
      ((3 : ℝ)⁻¹ * ∑ s₂ ∈ rem.powersetCard 2, scaledHT s₂ = varBCond) := by
  intro e rem pi2i pi2ij unscaledHT scaledHT bCond meanBCond varBCond
  have hpow : rem.powersetCard 2 = {{0, 1}, {0, 2}, {1, 2}} := by decide
  have hunscaled : (3 : ℝ)⁻¹ * ∑ s₂ ∈ rem.powersetCard 2, unscaledHT s₂ = 2 / 9 := by
    rw [hpow, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp [unscaledHT, pi2ij, pi2i, e, Finset.sum_insert, Finset.sum_singleton]
    norm_num
  have hd01 : rem \ ({0, 1} : Finset (Fin 4)) = {2} := by decide
  have hd02 : rem \ ({0, 2} : Finset (Fin 4)) = {1} := by decide
  have hd12 : rem \ ({1, 2} : Finset (Fin 4)) = {0} := by decide
  have hmean : meanBCond = 1 / 12 := by
    dsimp only [meanBCond]
    rw [hpow, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp [bCond, hd01, hd02, hd12, e]
    norm_num
  have hvar : varBCond = 1 / 72 := by
    dsimp only [varBCond]
    rw [hmean, hpow, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]
    simp [bCond, hd01, hd02, hd12, e]
    norm_num
  have hscaled : (3 : ℝ)⁻¹ * ∑ s₂ ∈ rem.powersetCard 2, scaledHT s₂ = varBCond := by
    dsimp only [scaledHT]
    rw [← Finset.mul_sum, mul_left_comm, hunscaled, hvar]
    norm_num
  refine ⟨hunscaled, hvar, ?_, hscaled⟩
  rw [hunscaled, hvar]
  norm_num

/-- Counterexample to the summation placement in Appendix D (`designUnbiasML.tex:819`):
for `T = 2`, the literal expression `(T - 1)⁻¹ * (∑ t, f t - T⁻¹ * ∑ t, f t)²` evaluates to
`1 / 4` on `![0, 1]` and `0` on `![1, -1]`, whereas the unbiased sample variance
`(T - 1)⁻¹ * ∑ t, (f t - T⁻¹ * ∑ r, f r)²` evaluates to `1 / 2` and `2`, respectively. -/
theorem counterexample_appendixD_mc_var_sum_placement :
    let literalExpr : ∀ {T : ℕ}, (Fin T → ℝ) → ℝ := fun {T} f ↦
      (1 / ((T - 1 : ℕ) : ℝ)) * (∑ t : Fin T, f t - (1 / (T : ℝ)) * ∑ t : Fin T, f t) ^ 2
    let sampleVarExpr : ∀ {T : ℕ}, (Fin T → ℝ) → ℝ := fun {T} f ↦
      (1 / ((T - 1 : ℕ) : ℝ)) * ∑ t : Fin T, (f t - (1 / (T : ℝ)) * ∑ r : Fin T, f r) ^ 2
    let f₁ : Fin 2 → ℝ := ![0, 1]
    let f₂ : Fin 2 → ℝ := ![1, -1]
    (literalExpr f₁ = 1 / 4) ∧
      (sampleVarExpr f₁ = 1 / 2) ∧
      (literalExpr f₁ ≠ sampleVarExpr f₁) ∧
      (literalExpr f₂ = 0) ∧
      (sampleVarExpr f₂ = 2) ∧
      (literalExpr f₂ ≠ sampleVarExpr f₂) := by
  intro literalExpr sampleVarExpr f₁ f₂
  have hlit1 : literalExpr f₁ = 1 / 4 := by
    dsimp only [literalExpr, f₁]
    norm_num [Fin.sum_univ_two]
  have hvar1 : sampleVarExpr f₁ = 1 / 2 := by
    dsimp only [sampleVarExpr, f₁]
    norm_num [Fin.sum_univ_two]
  have hlit2 : literalExpr f₂ = 0 := by
    dsimp only [literalExpr, f₂]
    norm_num [Fin.sum_univ_two]
  have hvar2 : sampleVarExpr f₂ = 2 := by
    dsimp only [sampleVarExpr, f₂]
    norm_num [Fin.sum_univ_two]
  refine ⟨hlit1, hvar1, ?_, hlit2, hvar2, ?_⟩
  · rw [hlit1, hvar1]; norm_num
  · rw [hlit2, hvar2]; norm_num

/-- Counterexample to the printed Example 2 bias formulas (`designUnbiasML.tex:258–260`) on
`N = 8`, `n = 6`, `n₁ = 3`, `n₂ = 3` (`n₁ ≥ 3`, `n₁ = n₂`): the exact expectations of
sample-1NN, SRB-1NN, and equal-split residual-tuned SRB-1NN equal `-1 / 56`, `-1 / 14`, and
`-3 / 56`, respectively, differing from the printed `(N - 1)⁻¹`-scaled formulas `-1 / 49`,
`-4 / 49`, and `1 / 98`. -/
theorem counterexample_example2_toy_bias_formulas :
    let d := srsSrsPQDesign (Fin 8) 6 3 (by decide) (by decide) (by decide)
    let printedSample : ℝ := (1 / ((8 : ℝ) - 1)) * ((6 : ℝ) / ((8 : ℝ) - 1) - 1)
    let printedSRB : ℝ := (1 / ((8 : ℝ) - 1)) * ((3 : ℝ) / ((8 : ℝ) - 1) - 1)
    let printedResid : ℝ := (1 / ((8 : ℝ) - 1)) * ((5 * (6 : ℝ)) / (4 * ((8 : ℝ) - 1)) - 1)
    (d.expectP (fun s ↦
        outOfSampleMean (fun i ↦ toyKNN1 (toyX i) s) s - outOfSampleMean toyY s) = -1 / 56) ∧
      (printedSample = -1 / 49) ∧
      (d.expectP (fun s ↦
          outOfSampleMean (fun i ↦ srbPredictor d toyKNN1 (toyX i) s) s -
            outOfSampleMean toyY s) = -1 / 14) ∧
      (printedSRB = -4 / 49) ∧
      (d.expectP (fun s ↦
          outOfSampleMean (fun i ↦ residTunedSRBPredictor d toyX toyY toyKNN1 (toyX i) s) s -
            outOfSampleMean toyY s) = -3 / 56) ∧
      (printedResid = 1 / 98) := by
  intro d printedSample printedSRB printedResid
  have hs := toyExample_bias_sampleKNN (N := 8) (n := 6) (n₁ := 3)
    (by decide) (by decide) (by decide)
  have hsrb := toyExample_bias_srbKNN (N := 8) (n := 6) (n₁ := 3)
    (by decide) (by decide) (by decide)
  have hres := toyExample_bias_residTunedSRBKNN_equal_split (N := 8) (n := 6) (n₁ := 3) (n₂ := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  norm_num [printedSample, printedSRB, printedResid] at hs hsrb hres ⊢
  exact ⟨hs, hsrb, hres⟩

end Papers.arxiv_2606_28795
