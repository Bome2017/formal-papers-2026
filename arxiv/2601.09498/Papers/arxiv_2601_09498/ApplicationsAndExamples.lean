module

/-
Source paper attribution (adapted work):
- Authors: Leonhard Grosse, Sara Saeidian, Tobias J. Oechtering, Mikael Skoglund
- Title: "Dobrushin Coefficients of Private Mechanisms Beyond Local Differential Privacy"
- Source: arXiv:2601.09498 (v2), https://arxiv.org/abs/2601.09498
  DOI: 10.1109/ISIT62367.2026.11653807
- Copyright © 2026 Leonhard Grosse, Sara Saeidian, Tobias J. Oechtering, Mikael Skoglund.
- License: Creative Commons Attribution 4.0 International (CC BY 4.0)
  https://creativecommons.org/licenses/by/4.0/
  Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
- Disclaimer of warranties: Provided "as-is" without representations or warranties of any kind
  (see Section 5 of the CC BY 4.0 license).
- Adaptation notice: This Lean 4 formalization module is an AI-generated mathematical adaptation
  of definitions and results from the source paper above.
- Non-endorsement notice: Neither the original authors nor any attribution parties endorse this
  adaptation or its use.
-/

public import Papers.arxiv_2601_09498.GammaAndReversePinsker
import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
import PaperLib.InformationTheory.KullbackLeibler.BinaryJeffreys

/-!
# Concrete Examples and Private Minimax Estimation Risk (`arXiv:2601.09498v2`)

This module formalizes Section IV Examples 2 and 3 (`sections/fdiv.tex`, `\label{ex:RR}` and
`\label{ex:bern_iid}`) of Leonhard Grosse, Sara Saeidian, Tobias J. Oechtering, and
Mikael Skoglund, *Dobrushin Coefficients of Private Mechanisms Beyond Local Differential Privacy*
(`arXiv:2601.09498v2`):

1. **Example 2**: the $10 \times 2$ randomized-response mechanism
   `exampleRRK1` and the $5 \times 5$ circulant mechanism `exampleCirculantK2` (which has
   infinite LDP max-ratio yet lies in `ℳ(log (10 / 3), 1 / 10)`), together with their exact
   Dobrushin coefficients and instantiated relative-entropy (Corollary 1) and
   squared-Hellinger (Corollary 2) bounds.
2. **Example 3**: the 4-outcome binary hypothesis family
   `minimaxPrior0`, `minimaxPrior1`, single-sample and $n$-fold `Measure.pi`/`sampleMeasure`
   KL bounds (`sections/fdiv.tex:68-70` and `74-77`), counterexamples to the unscaled factor `δ`
   (`sections/fdiv.tex:68-70`) and the `1 / 2` Bretagnolle--Huber constant
   (`sections/fdiv.tex:81-85`), sharp repaired square-root and `1 / 4` exponential
   Bretagnolle--Huber minimax lower bounds for both `ProbabilityTheory.minimaxRisk` and
   deterministic estimators, repaired $R^\star \le 1 / 4$ sample-complexity lower bounds
   (`log (4 / 3) / B`, `sections/fdiv.tex:87-94`), and the low-privacy `Ξ = 1` threshold
   (`ε ≥ log (1 / (2 * c))`, `sections/fdiv.tex:96`).

## Source correspondence

- Section IV, Example 2 (`sections/fdiv.tex:36-56`):
  `exampleRRK1`, `isDiscreteMarkovKernel_exampleRRK1`, `satisfiesLDP_exampleRRK1`,
  `exampleRRK1_mem_pmlMechanismClass`, `discreteDobrushinCoeff_exampleRRK1`,
  `klDiv_toMeasure_outputMarginal_exampleRRK1_le`,
  `hellingerSq_toMeasure_outputMarginal_exampleRRK1_le`, `exampleCirculantK2`,
  `isDiscreteMarkovKernel_exampleCirculantK2`, `ldpMaxRatio_exampleCirculantK2`,
  `not_satisfiesLDP_exampleCirculantK2`, `exampleCirculantK2_mem_pmlMechanismClass`,
  `discreteDobrushinCoeff_exampleCirculantK2`,
  `klDiv_toMeasure_outputMarginal_exampleCirculantK2_le`,
  `hellingerSq_toMeasure_outputMarginal_exampleCirculantK2_le`.
- Section IV, Example 3 (`sections/fdiv.tex:60-97`):
  `minimaxPrior0`, `minimaxPrior1`, `minimaxPrior0_mem_priorRegion`,
  `minimaxPrior1_mem_priorRegion`, `not_mem_priorRegion_minimaxPrior0_example`,
  `finTvDist_minimaxPrior0_minimaxPrior1`, `finTvDist_minimaxPrior0_half_minimaxPrior1_half`,
  `discreteFDiv_klGen_outputMarginal_minimaxPrior_half_le`,
  `klDiv_pi_outputMarginal_minimaxPrior_half_le`, `klDiv_pi_outputMarginal_minimaxPrior_le`,
  `example3_literal_kl_factor_counterexample`, `minimaxRisk_iid_private_sqrt_lower_bound`,
  `minimaxRisk_iid_private_exp_lower_bound`, `iInf_risk_iid_private_sqrt_lower_bound`,
  `iInf_risk_iid_private_exp_lower_bound`, `example3_literal_bh_const_counterexample`,
  `sampleComplexity_quarter_ge_of_minimaxRisk_le`, `sampleComplexity_ge_of_minimaxRisk_le`,
  `sampleComplexity_iid_private_quarter_ge`, `xiCoeff_eq_one_of_log_two_div_card_mul_le`,
  `xiCoeff_eq_one_of_log_one_div_two_mul_le`.

## Formalization notes

- In Example 3 (`sections/fdiv.tex:63-94`):
  1. `P_{\theta_0}, P_{\theta_1} ∈ 𝒬_{Fin 4}(c)` requires `|δ| ≤ 1 / 4 - c` rather than
     `δ ∈ (0, 1 / 4)` (`sections/fdiv.tex:63`, `not_mem_priorRegion_minimaxPrior0_example`).
  2. `finTvDist (minimaxPrior0 δ) (minimaxPrior1 δ) = 2 * |δ|` rather than `δ`, so Corollary 1
     yields `2 * δ` (or `δ` under `minimaxPrior{0,1} (δ / 2)`);
     `example3_literal_kl_factor_counterexample` refutes the literal
     `sections/fdiv.tex:68-70` (and `sections/fdiv.tex:74-77`) bound with factor `δ`.
  3. Le Cam + Bretagnolle--Huber (`sections/fdiv.tex:81-85`) gives
     `R⋆ ≥ (1 - √(1 - exp (-n * B))) / 2 ≥ (1 / 4) * exp (-n * B)`
     rather than `(1 / 2) * exp (-n * B)` (`example3_literal_bh_const_counterexample`), and
     `R⋆ ≤ 1 / 4` (`sections/fdiv.tex:87-94`) implies `log (4 / 3) / B ≤ n`
     (`sampleComplexity_quarter_ge_of_minimaxRisk_le`).
-/

public section

open ProbabilityTheory InformationTheory MeasureTheory
open scoped BigOperators ENNReal

namespace Papers.arxiv_2601_09498

/-! ### 1. Example 2: Randomized-Response and Circulant Mechanisms -/

section Example2

/-- $10 \times 2$ randomized-response mechanism assigning `[15 / 16, 1 / 16]` to `x < 5` and
`[1 / 16, 15 / 16]` to `x ≥ 5`. -/
noncomputable def exampleRRK1 (x : Fin 10) (y : Fin 2) : ℝ :=
  if (x : ℕ) < 5 then
    if y = 0 then 15 / 16 else 1 / 16
  else
    if y = 0 then 1 / 16 else 15 / 16

/-- Definitional unfolding of `exampleRRK1`. -/
lemma exampleRRK1_def :
    exampleRRK1 = fun (x : Fin 10) (y : Fin 2) ↦
      if (x : ℕ) < 5 then
        if y = 0 then 15 / 16 else 1 / 16
      else
        if y = 0 then 1 / 16 else 15 / 16 := by rfl

/-- Pointwise evaluation of `exampleRRK1`. -/
@[simp, grind =]
lemma exampleRRK1_apply (x : Fin 10) (y : Fin 2) :
    exampleRRK1 x y =
      if (x : ℕ) < 5 then
        if y = 0 then 15 / 16 else 1 / 16
      else
        if y = 0 then 1 / 16 else 15 / 16 := by rfl

/-- `exampleRRK1` is a discrete Markov kernel from `Fin 10` to `Fin 2`. -/
theorem isDiscreteMarkovKernel_exampleRRK1 : IsDiscreteMarkovKernel exampleRRK1 := by
  rw [isDiscreteMarkovKernel_iff]; intro x; rw [isProbDist_iff]
  refine ⟨fun y ↦ by rw [exampleRRK1_apply]; split_ifs <;> norm_num, ?_⟩
  rw [Fin.sum_univ_two, exampleRRK1_apply, exampleRRK1_apply]
  by_cases hx : (x : ℕ) < 5 <;> simp [hx] <;> norm_num

/-- `exampleRRK1` satisfies `(log 15)`-LDP. -/
theorem satisfiesLDP_exampleRRK1 : satisfiesLDP exampleRRK1 (Real.log 15) := by
  rw [satisfiesLDP_iff, Real.exp_log (by norm_num)]
  intro x x' y
  simp only [exampleRRK1_apply]
  split_ifs <;> norm_num

/-- `exampleRRK1` belongs to `ℳ(log (10 / 3), 1 / 20)`. -/
theorem exampleRRK1_mem_pmlMechanismClass :
    exampleRRK1 ∈ pmlMechanismClass (Fin 10) (Fin 2) (Real.log (10 / 3)) (1 / 20) := by
  rw [mem_pmlMechanismClass_iff (by norm_num) (by simp; norm_num)]
  refine ⟨isDiscreteMarkovKernel_exampleRRK1, fun y x x' ↦ ?_⟩
  rw [Real.exp_log (by norm_num), Fintype.card_fin]
  have hcol : (∑ z : Fin 10, exampleRRK1 z y) = 5 := by
    fin_cases y <;> simp [Fin.sum_univ_succ, exampleRRK1_apply] <;> norm_num
  rw [hcol, exampleRRK1_apply x y, exampleRRK1_apply x' y]
  split_ifs <;> norm_num

/-- `discreteDobrushinCoeff exampleRRK1 = 7 / 8` and
`xiCoeff (Fin 10) (log (10 / 3)) (1 / 20) = 7 / 8`. -/
theorem discreteDobrushinCoeff_exampleRRK1 :
    discreteDobrushinCoeff exampleRRK1 = 7 / 8 ∧
      xiCoeff (Fin 10) (Real.log (10 / 3)) (1 / 20) = 7 / 8 := by
  refine ⟨le_antisymm ?_ ?_, ?_⟩
  · rw [discreteDobrushinCoeff_le_iff]; intro x x'
    rw [finTvDist_apply, Fin.sum_univ_two, exampleRRK1_apply, exampleRRK1_apply,
      exampleRRK1_apply, exampleRRK1_apply]
    by_cases hx : (x : ℕ) < 5 <;> by_cases hx' : (x' : ℕ) < 5 <;>
      simp [hx, hx'] <;> norm_num
  · refine le_trans ?_ (finTvDist_le_discreteDobrushinCoeff exampleRRK1 0 5)
    rw [finTvDist_apply, Fin.sum_univ_two]; norm_num [exampleRRK1_apply]
  · rw [xiCoeff_apply, Real.exp_log (by norm_num), Fintype.card_fin]; norm_num

/-- Instantiated Corollary 1 for `exampleRRK1` in
`ℳ(log (10 / 3), 1 / 20)`:
`klDiv hKP.toPMF.toMeasure hKQ.toPMF.toMeasure ≤ ENNReal.ofReal ((7 / 8) * log (8 / 3) * δ)`. -/
theorem klDiv_toMeasure_outputMarginal_exampleRRK1_le
    {δ : ℝ} {P Q : Fin 10 → ℝ} (hP : P ∈ priorRegion (Fin 10) (1 / 20))
    (hQ : Q ∈ priorRegion (Fin 10) (1 / 20)) (hδ : finTvDist P Q ≤ δ) :
    let hKP := isProbDist_outputMarginal (mem_priorRegion_iff.mp hP).1
      isDiscreteMarkovKernel_exampleRRK1
    let hKQ := isProbDist_outputMarginal (mem_priorRegion_iff.mp hQ).1
      isDiscreteMarkovKernel_exampleRRK1
    klDiv hKP.toPMF.toMeasure hKQ.toPMF.toMeasure ≤
      ENNReal.ofReal ((7 / 8 : ℝ) * Real.log (8 / 3) * δ) := by
  have hbound := klDiv_toMeasure_outputMarginal_le_xiCoeff_mul
    (X := Fin 10) (Y := Fin 2) (K := exampleRRK1) (P := P) (Q := Q)
    (by norm_num) (by simp; norm_num) (Real.log_nonneg (by norm_num))
    exampleRRK1_mem_pmlMechanismClass hP hQ hδ
  dsimp only at hbound ⊢
  rw [discreteDobrushinCoeff_exampleRRK1.2, Fintype.card_fin, Real.exp_log (by norm_num)] at hbound
  have h83 : (1 - ((10 : ℕ) : ℝ) * (1 / 20)) * (10 / 3) + 1 = 8 / 3 := by norm_num
  rw [h83] at hbound
  exact hbound

/-- Instantiated Corollary 2 for `exampleRRK1`:
`hellingerSq hKP.toPMF.toMeasure hKQ.toPMF.toMeasure ≤ (7 / 8) * (2 - 4 / (√(8 / 3) + 1)) * δ`. -/
theorem hellingerSq_toMeasure_outputMarginal_exampleRRK1_le
    {δ : ℝ} {P Q : Fin 10 → ℝ} (hP : P ∈ priorRegion (Fin 10) (1 / 20))
    (hQ : Q ∈ priorRegion (Fin 10) (1 / 20)) (hδ : finTvDist P Q ≤ δ) :
    let hKP := isProbDist_outputMarginal (mem_priorRegion_iff.mp hP).1
      isDiscreteMarkovKernel_exampleRRK1
    let hKQ := isProbDist_outputMarginal (mem_priorRegion_iff.mp hQ).1
      isDiscreteMarkovKernel_exampleRRK1
    hellingerSq hKP.toPMF.toMeasure hKQ.toPMF.toMeasure ≤
      (7 / 8 : ℝ) * (2 - 4 / (Real.sqrt (8 / 3) + 1)) * δ := by
  have hbound := hellingerSq_toMeasure_outputMarginal_le_xiCoeff_mul
    (X := Fin 10) (Y := Fin 2) (K := exampleRRK1) (P := P) (Q := Q)
    (by norm_num) (by simp; norm_num) (Real.log_nonneg (by norm_num))
    exampleRRK1_mem_pmlMechanismClass hP hQ hδ
  dsimp only at hbound ⊢
  rw [discreteDobrushinCoeff_exampleRRK1.2, Fintype.card_fin, Real.exp_log (by norm_num)] at hbound
  have h83 : (1 - ((10 : ℕ) : ℝ) * (1 / 20)) * (10 / 3) + 1 = 8 / 3 := by norm_num
  rw [h83] at hbound
  exact hbound

/-- $5 \times 5$ circulant mechanism assigning `1 / 3` to outcomes `y ≡ x, x + 1, x + 2 (mod 5)`
and `0` otherwise. -/
noncomputable def exampleCirculantK2 (x y : Fin 5) : ℝ :=
  if ((y : ℕ) + 5 - (x : ℕ)) % 5 < 3 then 1 / 3 else 0

/-- Definitional unfolding of `exampleCirculantK2`. -/
lemma exampleCirculantK2_def :
    exampleCirculantK2 = fun x y : Fin 5 ↦
      if ((y : ℕ) + 5 - (x : ℕ)) % 5 < 3 then 1 / 3 else 0 := by rfl

/-- Pointwise evaluation of `exampleCirculantK2`. -/
@[simp, grind =]
lemma exampleCirculantK2_apply (x y : Fin 5) :
    exampleCirculantK2 x y =
      if ((y : ℕ) + 5 - (x : ℕ)) % 5 < 3 then 1 / 3 else 0 := by rfl

/-- `exampleCirculantK2` is a discrete Markov kernel on `Fin 5`. -/
theorem isDiscreteMarkovKernel_exampleCirculantK2 :
    IsDiscreteMarkovKernel exampleCirculantK2 := by
  rw [isDiscreteMarkovKernel_iff]; intro x; rw [isProbDist_iff]
  refine ⟨fun y ↦ by rw [exampleCirculantK2_apply]; split_ifs <;> norm_num, ?_⟩
  fin_cases x <;> simp [Fin.sum_univ_five, exampleCirculantK2_apply] <;> norm_num

/-- `exampleCirculantK2` has infinite LDP max-ratio (`ldpMaxRatio exampleCirculantK2 = ⊤`). -/
theorem ldpMaxRatio_exampleCirculantK2 : ldpMaxRatio exampleCirculantK2 = ⊤ := by
  rw [eq_top_iff, ldpMaxRatio_def]
  refine le_trans ?_ (le_iSup_of_le 0 (le_iSup_of_le 1 (le_iSup_of_le 0 le_rfl)))
  simp [ldpPairRatio_def, exampleCirculantK2_apply]

/-- `exampleCirculantK2` does not satisfy `ε`-LDP for any finite `ε : ℝ`. -/
theorem not_satisfiesLDP_exampleCirculantK2 (ε : ℝ) : ¬ satisfiesLDP exampleCirculantK2 ε := by
  rw [satisfiesLDP_iff_ldpMaxRatio_le isDiscreteMarkovKernel_exampleCirculantK2,
    ldpMaxRatio_exampleCirculantK2]
  simp [ENNReal.ofReal_ne_top]

/-- `exampleCirculantK2` belongs to `ℳ(log (10 / 3), 1 / 10)`. -/
theorem exampleCirculantK2_mem_pmlMechanismClass :
    exampleCirculantK2 ∈ pmlMechanismClass (Fin 5) (Fin 5) (Real.log (10 / 3)) (1 / 10) := by
  rw [mem_pmlMechanismClass_iff (by norm_num) (by simp; norm_num)]
  refine ⟨isDiscreteMarkovKernel_exampleCirculantK2, fun y x x' ↦ ?_⟩
  rw [Real.exp_log (by norm_num), Fintype.card_fin]
  have hcol : (∑ z : Fin 5, exampleCirculantK2 z y) = 1 := by
    fin_cases y <;> simp [Fin.sum_univ_five, exampleCirculantK2_apply] <;> norm_num
  have hle : exampleCirculantK2 x y ≤ 1 / 3 := by
    rw [exampleCirculantK2_apply]; split_ifs <;> norm_num
  have hnn : 0 ≤ exampleCirculantK2 x' y := isDiscreteMarkovKernel_exampleCirculantK2.nonneg x' y
  rw [hcol]; linarith

/-- `discreteDobrushinCoeff exampleCirculantK2 = 2 / 3` and
`xiCoeff (Fin 5) (log (10 / 3)) (1 / 10) = 7 / 8`. -/
theorem discreteDobrushinCoeff_exampleCirculantK2 :
    discreteDobrushinCoeff exampleCirculantK2 = 2 / 3 ∧
      xiCoeff (Fin 5) (Real.log (10 / 3)) (1 / 10) = 7 / 8 := by
  refine ⟨le_antisymm ?_ ?_, ?_⟩
  · rw [discreteDobrushinCoeff_le_iff]; intro x x'
    fin_cases x <;> fin_cases x' <;>
      simp [finTvDist_apply, Fin.sum_univ_five, exampleCirculantK2_apply] <;> norm_num
  · refine le_trans ?_ (finTvDist_le_discreteDobrushinCoeff exampleCirculantK2 0 2)
    simp [finTvDist_apply, Fin.sum_univ_five, exampleCirculantK2_apply]; norm_num
  · rw [xiCoeff_apply, Real.exp_log (by norm_num), Fintype.card_fin]; norm_num

/-- Instantiated Corollary 1 for `exampleCirculantK2` in
`ℳ(log (10 / 3), 1 / 10)`. -/
theorem klDiv_toMeasure_outputMarginal_exampleCirculantK2_le
    {δ : ℝ} {P Q : Fin 5 → ℝ} (hP : P ∈ priorRegion (Fin 5) (1 / 10))
    (hQ : Q ∈ priorRegion (Fin 5) (1 / 10)) (hδ : finTvDist P Q ≤ δ) :
    let hKP := isProbDist_outputMarginal (mem_priorRegion_iff.mp hP).1
      isDiscreteMarkovKernel_exampleCirculantK2
    let hKQ := isProbDist_outputMarginal (mem_priorRegion_iff.mp hQ).1
      isDiscreteMarkovKernel_exampleCirculantK2
    klDiv hKP.toPMF.toMeasure hKQ.toPMF.toMeasure ≤
      ENNReal.ofReal ((7 / 8 : ℝ) * Real.log (8 / 3) * δ) := by
  have hbound := klDiv_toMeasure_outputMarginal_le_xiCoeff_mul
    (X := Fin 5) (Y := Fin 5) (K := exampleCirculantK2) (P := P) (Q := Q)
    (by norm_num) (by simp; norm_num) (Real.log_nonneg (by norm_num))
    exampleCirculantK2_mem_pmlMechanismClass hP hQ hδ
  dsimp only at hbound ⊢
  rw [discreteDobrushinCoeff_exampleCirculantK2.2, Fintype.card_fin, Real.exp_log (by norm_num)]
    at hbound
  have h83 : (1 - ((5 : ℕ) : ℝ) * (1 / 10)) * (10 / 3) + 1 = 8 / 3 := by norm_num
  rw [h83] at hbound
  exact hbound

/-- Instantiated Corollary 2 for `exampleCirculantK2` (Figure 1(b)):
`hellingerSq hKP.toPMF.toMeasure hKQ.toPMF.toMeasure ≤ (7 / 8) * (2 - 4 / (√(8 / 3) + 1)) * δ`. -/
theorem hellingerSq_toMeasure_outputMarginal_exampleCirculantK2_le
    {δ : ℝ} {P Q : Fin 5 → ℝ} (hP : P ∈ priorRegion (Fin 5) (1 / 10))
    (hQ : Q ∈ priorRegion (Fin 5) (1 / 10)) (hδ : finTvDist P Q ≤ δ) :
    let hKP := isProbDist_outputMarginal (mem_priorRegion_iff.mp hP).1
      isDiscreteMarkovKernel_exampleCirculantK2
    let hKQ := isProbDist_outputMarginal (mem_priorRegion_iff.mp hQ).1
      isDiscreteMarkovKernel_exampleCirculantK2
    hellingerSq hKP.toPMF.toMeasure hKQ.toPMF.toMeasure ≤
      (7 / 8 : ℝ) * (2 - 4 / (Real.sqrt (8 / 3) + 1)) * δ := by
  have hbound := hellingerSq_toMeasure_outputMarginal_le_xiCoeff_mul
    (X := Fin 5) (Y := Fin 5) (K := exampleCirculantK2) (P := P) (Q := Q)
    (by norm_num) (by simp; norm_num) (Real.log_nonneg (by norm_num))
    exampleCirculantK2_mem_pmlMechanismClass hP hQ hδ
  dsimp only at hbound ⊢
  rw [discreteDobrushinCoeff_exampleCirculantK2.2, Fintype.card_fin, Real.exp_log (by norm_num)]
    at hbound
  have h83 : (1 - ((5 : ℕ) : ℝ) * (1 / 10)) * (10 / 3) + 1 = 8 / 3 := by norm_num
  rw [h83] at hbound
  exact hbound

end Example2

/-! ### 2. Example 3: Private Minimax Estimation Risk -/

section Example3

/-- First 4-outcome hypothesis distribution `P_{θ₀}(δ) = [1 / 4 - δ, 1 / 4 + δ, 1 / 4, 1 / 4]`
on `Fin 4`. -/
noncomputable def minimaxPrior0 (δ : ℝ) (x : Fin 4) : ℝ :=
  match x with
  | 0 => 1 / 4 - δ
  | 1 => 1 / 4 + δ
  | 2 => 1 / 4
  | 3 => 1 / 4

/-- Definitional unfolding of `minimaxPrior0`. -/
lemma minimaxPrior0_def (δ : ℝ) :
    minimaxPrior0 δ = fun x : Fin 4 ↦
      match x with
      | 0 => 1 / 4 - δ
      | 1 => 1 / 4 + δ
      | 2 => 1 / 4
      | 3 => 1 / 4 := by rfl

/-- Coordinate evaluations of `minimaxPrior0`. -/
@[simp, grind =] lemma minimaxPrior0_zero (δ : ℝ) : minimaxPrior0 δ 0 = 1 / 4 - δ := by rfl
@[simp, grind =] lemma minimaxPrior0_one (δ : ℝ) : minimaxPrior0 δ 1 = 1 / 4 + δ := by rfl
@[simp, grind =] lemma minimaxPrior0_two (δ : ℝ) : minimaxPrior0 δ 2 = 1 / 4 := by rfl
@[simp, grind =] lemma minimaxPrior0_three (δ : ℝ) : minimaxPrior0 δ 3 = 1 / 4 := by rfl

/-- Second 4-outcome hypothesis distribution `P_{θ₁}(δ) = [1 / 4 + δ, 1 / 4 - δ, 1 / 4, 1 / 4]`
on `Fin 4`. -/
noncomputable def minimaxPrior1 (δ : ℝ) (x : Fin 4) : ℝ :=
  match x with
  | 0 => 1 / 4 + δ
  | 1 => 1 / 4 - δ
  | 2 => 1 / 4
  | 3 => 1 / 4

/-- Definitional unfolding of `minimaxPrior1`. -/
lemma minimaxPrior1_def (δ : ℝ) :
    minimaxPrior1 δ = fun x : Fin 4 ↦
      match x with
      | 0 => 1 / 4 + δ
      | 1 => 1 / 4 - δ
      | 2 => 1 / 4
      | 3 => 1 / 4 := by rfl

/-- Coordinate evaluations of `minimaxPrior1`. -/
@[simp, grind =] lemma minimaxPrior1_zero (δ : ℝ) : minimaxPrior1 δ 0 = 1 / 4 + δ := by rfl
@[simp, grind =] lemma minimaxPrior1_one (δ : ℝ) : minimaxPrior1 δ 1 = 1 / 4 - δ := by rfl
@[simp, grind =] lemma minimaxPrior1_two (δ : ℝ) : minimaxPrior1 δ 2 = 1 / 4 := by rfl
@[simp, grind =] lemma minimaxPrior1_three (δ : ℝ) : minimaxPrior1 δ 3 = 1 / 4 := by rfl

/-- For `0 ≤ c` and `|δ| ≤ 1 / 4 - c`, `minimaxPrior0 δ ∈ priorRegion (Fin 4) c`. -/
theorem minimaxPrior0_mem_priorRegion {δ c : ℝ} (hc0 : 0 ≤ c) (hδ : |δ| ≤ 1 / 4 - c) :
    minimaxPrior0 δ ∈ priorRegion (Fin 4) c := by
  have hδ_le := abs_le.mp hδ
  rw [mem_priorRegion_iff]
  refine ⟨isProbDist_iff.mpr ⟨fun x ↦ ?_, ?_⟩, fun x ↦ ?_⟩
  · fin_cases x <;> simp <;> linarith
  · simp [Fin.sum_univ_four]; ring
  · fin_cases x <;> simp <;> linarith

/-- For `0 ≤ c` and `|δ| ≤ 1 / 4 - c`, `minimaxPrior1 δ ∈ priorRegion (Fin 4) c`. -/
theorem minimaxPrior1_mem_priorRegion {δ c : ℝ} (hc0 : 0 ≤ c) (hδ : |δ| ≤ 1 / 4 - c) :
    minimaxPrior1 δ ∈ priorRegion (Fin 4) c := by
  have hδ_le := abs_le.mp hδ
  rw [mem_priorRegion_iff]
  refine ⟨isProbDist_iff.mpr ⟨fun x ↦ ?_, ?_⟩, fun x ↦ ?_⟩
  · fin_cases x <;> simp <;> linarith
  · simp [Fin.sum_univ_four]; ring
  · fin_cases x <;> simp <;> linarith

/-- Boundary witness (`sections/fdiv.tex:63`): for `c = 1 / 8`, `δ = 3 / 16 ∈ (0, 1 / 4)`
violates `minimaxPrior0 δ ∈ priorRegion (Fin 4) c`, so membership requires `|δ| ≤ 1 / 4 - c`. -/
theorem not_mem_priorRegion_minimaxPrior0_example :
    minimaxPrior0 (3 / 16 : ℝ) ∉ priorRegion (Fin 4) (1 / 8) := by
  intro h
  have h0 := (mem_priorRegion_iff.mp h).2 0
  simp at h0
  norm_num at h0

/-- Total variation distance between `minimaxPrior0 δ` and `minimaxPrior1 δ` is `2 * |δ|`. -/
theorem finTvDist_minimaxPrior0_minimaxPrior1 (δ : ℝ) :
    finTvDist (minimaxPrior0 δ) (minimaxPrior1 δ) = 2 * |δ| := by
  rw [finTvDist_apply, Fin.sum_univ_four]
  simp only [Fin.isValue, minimaxPrior0_zero, minimaxPrior1_zero, minimaxPrior0_one,
    minimaxPrior1_one, minimaxPrior0_two, minimaxPrior1_two, minimaxPrior0_three,
    minimaxPrior1_three, sub_self, abs_zero, add_zero]
  have h1 : |(1 / 4 - δ) - (1 / 4 + δ)| = 2 * |δ| := by
    rw [show (1 / 4 - δ) - (1 / 4 + δ) = (-2 : ℝ) * δ by ring, abs_mul]; norm_num
  have h2 : |(1 / 4 + δ) - (1 / 4 - δ)| = 2 * |δ| := by
    rw [show (1 / 4 + δ) - (1 / 4 - δ) = (2 : ℝ) * δ by ring, abs_mul]; norm_num
  rw [h1, h2]; ring

/-- Total variation distance between `minimaxPrior0 (δ / 2)` and `minimaxPrior1 (δ / 2)` is
`|δ|`. -/
theorem finTvDist_minimaxPrior0_half_minimaxPrior1_half (δ : ℝ) :
    finTvDist (minimaxPrior0 (δ / 2)) (minimaxPrior1 (δ / 2)) = |δ| := by
  rw [finTvDist_minimaxPrior0_minimaxPrior1, abs_div, Nat.abs_ofNat]; ring

/-- **Single-sample private KL bound (half-shifted family, `sections/fdiv.tex:68-70`)**: for
`0 ≤ c ≤ 1 / 4`, `0 ≤ ε`, `0 ≤ δ`, `δ / 2 ≤ 1 / 4 - c`, and `K ∈ ℳ(ε, c)` on `Fin 4`,
`discreteFDiv klGen (outputMarginal (minimaxPrior0 (δ / 2)) K) ... ≤`
`Ξ(ε, c) log ((1 - 4c) e^ε + 1) δ`. -/
theorem discreteFDiv_klGen_outputMarginal_minimaxPrior_half_le
    {Y : Type*} [Fintype Y] {ε c δ : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / 4) (hε : 0 ≤ ε)
    (hδ0 : 0 ≤ δ) (hδ1 : δ / 2 ≤ 1 / 4 - c)
    {K : Fin 4 → Y → ℝ} (hK_mem : K ∈ pmlMechanismClass (Fin 4) Y ε c) :
    discreteFDiv klGen
        (outputMarginal (minimaxPrior0 (δ / 2)) K)
        (outputMarginal (minimaxPrior1 (δ / 2)) K) ≤
      xiCoeff (Fin 4) ε c * Real.log ((1 - 4 * c) * Real.exp ε + 1) * δ := by
  have hc1' : c ≤ 1 / (Fintype.card (Fin 4) : ℝ) := by simpa using hc1
  have hδ_half : 0 ≤ δ / 2 := by linarith
  have hab : |δ / 2| ≤ 1 / 4 - c := by rwa [abs_of_nonneg hδ_half]
  have hP0 := minimaxPrior0_mem_priorRegion hc0 hab
  have hP1 := minimaxPrior1_mem_priorRegion hc0 hab
  have htv : finTvDist (minimaxPrior0 (δ / 2)) (minimaxPrior1 (δ / 2)) ≤ δ := by
    rw [finTvDist_minimaxPrior0_half_minimaxPrior1_half, abs_of_nonneg hδ0]
  have hbound := discreteFDiv_klGen_outputMarginal_le_xiCoeff_mul hc0 hc1' hε hK_mem hP0 hP1 htv
  simpa [Fintype.card_fin] using hbound

/-- **Single-sample private KL bound (unshifted family, sharp factor `2 * δ`)**: for
`0 ≤ c ≤ 1 / 4`, `0 ≤ ε`, `0 ≤ δ ≤ 1 / 4 - c`, and `K ∈ ℳ(ε, c)` on `Fin 4`,
`discreteFDiv klGen (outputMarginal (minimaxPrior0 δ) K) ... ≤`
`Ξ(ε, c) log ((1 - 4c) e^ε + 1) (2 * δ)`. -/
theorem discreteFDiv_klGen_outputMarginal_minimaxPrior_le
    {Y : Type*} [Fintype Y] {ε c δ : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / 4) (hε : 0 ≤ ε)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 4 - c)
    {K : Fin 4 → Y → ℝ} (hK_mem : K ∈ pmlMechanismClass (Fin 4) Y ε c) :
    discreteFDiv klGen
        (outputMarginal (minimaxPrior0 δ) K)
        (outputMarginal (minimaxPrior1 δ) K) ≤
      xiCoeff (Fin 4) ε c * Real.log ((1 - 4 * c) * Real.exp ε + 1) * (2 * δ) := by
  have hc1' : c ≤ 1 / (Fintype.card (Fin 4) : ℝ) := by simpa using hc1
  have hab : |δ| ≤ 1 / 4 - c := by rwa [abs_of_nonneg hδ0]
  have hP0 := minimaxPrior0_mem_priorRegion hc0 hab
  have hP1 := minimaxPrior1_mem_priorRegion hc0 hab
  have htv : finTvDist (minimaxPrior0 δ) (minimaxPrior1 δ) ≤ 2 * δ := by
    rw [finTvDist_minimaxPrior0_minimaxPrior1, abs_of_nonneg hδ0]
  have hbound := discreteFDiv_klGen_outputMarginal_le_xiCoeff_mul hc0 hc1' hε hK_mem hP0 hP1 htv
  simpa [Fintype.card_fin] using hbound

private lemma fin4_kl_coeff_nonneg {ε c α : ℝ} (hc1 : c ≤ 1 / 4) (hε : 0 ≤ ε) (hα : 0 ≤ α) :
    0 ≤ xiCoeff (Fin 4) ε c * Real.log ((1 - 4 * c) * Real.exp ε + 1) * α := by
  have hlog : 0 ≤ Real.log ((1 - 4 * c) * Real.exp ε + 1) := by
    refine Real.log_nonneg ?_
    linarith [mul_nonneg (by linarith : 0 ≤ 1 - 4 * c) (Real.exp_pos ε).le]
  exact mul_nonneg (mul_nonneg (xiCoeff_nonneg hε (by simpa using hc1)) hlog) hα

private lemma klDiv_pi_le_of_klDiv_le {Y : Type*} [MeasurableSpace Y]
    {μ ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (n : ℕ) {B : ℝ} (hkl : klDiv μ ν ≤ ENNReal.ofReal B) :
    klDiv (sampleMeasure μ n) (sampleMeasure ν n) ≤ ENNReal.ofReal ((n : ℝ) * B) := by
  rw [sampleMeasure_def, sampleMeasure_def, InformationTheory.klDiv_pi_const, Fintype.card_fin]
  calc (n : ℝ≥0∞) * klDiv μ ν
      ≤ (n : ℝ≥0∞) * ENNReal.ofReal B := mul_le_mul_of_nonneg_left hkl zero_le
    _ = ENNReal.ofReal (n : ℝ) * ENNReal.ofReal B := by rw [ENNReal.ofReal_natCast]
    _ = ENNReal.ofReal ((n : ℝ) * B) := (ENNReal.ofReal_mul (Nat.cast_nonneg n)).symm

private lemma klDiv_toMeasure_outputMarginal_le_of_finTvDist_le
    {Y : Type*} [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {ε c α : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / 4) (hε : 0 ≤ ε)
    {K : Fin 4 → Y → ℝ} (hK_mem : K ∈ pmlMechanismClass (Fin 4) Y ε c)
    {P Q : Fin 4 → ℝ} (hP : P ∈ priorRegion (Fin 4) c) (hQ : Q ∈ priorRegion (Fin 4) c)
    (htv : finTvDist P Q ≤ α) :
    let hKP := isProbDist_outputMarginal (mem_priorRegion_iff.mp hP).1
      (mem_pmlMechanismClass_def_iff.mp hK_mem).1
    let hKQ := isProbDist_outputMarginal (mem_priorRegion_iff.mp hQ).1
      (mem_pmlMechanismClass_def_iff.mp hK_mem).1
    klDiv hKP.toPMF.toMeasure hKQ.toPMF.toMeasure ≤
      ENNReal.ofReal (xiCoeff (Fin 4) ε c * Real.log ((1 - 4 * c) * Real.exp ε + 1) * α) := by
  have hc1' : c ≤ 1 / (Fintype.card (Fin 4) : ℝ) := by simpa using hc1
  have h := klDiv_toMeasure_outputMarginal_le_xiCoeff_mul hc0 hc1' hε hK_mem hP hQ htv
  simpa [Fintype.card_fin] using h

/-- **$n$-sample tensorized private KL bound (half-shifted family, `sections/fdiv.tex:74-77`)**:
`klDiv (sampleMeasure Q₀ n) (sampleMeasure Q₁ n) ≤`
`ENNReal.ofReal (n * (xiCoeff (Fin 4) ε c * log ((1 - 4c) exp ε + 1) * δ))`. -/
theorem klDiv_pi_outputMarginal_minimaxPrior_half_le
    {Y : Type*} [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (n : ℕ) {ε c δ : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / 4) (hε : 0 ≤ ε)
    (hδ0 : 0 ≤ δ) (hδ1 : δ / 2 ≤ 1 / 4 - c)
    {K : Fin 4 → Y → ℝ} (hK_mem : K ∈ pmlMechanismClass (Fin 4) Y ε c) :
    let hKP0 := isProbDist_outputMarginal
      (mem_priorRegion_iff.mp
        (minimaxPrior0_mem_priorRegion (δ := δ / 2) (c := c) hc0
          (by rwa [abs_of_nonneg (by linarith)]))).1
      (mem_pmlMechanismClass_def_iff.mp hK_mem).1
    let hKP1 := isProbDist_outputMarginal
      (mem_priorRegion_iff.mp
        (minimaxPrior1_mem_priorRegion (δ := δ / 2) (c := c) hc0
          (by rwa [abs_of_nonneg (by linarith)]))).1
      (mem_pmlMechanismClass_def_iff.mp hK_mem).1
    klDiv (sampleMeasure hKP0.toPMF.toMeasure n) (sampleMeasure hKP1.toPMF.toMeasure n) ≤
      ENNReal.ofReal ((n : ℝ) *
        (xiCoeff (Fin 4) ε c * Real.log ((1 - 4 * c) * Real.exp ε + 1) * δ)) := by
  intro hKP0 hKP1
  have hab : |δ / 2| ≤ 1 / 4 - c := by rwa [abs_of_nonneg (by linarith)]
  have hP0 := minimaxPrior0_mem_priorRegion hc0 hab
  have hP1 := minimaxPrior1_mem_priorRegion hc0 hab
  have htv : finTvDist (minimaxPrior0 (δ / 2)) (minimaxPrior1 (δ / 2)) ≤ δ := by
    rw [finTvDist_minimaxPrior0_half_minimaxPrior1_half, abs_of_nonneg hδ0]
  have h1 := klDiv_toMeasure_outputMarginal_le_of_finTvDist_le hc0 hc1 hε hK_mem hP0 hP1 htv
  exact klDiv_pi_le_of_klDiv_le n h1

/-- **$n$-sample tensorized private KL bound (unshifted family, sharp factor `2 * δ`)**:
`klDiv (sampleMeasure Q₀ n) (sampleMeasure Q₁ n) ≤`
`ENNReal.ofReal (n * (xiCoeff (Fin 4) ε c * log ((1 - 4c) exp ε + 1) * (2 * δ)))`. -/
theorem klDiv_pi_outputMarginal_minimaxPrior_le
    {Y : Type*} [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (n : ℕ) {ε c δ : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / 4) (hε : 0 ≤ ε)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 4 - c)
    {K : Fin 4 → Y → ℝ} (hK_mem : K ∈ pmlMechanismClass (Fin 4) Y ε c) :
    let hKP0 := isProbDist_outputMarginal
      (mem_priorRegion_iff.mp
        (minimaxPrior0_mem_priorRegion (δ := δ) (c := c) hc0 (by rwa [abs_of_nonneg hδ0]))).1
      (mem_pmlMechanismClass_def_iff.mp hK_mem).1
    let hKP1 := isProbDist_outputMarginal
      (mem_priorRegion_iff.mp
        (minimaxPrior1_mem_priorRegion (δ := δ) (c := c) hc0 (by rwa [abs_of_nonneg hδ0]))).1
      (mem_pmlMechanismClass_def_iff.mp hK_mem).1
    klDiv (sampleMeasure hKP0.toPMF.toMeasure n) (sampleMeasure hKP1.toPMF.toMeasure n) ≤
      ENNReal.ofReal ((n : ℝ) *
        (xiCoeff (Fin 4) ε c * Real.log ((1 - 4 * c) * Real.exp ε + 1) * (2 * δ))) := by
  intro hKP0 hKP1
  have hab : |δ| ≤ 1 / 4 - c := by rwa [abs_of_nonneg hδ0]
  have hP0 := minimaxPrior0_mem_priorRegion hc0 hab
  have hP1 := minimaxPrior1_mem_priorRegion hc0 hab
  have htv : finTvDist (minimaxPrior0 δ) (minimaxPrior1 δ) ≤ 2 * δ := by
    rw [finTvDist_minimaxPrior0_minimaxPrior1, abs_of_nonneg hδ0]
  have h1 := klDiv_toMeasure_outputMarginal_le_of_finTvDist_le hc0 hc1 hε hK_mem hP0 hP1 htv
  exact klDiv_pi_le_of_klDiv_le n h1

/-- **Counterexample to literal single-sample KL bound (`sections/fdiv.tex:68-70`)**: for
`c = 1 / 20`, `ε = log 20`, `δ = 1 / 5 ≤ 1 / 4 - c`, and `K = idKernel ∈ ℳ(ε, c)`,
`minimaxPrior0 δ, minimaxPrior1 δ ∈ 𝒬_{Fin 4}(c)` satisfy
`Ξ(ε, c) log ((1 - 4c) e^ε + 1) δ = (1 / 5) log 17 < (2 / 5) log 9 = D(K ∘ P₀ ‖ K ∘ P₁)`. -/
theorem example3_literal_kl_factor_counterexample :
    let c : ℝ := 1 / 20
    let ε : ℝ := Real.log 20
    let δ : ℝ := 1 / 5
    let K : Fin 4 → Fin 4 → ℝ := idKernel
    let P0 := minimaxPrior0 δ
    let P1 := minimaxPrior1 δ
    let hP0 := minimaxPrior0_mem_priorRegion (δ := δ) (c := c)
      (by norm_num : (0 : ℝ) ≤ c) (by norm_num [c, δ])
    let hP1 := minimaxPrior1_mem_priorRegion (δ := δ) (c := c)
      (by norm_num : (0 : ℝ) ≤ c) (by norm_num [c, δ])
    let hK_mem : K ∈ pmlMechanismClass (Fin 4) (Fin 4) ε c := by
      have hlog20 : -Real.log (1 / 20 : ℝ) = Real.log 20 := by
        rw [one_div, Real.log_inv, neg_neg]
      simpa [ε, c, K, hlog20]
        using idKernel_mem_pmlMechanismClass_neg_log (X := Fin 4) (by norm_num : (0 : ℝ) < 1 / 20)
    let hKP0 := isProbDist_outputMarginal (mem_priorRegion_iff.mp hP0).1
      (mem_pmlMechanismClass_def_iff.mp hK_mem).1
    let hKP1 := isProbDist_outputMarginal (mem_priorRegion_iff.mp hP1).1
      (mem_pmlMechanismClass_def_iff.mp hK_mem).1
    discreteKLDiv (outputMarginal P0 K) (outputMarginal P1 K) = (2 / 5 : ℝ) * Real.log 9 ∧
    xiCoeff (Fin 4) ε c * Real.log ((1 - 4 * c) * Real.exp ε + 1) * δ = (1 / 5 : ℝ) * Real.log 17 ∧
    xiCoeff (Fin 4) ε c * Real.log ((1 - 4 * c) * Real.exp ε + 1) * δ <
      discreteKLDiv (outputMarginal P0 K) (outputMarginal P1 K) ∧
    ENNReal.ofReal (xiCoeff (Fin 4) ε c * Real.log ((1 - 4 * c) * Real.exp ε + 1) * δ) <
      klDiv hKP0.toPMF.toMeasure hKP1.toPMF.toMeasure := by
  intro c ε δ K P0 P1 hP0 hP1 hK_mem hKP0 hKP1
  have hid : ∀ P : Fin 4 → ℝ, outputMarginal P K = P := fun P ↦ by
    ext y; rw [outputMarginal_apply, Finset.sum_eq_single y]
    · simp [K]
    · intro x _ hxy; simp [K, idKernel_of_ne hxy]
    · intro hy; exact (hy (Finset.mem_univ y)).elim
  have hkl :
      discreteKLDiv (outputMarginal P0 K) (outputMarginal P1 K) = (2 / 5 : ℝ) * Real.log 9 := by
    rw [hid P0, hid P1, discreteKLDiv_eq_sum, Fin.sum_univ_four]
    simp only [Fin.isValue, P0, P1, minimaxPrior0_zero, minimaxPrior1_zero, minimaxPrior0_one,
      minimaxPrior1_one, minimaxPrior0_two, minimaxPrior1_two, minimaxPrior0_three,
      minimaxPrior1_three]
    norm_num [δ]
    rw [Real.log_div one_ne_zero (by norm_num), Real.log_one, zero_sub]
    ring
  have hrhs : xiCoeff (Fin 4) ε c * Real.log ((1 - 4 * c) * Real.exp ε + 1) * δ =
      (1 / 5 : ℝ) * Real.log 17 := by
    have hexp : Real.exp ε = 20 := Real.exp_log (by norm_num)
    have hxi : xiCoeff (Fin 4) ε c = 1 := by
      rw [xiCoeff_apply, Fintype.card_fin, hexp]; norm_num [c]
    rw [hxi, hexp]; norm_num [c, δ]; ring
  have hlt : (1 / 5 : ℝ) * Real.log 17 < (2 / 5 : ℝ) * Real.log 9 := by
    have hlog_lt : Real.log 17 < Real.log 81 := Real.log_lt_log (by norm_num) (by norm_num)
    have h81 : Real.log 81 = 2 * Real.log 9 := by
      rw [show (81 : ℝ) = 9 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith
  have hmeas_lt : ENNReal.ofReal
      (xiCoeff (Fin 4) ε c * Real.log ((1 - 4 * c) * Real.exp ε + 1) * δ) <
      klDiv hKP0.toPMF.toMeasure hKP1.toPMF.toMeasure := by
    have hpos : ∀ y : Fin 4, outputMarginal P1 K y = 0 → outputMarginal P0 K y = 0 := fun y hy ↦ by
      rw [hid P1] at hy; exfalso
      have := (mem_priorRegion_iff.mp hP1).2 y
      linarith [show (0 : ℝ) < c by norm_num [c]]
    have hkl_pos : 0 < discreteKLDiv (outputMarginal P0 K) (outputMarginal P1 K) := by
      rw [hkl]; exact mul_pos (by norm_num) (Real.log_pos (by norm_num))
    rw [klDiv_toPMF_toMeasure_eq_ofReal_discreteKLDiv hKP0 hKP1 hpos,
      ENNReal.ofReal_lt_ofReal_iff hkl_pos, hrhs, hkl]
    exact hlt
  refine ⟨hkl, hrhs, ?_, hmeas_lt⟩
  rw [hrhs, hkl]
  exact hlt

private lemma quarter_exp_le_half_one_sub_sqrt_one_sub_exp {t : ℝ} (ht : 0 ≤ t) :
    (1 / 4 : ℝ) * Real.exp (-t) ≤ (1 - Real.sqrt (1 - Real.exp (-t))) / 2 := by
  set z := Real.exp (-t)
  have hz_nn : 0 ≤ z := (Real.exp_pos (-t)).le
  have hz_le : z ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  have hsqrt : Real.sqrt (1 - z) ≤ 1 - z / 2 := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ 1 - z / 2)]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg z])
  linarith

private lemma zero_one_loss_triangle (t a b : Fin 2) :
    (if a = b then (0 : ℝ) else 1) ≤
      (if t = a then (0 : ℝ) else 1) + (if t = b then (0 : ℝ) else 1) := by
  fin_cases t <;> fin_cases a <;> fin_cases b <;> simp

/-- **Repaired sharp square-root Bretagnolle--Huber minimax risk lower bound on `minimaxRisk`**:
for `0 ≤ c ≤ 1 / 4`, `0 ≤ ε`, `K ∈ ℳ(ε, c)`, `P₀, P₁ ∈ 𝒬_{Fin 4}(c)` with `finTvDist P₀ P₁ ≤ α`,
and zero-one loss `l a b = if a = b then 0 else 1`, letting `B := Ξ(ε, c) log((1 - 4c)e^ε + 1) α`,
`ENNReal.ofReal ((1 - √(1 - exp (-n * B))) / 2) ≤ ProbabilityTheory.minimaxRisk ℓ P_iid`. -/
theorem minimaxRisk_iid_private_sqrt_lower_bound
    {Y : Type*} [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (n : ℕ) {ε c α : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / 4) (hε : 0 ≤ ε) (hα : 0 ≤ α)
    {K : Fin 4 → Y → ℝ} (hK_mem : K ∈ pmlMechanismClass (Fin 4) Y ε c)
    {P₀ P₁ : Fin 4 → ℝ} (hP₀ : P₀ ∈ priorRegion (Fin 4) c) (hP₁ : P₁ ∈ priorRegion (Fin 4) c)
    (htv : finTvDist P₀ P₁ ≤ α) :
    let hKP0 := isProbDist_outputMarginal (mem_priorRegion_iff.mp hP₀).1
      (mem_pmlMechanismClass_def_iff.mp hK_mem).1
    let hKP1 := isProbDist_outputMarginal (mem_priorRegion_iff.mp hP₁).1
      (mem_pmlMechanismClass_def_iff.mp hK_mem).1
    let P_iid : Kernel (Fin 2) (Fin n → Y) :=
      ⟨fun θ ↦ sampleMeasure (if θ = 0 then hKP0.toPMF.toMeasure else hKP1.toPMF.toMeasure) n,
        Measurable.of_discrete⟩
    let l : Fin 2 → Fin 2 → ℝ := fun a b ↦ if a = b then 0 else 1
    let B : ℝ := xiCoeff (Fin 4) ε c * Real.log ((1 - 4 * c) * Real.exp ε + 1) * α
    ENNReal.ofReal ((1 - Real.sqrt (1 - Real.exp (-(n : ℝ) * B))) / 2) ≤
      ProbabilityTheory.minimaxRisk (fun θ t ↦ ENNReal.ofReal (l t θ)) P_iid := by
  intro hKP0 hKP1 P_iid l B
  have : IsMarkovKernel P_iid := ⟨fun θ ↦ by dsimp [P_iid]; infer_instance⟩
  have hleCam := le_cam_minimaxRisk_triangle_tv_lower_bound P_iid l
    (fun a b ↦ by dsimp [l]; split_ifs <;> norm_num) zero_one_loss_triangle 0 1
    Measurable.of_discrete
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) hleCam
  have hl01 : l 0 1 = 1 := by simp [l]
  rw [hl01]
  have hkl1 := klDiv_toMeasure_outputMarginal_le_of_finTvDist_le hc0 hc1 hε hK_mem hP₀ hP₁ htv
  have hB : 0 ≤ B := fin4_kl_coeff_nonneg hc1 hε hα
  have hkl_pi : klDiv (P_iid 0) (P_iid 1) ≤ ENNReal.ofReal ((n : ℝ) * B) := by
    change klDiv (sampleMeasure hKP0.toPMF.toMeasure n) (sampleMeasure hKP1.toPMF.toMeasure n) ≤
      ENNReal.ofReal ((n : ℝ) * B)
    exact klDiv_pi_le_of_klDiv_le n hkl1
  have hfin : klDiv (P_iid 0) (P_iid 1) ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hkl_pi
  have hkl_real : (klDiv (P_iid 0) (P_iid 1)).toReal ≤ (n : ℝ) * B :=
    ENNReal.toReal_le_of_le_ofReal (mul_nonneg (Nat.cast_nonneg n) hB) hkl_pi
  have hbh := tvDist_sq_le_four_mul_one_sub_exp_neg_toReal_klDiv hfin
  have htv_sq : (tvDist (P_iid 0) (P_iid 1) / 2) ^ 2 ≤ 1 - Real.exp (-(n : ℝ) * B) := by
    have hexp_le : Real.exp (-(n : ℝ) * B) ≤ Real.exp (-(klDiv (P_iid 0) (P_iid 1)).toReal) :=
      Real.exp_le_exp.mpr (by linarith)
    linarith
  have htv_half : tvDist (P_iid 0) (P_iid 1) / 2 ≤ Real.sqrt (1 - Real.exp (-(n : ℝ) * B)) :=
    (Real.le_sqrt_of_sq_le htv_sq)
  linarith

/-- **Repaired exponential `1 / 4` Bretagnolle--Huber minimax risk lower bound on `minimaxRisk`**:
`ENNReal.ofReal ((1 / 4) * Real.exp (-n * B)) ≤ ProbabilityTheory.minimaxRisk ℓ P_iid`. -/
theorem minimaxRisk_iid_private_exp_lower_bound
    {Y : Type*} [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (n : ℕ) {ε c α : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / 4) (hε : 0 ≤ ε) (hα : 0 ≤ α)
    {K : Fin 4 → Y → ℝ} (hK_mem : K ∈ pmlMechanismClass (Fin 4) Y ε c)
    {P₀ P₁ : Fin 4 → ℝ} (hP₀ : P₀ ∈ priorRegion (Fin 4) c) (hP₁ : P₁ ∈ priorRegion (Fin 4) c)
    (htv : finTvDist P₀ P₁ ≤ α) :
    let hKP0 := isProbDist_outputMarginal (mem_priorRegion_iff.mp hP₀).1
      (mem_pmlMechanismClass_def_iff.mp hK_mem).1
    let hKP1 := isProbDist_outputMarginal (mem_priorRegion_iff.mp hP₁).1
      (mem_pmlMechanismClass_def_iff.mp hK_mem).1
    let P_iid : Kernel (Fin 2) (Fin n → Y) :=
      ⟨fun θ ↦ sampleMeasure (if θ = 0 then hKP0.toPMF.toMeasure else hKP1.toPMF.toMeasure) n,
        Measurable.of_discrete⟩
    let l : Fin 2 → Fin 2 → ℝ := fun a b ↦ if a = b then 0 else 1
    let B : ℝ := xiCoeff (Fin 4) ε c * Real.log ((1 - 4 * c) * Real.exp ε + 1) * α
    ENNReal.ofReal ((1 / 4 : ℝ) * Real.exp (-(n : ℝ) * B)) ≤
      ProbabilityTheory.minimaxRisk (fun θ t ↦ ENNReal.ofReal (l t θ)) P_iid := by
  intro hKP0 hKP1 P_iid l B
  have hB : 0 ≤ B := fin4_kl_coeff_nonneg hc1 hε hα
  have hnB : 0 ≤ (n : ℝ) * B := mul_nonneg (Nat.cast_nonneg n) hB
  refine le_trans (ENNReal.ofReal_le_ofReal ?_)
    (minimaxRisk_iid_private_sqrt_lower_bound n hc0 hc1 hε hα hK_mem hP₀ hP₁ htv)
  rw [neg_mul]
  exact quarter_exp_le_half_one_sub_sqrt_one_sub_exp hnB

/-- **Repaired sharp square-root Bretagnolle--Huber bound for deterministic estimators**:
`(1 - √(1 - exp (-n * B))) / 2 ≤ ⨅ θhat : (Fin n → Y) → Fin 2, ⨆ θ, P_θ{θhat ≠ θ}`. -/
theorem iInf_risk_iid_private_sqrt_lower_bound
    {Y : Type*} [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (n : ℕ) {ε c α : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / 4) (hε : 0 ≤ ε) (hα : 0 ≤ α)
    {K : Fin 4 → Y → ℝ} (hK_mem : K ∈ pmlMechanismClass (Fin 4) Y ε c)
    {P₀ P₁ : Fin 4 → ℝ} (hP₀ : P₀ ∈ priorRegion (Fin 4) c) (hP₁ : P₁ ∈ priorRegion (Fin 4) c)
    (htv : finTvDist P₀ P₁ ≤ α) :
    let hKP0 := isProbDist_outputMarginal (mem_priorRegion_iff.mp hP₀).1
      (mem_pmlMechanismClass_def_iff.mp hK_mem).1
    let hKP1 := isProbDist_outputMarginal (mem_priorRegion_iff.mp hP₁).1
      (mem_pmlMechanismClass_def_iff.mp hK_mem).1
    let Q : Fin 2 → Measure Y :=
      fun θ ↦ if θ = 0 then hKP0.toPMF.toMeasure else hKP1.toPMF.toMeasure
    let B : ℝ := xiCoeff (Fin 4) ε c * Real.log ((1 - 4 * c) * Real.exp ε + 1) * α
    (1 - Real.sqrt (1 - Real.exp (-(n : ℝ) * B))) / 2 ≤
      ⨅ θhat : (Fin n → Y) → Fin 2,
        ⨆ θ : Fin 2, (sampleMeasure (Q θ) n).real {y | θhat y ≠ θ} := by
  intro hKP0 hKP1 Q B
  have hQprob : ∀ θ : Fin 2, IsProbabilityMeasure (sampleMeasure (Q θ) n) := fun θ ↦ by
    dsimp [Q]; split_ifs <;> infer_instance
  let P_iid : Kernel (Fin 2) (Fin n → Y) :=
    ⟨fun θ ↦ sampleMeasure (Q θ) n, Measurable.of_discrete⟩
  let l : Fin 2 → Fin 2 → ℝ := fun a b ↦ if a = b then 0 else 1
  let ℓ : Fin 2 → Fin 2 → ℝ≥0∞ := fun θ t ↦ ENNReal.ofReal (l t θ)
  have hmin : ENNReal.ofReal ((1 - Real.sqrt (1 - Real.exp (-(n : ℝ) * B))) / 2) ≤
      ProbabilityTheory.minimaxRisk ℓ P_iid :=
    minimaxRisk_iid_private_sqrt_lower_bound n hc0 hc1 hε hα hK_mem hP₀ hP₁ htv
  refine le_ciInf fun θhat ↦ ?_
  let κ : Kernel (Fin n → Y) (Fin 2) := Kernel.deterministic θhat Measurable.of_discrete
  have hbdd :
      BddAbove (Set.range fun θ : Fin 2 ↦ (sampleMeasure (Q θ) n).real {y | θhat y ≠ θ}) :=
    ⟨1, by
      rintro _ ⟨θ, rfl⟩
      have := hQprob θ
      exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩
  have hsup_nn : 0 ≤ ⨆ θ : Fin 2, (sampleMeasure (Q θ) n).real {y | θhat y ≠ θ} :=
    le_ciSup_of_le hbdd 0 measureReal_nonneg
  have hrisk_eq : ∀ θ : Fin 2,
      estimatorRisk ℓ P_iid κ θ =
        ENNReal.ofReal ((sampleMeasure (Q θ) n).real {y | θhat y ≠ θ}) := fun θ ↦ by
    have := hQprob θ
    have hcomp : estimatorRisk ℓ P_iid κ θ = ∫⁻ y, ℓ θ (θhat y) ∂(P_iid θ) := by
      rw [estimatorRisk_def, Kernel.comp_apply,
        Measure.lintegral_bind (Kernel.aemeasurable _) (Measurable.of_discrete.aemeasurable)]
      refine lintegral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      dsimp only [κ]
      exact Kernel.lintegral_deterministic Measurable.of_discrete
    have hint : ∫⁻ y, ℓ θ (θhat y) ∂(P_iid θ) = (P_iid θ) {y | θhat y ≠ θ} := by
      calc ∫⁻ y, ℓ θ (θhat y) ∂(P_iid θ)
          = ∫⁻ y, {y : Fin n → Y | θhat y ≠ θ}.indicator 1 y ∂(P_iid θ) := by
            refine lintegral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
            dsimp [ℓ, l]
            by_cases hy : θhat y = θ <;> simp [hy]
        _ = (P_iid θ) {y | θhat y ≠ θ} := lintegral_indicator_one MeasurableSet.of_discrete
    rw [hcomp, hint]
    change (sampleMeasure (Q θ) n) {y | θhat y ≠ θ} =
      ENNReal.ofReal ((sampleMeasure (Q θ) n).real {y | θhat y ≠ θ})
    exact (ofReal_measureReal (measure_ne_top (sampleMeasure (Q θ) n) _)).symm
  have hle_enn : ENNReal.ofReal ((1 - Real.sqrt (1 - Real.exp (-(n : ℝ) * B))) / 2) ≤
      ENNReal.ofReal (⨆ θ : Fin 2, (sampleMeasure (Q θ) n).real {y | θhat y ≠ θ}) := by
    calc ENNReal.ofReal ((1 - Real.sqrt (1 - Real.exp (-(n : ℝ) * B))) / 2)
        ≤ ProbabilityTheory.minimaxRisk ℓ P_iid := hmin
      _ ≤ ⨆ θ : Fin 2, estimatorRisk ℓ P_iid κ θ :=
          minimaxRisk_le_iSup_estimatorRisk ℓ P_iid κ
      _ = ⨆ θ : Fin 2, ENNReal.ofReal ((sampleMeasure (Q θ) n).real {y | θhat y ≠ θ}) := by
          simp_rw [hrisk_eq]
      _ ≤ ENNReal.ofReal (⨆ θ : Fin 2, (sampleMeasure (Q θ) n).real {y | θhat y ≠ θ}) :=
          iSup_le fun θ ↦ ENNReal.ofReal_le_ofReal (le_ciSup hbdd θ)
  exact (ENNReal.ofReal_le_ofReal_iff hsup_nn).mp hle_enn

/-- **Repaired exponential `1 / 4` Bretagnolle--Huber bound for deterministic estimators**:
`(1 / 4) * Real.exp (-n * B) ≤ ⨅ θhat : (Fin n → Y) → Fin 2, ⨆ θ, P_θ{θhat ≠ θ}`. -/
theorem iInf_risk_iid_private_exp_lower_bound
    {Y : Type*} [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (n : ℕ) {ε c α : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / 4) (hε : 0 ≤ ε) (hα : 0 ≤ α)
    {K : Fin 4 → Y → ℝ} (hK_mem : K ∈ pmlMechanismClass (Fin 4) Y ε c)
    {P₀ P₁ : Fin 4 → ℝ} (hP₀ : P₀ ∈ priorRegion (Fin 4) c) (hP₁ : P₁ ∈ priorRegion (Fin 4) c)
    (htv : finTvDist P₀ P₁ ≤ α) :
    let hKP0 := isProbDist_outputMarginal (mem_priorRegion_iff.mp hP₀).1
      (mem_pmlMechanismClass_def_iff.mp hK_mem).1
    let hKP1 := isProbDist_outputMarginal (mem_priorRegion_iff.mp hP₁).1
      (mem_pmlMechanismClass_def_iff.mp hK_mem).1
    let Q : Fin 2 → Measure Y :=
      fun θ ↦ if θ = 0 then hKP0.toPMF.toMeasure else hKP1.toPMF.toMeasure
    let B : ℝ := xiCoeff (Fin 4) ε c * Real.log ((1 - 4 * c) * Real.exp ε + 1) * α
    (1 / 4 : ℝ) * Real.exp (-(n : ℝ) * B) ≤
      ⨅ θhat : (Fin n → Y) → Fin 2,
        ⨆ θ : Fin 2, (sampleMeasure (Q θ) n).real {y | θhat y ≠ θ} := by
  intro hKP0 hKP1 Q B
  have hB : 0 ≤ B := fin4_kl_coeff_nonneg hc1 hε hα
  have hnB : 0 ≤ (n : ℝ) * B := mul_nonneg (Nat.cast_nonneg n) hB
  have hq := quarter_exp_le_half_one_sub_sqrt_one_sub_exp hnB
  rw [← neg_mul] at hq
  exact hq.trans (iInf_risk_iid_private_sqrt_lower_bound n hc0 hc1 hε hα hK_mem hP₀ hP₁ htv)

/-- **Counterexample to literal Bretagnolle--Huber constant (`sections/fdiv.tex:81-85`)**:
for `n = 1`, `c = 1 / 8`, `ε = log 2`, `δ = 1 / 8`, and
`K = balancedOptimalKernel 0 1 ε c ∈ ℳ(ε, c)`, the minimax risk is strictly below
`(1 / 2) * exp (-n * Ξ(ε, c) * log ((1 - 4c) e^ε + 1) * δ)` (for half-shifted priors) and
even strictly below `(1 / 2) * exp (-n * Ξ(ε, c) * log ((1 - 4c) e^ε + 1) * (2 * δ))` (for
unshifted priors), showing the factor `1 / 2` fails even after correcting `δ → 2 * δ`. -/
theorem example3_literal_bh_const_counterexample :
    let c : ℝ := 1 / 8
    let ε : ℝ := Real.log 2
    let δ : ℝ := 1 / 8
    let K := balancedOptimalKernel (0 : Fin 4) 1 ε c
    let hK_mem : K ∈ pmlMechanismClass (Fin 4) (Fin 2) ε c := by
      have hcard : (Fintype.card (Fin 4) : ℝ) = 4 := by norm_num
      have hε_lt : ε < Real.log (2 / ((Fintype.card (Fin 4) : ℝ) * c)) := by
        rw [hcard]; dsimp only [ε, c]
        exact Real.log_lt_log (by norm_num) (by norm_num)
      have hbal := balancedOptimalKernel_mem_pmlMechanismClass_and_discreteDobrushinCoeff
        (X := Fin 4) (x₀ := 0) (x₁ := 1) (by decide)
        (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
        (by norm_num : (0 : ℝ) < 1 / 8)
        (by simp only [Fintype.card_fin]; norm_num [c])
        hε_lt
      exact hbal.1
    let hP0_half :=
      minimaxPrior0_mem_priorRegion (δ := δ / 2) (c := c) (by norm_num) (by norm_num [δ, c])
    let hP1_half :=
      minimaxPrior1_mem_priorRegion (δ := δ / 2) (c := c) (by norm_num) (by norm_num [δ, c])
    let hKP0_half := isProbDist_outputMarginal (mem_priorRegion_iff.mp hP0_half).1
      (mem_pmlMechanismClass_def_iff.mp hK_mem).1
    let hKP1_half := isProbDist_outputMarginal (mem_priorRegion_iff.mp hP1_half).1
      (mem_pmlMechanismClass_def_iff.mp hK_mem).1
    let P_half : Kernel (Fin 2) (Fin 1 → Fin 2) :=
      ⟨fun θ ↦
        sampleMeasure (if θ = 0 then hKP0_half.toPMF.toMeasure else hKP1_half.toPMF.toMeasure) 1,
        Measurable.of_discrete⟩
    let hP0_un :=
      minimaxPrior0_mem_priorRegion (δ := δ) (c := c) (by norm_num) (by norm_num [δ, c])
    let hP1_un :=
      minimaxPrior1_mem_priorRegion (δ := δ) (c := c) (by norm_num) (by norm_num [δ, c])
    let hKP0_un := isProbDist_outputMarginal (mem_priorRegion_iff.mp hP0_un).1
      (mem_pmlMechanismClass_def_iff.mp hK_mem).1
    let hKP1_un := isProbDist_outputMarginal (mem_priorRegion_iff.mp hP1_un).1
      (mem_pmlMechanismClass_def_iff.mp hK_mem).1
    let P_un : Kernel (Fin 2) (Fin 1 → Fin 2) :=
      ⟨fun θ ↦
        sampleMeasure (if θ = 0 then hKP0_un.toPMF.toMeasure else hKP1_un.toPMF.toMeasure) 1,
        Measurable.of_discrete⟩
    let l : Fin 2 → Fin 2 → ℝ := fun a b ↦ if a = b then 0 else 1
    let ℓ : Fin 2 → Fin 2 → ℝ≥0∞ := fun θ t ↦ ENNReal.ofReal (l t θ)
    ProbabilityTheory.minimaxRisk ℓ P_half < ENNReal.ofReal
        ((1 / 2 : ℝ) * Real.exp (-1 * (xiCoeff (Fin 4) ε c *
          Real.log ((1 - 4 * c) * Real.exp ε + 1) * δ))) ∧
      ProbabilityTheory.minimaxRisk ℓ P_un < ENNReal.ofReal
        ((1 / 2 : ℝ) * Real.exp (-1 * (xiCoeff (Fin 4) ε c *
          Real.log ((1 - 4 * c) * Real.exp ε + 1) * (2 * δ)))) := by
  intro c ε δ K hK_mem hP0_half hP1_half hKP0_half hKP1_half P_half
    hP0_un hP1_un hKP0_un hKP1_un P_un l ℓ
  have hexp : Real.exp ε = 2 := Real.exp_log (by norm_num)
  have hK_eval : K 0 0 = 3 / 4 ∧ K 1 0 = 1 / 4 ∧ K 2 0 = 1 / 2 ∧ K 3 0 = 1 / 2 ∧
      K 0 1 = 1 / 4 ∧ K 1 1 = 3 / 4 ∧ K 2 1 = 1 / 2 ∧ K 3 1 = 1 / 2 := by
    simp only [K, balancedOptimalKernel_def, binaryVecKernel_apply, balancedOptimalVec_apply,
      Fintype.card_fin, hexp]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [c]
  have hxi : xiCoeff (Fin 4) ε c = 1 / 2 := by
    rw [xiCoeff_apply, Fintype.card_fin, hexp]; norm_num [c]
  have hlog_val : Real.log ((1 - 4 * c) * Real.exp ε + 1) = Real.log 2 := by
    rw [hexp]; norm_num [c]
  let θhat : (Fin 1 → Fin 2) → Fin 2 := fun y ↦ if y 0 = 0 then 1 else 0
  let κ : Kernel (Fin 1 → Fin 2) (Fin 2) := Kernel.deterministic θhat Measurable.of_discrete
  have hrisk_eval : ∀ (α : ℝ) (hP : IsProbDist (outputMarginal (minimaxPrior0 α) K))
      (hQ : IsProbDist (outputMarginal (minimaxPrior1 α) K)),
      outputMarginal (minimaxPrior0 α) K 0 = 1 / 2 - α / 2 →
      outputMarginal (minimaxPrior1 α) K 1 = 1 / 2 - α / 2 →
      let P_k : Kernel (Fin 2) (Fin 1 → Fin 2) :=
        ⟨fun θ ↦ sampleMeasure (if θ = 0 then hP.toPMF.toMeasure else hQ.toPMF.toMeasure) 1,
          Measurable.of_discrete⟩
      ⨆ θ : Fin 2, estimatorRisk ℓ P_k κ θ ≤ ENNReal.ofReal (1 / 2 - α / 2) := by
    intro α hP hQ hm0 hm1 P_k
    have hcomp_det : ∀ θ : Fin 2,
        estimatorRisk ℓ P_k κ θ = ∫⁻ y, ℓ θ (θhat y) ∂(P_k θ) := fun θ ↦ by
      rw [estimatorRisk_def, Kernel.comp_apply,
        Measure.lintegral_bind (Kernel.aemeasurable _) (Measurable.of_discrete.aemeasurable)]
      refine lintegral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      simp [κ, Kernel.deterministic_apply, lintegral_dirac]
    refine ciSup_le fun θ ↦ ?_
    rw [hcomp_det θ, lintegral_fintype]
    let y0 : Fin 1 → Fin 2 := fun _ ↦ 0
    let y1 : Fin 1 → Fin 2 := fun _ ↦ 1
    have hsum_pi : ∀ f : (Fin 1 → Fin 2) → ℝ≥0∞,
        ∑ y : Fin 1 → Fin 2, f y = f y0 + f y1 := fun f ↦ by
      have huniv : (Finset.univ : Finset (Fin 1 → Fin 2)) = {y0, y1} := by
        ext y; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        by_cases hy : y 0 = 0
        · left; funext i; fin_cases i; exact hy
        · right; funext i; fin_cases i
          have hy1 : y 0 = 1 := by omega
          exact hy1
      rw [huniv, Finset.sum_pair (fun h ↦ by have := congrFun h 0; simp [y0, y1] at this)]
    fin_cases θ
    · dsimp
      rw [hsum_pi]
      have hl0 : ℓ 0 (θhat y0) = 1 := by simp [ℓ, l, θhat, y0]
      have hl1 : ℓ 0 (θhat y1) = 0 := by simp [ℓ, l, θhat, y1]
      have hm_y0 : (P_k 0) {y0} = ENNReal.ofReal (1 / 2 - α / 2) := by
        dsimp [P_k]
        rw [sampleMeasure_def, Measure.pi_singleton, Fin.prod_univ_one]
        simp only [y0]
        rw [hP.toMeasure_toPMF_singleton 0, hm0]
      rw [hl0, hl1, one_mul, zero_mul, add_zero, hm_y0]
    · dsimp
      rw [hsum_pi]
      have hl0 : ℓ 1 (θhat y0) = 0 := by simp [ℓ, l, θhat, y0]
      have hl1 : ℓ 1 (θhat y1) = 1 := by simp [ℓ, l, θhat, y1]
      have hm_y1 : (P_k 1) {y1} = ENNReal.ofReal (1 / 2 - α / 2) := by
        dsimp [P_k]
        rw [sampleMeasure_def, Measure.pi_singleton, Fin.prod_univ_one]
        simp only [y1]
        rw [hQ.toMeasure_toPMF_singleton 1, hm1]
      rw [hl0, hl1, zero_mul, one_mul, zero_add, hm_y1]
  have hm_half0 : outputMarginal (minimaxPrior0 (δ / 2)) K 0 = 1 / 2 - (δ / 2) / 2 := by
    rw [outputMarginal_apply, Fin.sum_univ_four]
    simp [hK_eval]; norm_num [δ]
  have hm_half1 : outputMarginal (minimaxPrior1 (δ / 2)) K 1 = 1 / 2 - (δ / 2) / 2 := by
    rw [outputMarginal_apply, Fin.sum_univ_four]
    simp [hK_eval]; norm_num [δ]
  have hm_un0 : outputMarginal (minimaxPrior0 δ) K 0 = 1 / 2 - δ / 2 := by
    rw [outputMarginal_apply, Fin.sum_univ_four]
    simp [hK_eval]; norm_num [δ]
  have hm_un1 : outputMarginal (minimaxPrior1 δ) K 1 = 1 / 2 - δ / 2 := by
    rw [outputMarginal_apply, Fin.sum_univ_four]
    simp [hK_eval]; norm_num [δ]
  have hr_half : ProbabilityTheory.minimaxRisk ℓ P_half ≤ ENNReal.ofReal (15 / 32 : ℝ) := by
    have hle := hrisk_eval (δ / 2) hKP0_half hKP1_half hm_half0 hm_half1
    change ⨆ θ : Fin 2, estimatorRisk ℓ P_half κ θ ≤ ENNReal.ofReal (1 / 2 - (δ / 2) / 2) at hle
    rw [show (1 / 2 : ℝ) - (δ / 2) / 2 = 15 / 32 by norm_num [δ]] at hle
    exact (minimaxRisk_le_iSup_estimatorRisk ℓ P_half κ).trans hle
  have hr_un : ProbabilityTheory.minimaxRisk ℓ P_un ≤ ENNReal.ofReal (7 / 16 : ℝ) := by
    have hle := hrisk_eval δ hKP0_un hKP1_un hm_un0 hm_un1
    change ⨆ θ : Fin 2, estimatorRisk ℓ P_un κ θ ≤ ENNReal.ofReal (1 / 2 - δ / 2) at hle
    rw [show (1 / 2 : ℝ) - δ / 2 = 7 / 16 by norm_num [δ]] at hle
    exact (minimaxRisk_le_iSup_estimatorRisk ℓ P_un κ).trans hle
  have hlt_half : (15 / 32 : ℝ) < (1 / 2 : ℝ) * Real.exp (-1 * (xiCoeff (Fin 4) ε c *
      Real.log ((1 - 4 * c) * Real.exp ε + 1) * δ)) := by
    rw [hxi, hlog_val]
    have hpow : (15 / 16 : ℝ) ^ 16 < (Real.exp (-(1 / 2 * Real.log 2 * δ))) ^ 16 := by
      rw [← Real.exp_nat_mul]
      have hexp1 : Real.exp ((16 : ℕ) * (-(1 / 2 * Real.log 2 * δ))) = 1 / 2 := by
        have harg : ((16 : ℕ) : ℝ) * (-(1 / 2 * Real.log 2 * δ)) = Real.log (1 / 2) := by
          rw [Real.log_div one_ne_zero two_ne_zero, Real.log_one, zero_sub]
          norm_num [δ]; ring
        rw [harg, Real.exp_log (by norm_num)]
      rw [hexp1]; norm_num
    have hbase :=
      (pow_lt_pow_iff_left₀ (by norm_num) (Real.exp_pos _).le (by norm_num : 16 ≠ 0)).mp hpow
    rw [neg_one_mul]
    linarith
  have hlt_un : (7 / 16 : ℝ) < (1 / 2 : ℝ) * Real.exp (-1 * (xiCoeff (Fin 4) ε c *
      Real.log ((1 - 4 * c) * Real.exp ε + 1) * (2 * δ))) := by
    rw [hxi, hlog_val]
    have hpow : (7 / 8 : ℝ) ^ 8 < (Real.exp (-(1 / 2 * Real.log 2 * (2 * δ)))) ^ 8 := by
      rw [← Real.exp_nat_mul]
      have hexp1 : Real.exp ((8 : ℕ) * (-(1 / 2 * Real.log 2 * (2 * δ)))) = 1 / 2 := by
        have harg : ((8 : ℕ) : ℝ) * (-(1 / 2 * Real.log 2 * (2 * δ))) = Real.log (1 / 2) := by
          rw [Real.log_div one_ne_zero two_ne_zero, Real.log_one, zero_sub]
          norm_num [δ]; ring
        rw [harg, Real.exp_log (by norm_num)]
      rw [hexp1]; norm_num
    have hbase :=
      (pow_lt_pow_iff_left₀ (by norm_num) (Real.exp_pos _).le (by norm_num : 8 ≠ 0)).mp hpow
    rw [neg_one_mul]
    linarith
  refine ⟨lt_of_le_of_lt hr_half ?_, lt_of_le_of_lt hr_un ?_⟩
  · exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos (by norm_num) (Real.exp_pos _))).mpr hlt_half
  · exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos (by norm_num) (Real.exp_pos _))).mpr hlt_un

/-- **Repaired sample-complexity lower bound for target minimax risk `R⋆ ≤ 1 / 4`**
(`sections/fdiv.tex:87-94`): from the sharp square-root Bretagnolle--Huber bound
`(1 - √(1 - exp (-n * B))) / 2 ≤ 1 / 4`, we get `log (4 / 3) ≤ n * B` (and `log (4 / 3) / B ≤ n`
when `0 < B`). -/
theorem sampleComplexity_quarter_ge_of_minimaxRisk_le
    (n : ℕ) {B Rstar : ℝ} (hB : 0 ≤ B)
    (hBH : (1 - Real.sqrt (1 - Real.exp (-(n : ℝ) * B))) / 2 ≤ Rstar)
    (hR : Rstar ≤ 1 / 4) :
    Real.log (4 / 3) ≤ (n : ℝ) * B ∧ (0 < B → Real.log (4 / 3) / B ≤ (n : ℝ)) := by
  have hsqrt : (1 / 2 : ℝ) ≤ Real.sqrt (1 - Real.exp (-(n : ℝ) * B)) := by linarith
  have hsq : (1 / 4 : ℝ) ≤ 1 - Real.exp (-(n : ℝ) * B) := by
    have h1 := pow_le_pow_left₀ (by norm_num) hsqrt 2
    have hsub : 0 ≤ 1 - Real.exp (-(n : ℝ) * B) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) n, hB]))
    rw [Real.sq_sqrt hsub] at h1
    linarith
  have hexp_le : Real.exp (-(n : ℝ) * B) ≤ 3 / 4 := by linarith
  have hinv_le : (4 / 3 : ℝ) ≤ Real.exp ((n : ℝ) * B) := by
    have hanti := inv_anti₀ (Real.exp_pos (-(n : ℝ) * B)) hexp_le
    have hneg : -(-(n : ℝ) * B) = (n : ℝ) * B := by ring
    rw [← Real.exp_neg, hneg] at hanti
    linarith
  have hlog : Real.log (4 / 3) ≤ (n : ℝ) * B :=
    (Real.log_le_iff_le_exp (by norm_num)).mpr hinv_le
  exact ⟨hlog, fun hB_pos ↦ (div_le_iff₀ hB_pos).mpr hlog⟩

/-- **Repaired sample-complexity lower bound for general threshold `0 < r < 1 / 4`**:
from `(1 / 4) * exp (-n * B) ≤ R⋆ ≤ r`, `log (1 / (4 * r)) ≤ n * B` and
`log (1 / (4 * r)) / B ≤ n`. -/
theorem sampleComplexity_ge_of_minimaxRisk_le
    (n : ℕ) {B r Rstar : ℝ} (hr0 : 0 < r)
    (hBH : (1 / 4 : ℝ) * Real.exp (-(n : ℝ) * B) ≤ Rstar) (hR : Rstar ≤ r) :
    Real.log (1 / (4 * r)) ≤ (n : ℝ) * B ∧ (0 < B → Real.log (1 / (4 * r)) / B ≤ (n : ℝ)) := by
  have hexp_le : Real.exp (-(n : ℝ) * B) ≤ 4 * r := by linarith
  have hinv_le : 1 / (4 * r) ≤ Real.exp ((n : ℝ) * B) := by
    have hanti := inv_anti₀ (Real.exp_pos (-(n : ℝ) * B)) hexp_le
    have hneg : -(-(n : ℝ) * B) = (n : ℝ) * B := by ring
    rwa [← Real.exp_neg, hneg, ← one_div] at hanti
  have hlog : Real.log (1 / (4 * r)) ≤ (n : ℝ) * B :=
    (Real.log_le_iff_le_exp (by positivity)).mpr hinv_le
  exact ⟨hlog, fun hB_pos ↦ (div_le_iff₀ hB_pos).mpr hlog⟩

/-- **End-to-end sample-complexity lower bound for `minimaxRisk ≤ 1 / 4` (Example 3,
`sections/fdiv.tex:87-94`)**: under `K ∈ ℳ(ε, c)` on `Fin 4` and `P₀, P₁ ∈ 𝒬_{Fin 4}(c)` with
`finTvDist P₀ P₁ ≤ α`, achieving private minimax risk `≤ ENNReal.ofReal (1 / 4)` forces
`log (4 / 3) ≤ n * B` (and `log (4 / 3) / B ≤ n` when `0 < B`), where
`B := Ξ(ε, c) * log ((1 - 4c) e^ε + 1) * α`. -/
theorem sampleComplexity_iid_private_quarter_ge
    {Y : Type*} [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (n : ℕ) {ε c α : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / 4) (hε : 0 ≤ ε) (hα : 0 ≤ α)
    {K : Fin 4 → Y → ℝ} (hK_mem : K ∈ pmlMechanismClass (Fin 4) Y ε c)
    {P₀ P₁ : Fin 4 → ℝ} (hP₀ : P₀ ∈ priorRegion (Fin 4) c) (hP₁ : P₁ ∈ priorRegion (Fin 4) c)
    (htv : finTvDist P₀ P₁ ≤ α)
    (hRisk :
      let hKP0 := isProbDist_outputMarginal (mem_priorRegion_iff.mp hP₀).1
        (mem_pmlMechanismClass_def_iff.mp hK_mem).1
      let hKP1 := isProbDist_outputMarginal (mem_priorRegion_iff.mp hP₁).1
        (mem_pmlMechanismClass_def_iff.mp hK_mem).1
      let P_iid : Kernel (Fin 2) (Fin n → Y) :=
        ⟨fun θ ↦ sampleMeasure (if θ = 0 then hKP0.toPMF.toMeasure else hKP1.toPMF.toMeasure) n,
          Measurable.of_discrete⟩
      let l : Fin 2 → Fin 2 → ℝ := fun a b ↦ if a = b then 0 else 1
      ProbabilityTheory.minimaxRisk (fun θ t ↦ ENNReal.ofReal (l t θ)) P_iid ≤
        ENNReal.ofReal (1 / 4 : ℝ)) :
    let B : ℝ := xiCoeff (Fin 4) ε c * Real.log ((1 - 4 * c) * Real.exp ε + 1) * α
    Real.log (4 / 3) ≤ (n : ℝ) * B ∧ (0 < B → Real.log (4 / 3) / B ≤ (n : ℝ)) := by
  intro B
  have hB : 0 ≤ B := fin4_kl_coeff_nonneg hc1 hε hα
  have hmin := (minimaxRisk_iid_private_sqrt_lower_bound n hc0 hc1 hε hα hK_mem hP₀ hP₁ htv).trans
    hRisk
  have hreal : (1 - Real.sqrt (1 - Real.exp (-(n : ℝ) * B))) / 2 ≤ (1 / 4 : ℝ) :=
    (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp hmin
  exact sampleComplexity_quarter_ge_of_minimaxRisk_le n hB le_rfl hreal

/-- **General low-privacy threshold for `Ξ(ε, c) = 1`**: for `0 < c ≤ 1 / |X|` on nonempty `X`,
if `log (2 / (|X| * c)) ≤ ε`, then `xiCoeff X ε c = 1`. -/
theorem xiCoeff_eq_one_of_log_two_div_card_mul_le {X : Type*} [Fintype X] [Nonempty X]
    {ε c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1 / (Fintype.card X : ℝ))
    (hε : Real.log (2 / ((Fintype.card X : ℝ) * c)) ≤ ε) :
    xiCoeff X ε c = 1 := by
  have hN : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  have hNc_pos : 0 < (Fintype.card X : ℝ) * c := mul_pos hN hc0
  have h1Nc : 0 ≤ 1 - (Fintype.card X : ℝ) * c := by linarith [(le_div_iff₀' hN).mp hc1]
  have hdenom : 0 < Real.exp ε * (1 - (Fintype.card X : ℝ) * c) + 1 :=
    add_pos_of_nonneg_of_pos (mul_nonneg (Real.exp_pos ε).le h1Nc) zero_lt_one
  have hexp_ge : 2 / ((Fintype.card X : ℝ) * c) ≤ Real.exp ε := by
    rw [← Real.exp_log (div_pos two_pos hNc_pos)]; exact Real.exp_le_exp.mpr hε
  have h2 : (2 : ℝ) ≤ Real.exp ε * ((Fintype.card X : ℝ) * c) := (div_le_iff₀ hNc_pos).mp hexp_ge
  rw [xiCoeff_apply, min_eq_right_iff, le_div_iff₀ hdenom]
  linarith

/-- **Low-privacy threshold for `Ξ(ε, c) = 1` when `4 ≤ |X|` (Example 3,
`sections/fdiv.tex:96`)**: for `0 < c ≤ 1 / |X|` and `4 ≤ |X|` (in particular `Fin 4`),
`log (1 / (2 * c)) ≤ ε` implies `xiCoeff X ε c = 1`. -/
theorem xiCoeff_eq_one_of_log_one_div_two_mul_le {X : Type*} [Fintype X]
    (hcard : 4 ≤ Fintype.card X) {ε c : ℝ}
    (hc0 : 0 < c) (hc1 : c ≤ 1 / (Fintype.card X : ℝ))
    (hε : Real.log (1 / (2 * c)) ≤ ε) :
    xiCoeff X ε c = 1 := by
  have hN_ge : (4 : ℝ) ≤ Fintype.card X := Nat.cast_le.mpr hcard
  have hN : (0 : ℝ) < Fintype.card X := by linarith
  have : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  refine xiCoeff_eq_one_of_log_two_div_card_mul_le hc0 hc1 (le_trans ?_ hε)
  refine Real.log_le_log (div_pos two_pos (mul_pos hN hc0)) ?_
  rw [div_le_div_iff₀ (mul_pos hN hc0) (by positivity : 0 < 2 * c)]
  nlinarith

end Example3

end Papers.arxiv_2601_09498
