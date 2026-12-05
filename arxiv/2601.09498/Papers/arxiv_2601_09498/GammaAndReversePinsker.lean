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

public import Papers.arxiv_2601_09498.BinaryExtremal

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Output Likelihood Ratio Bounds, Reverse Pinsker, and Private $f$-Divergences

This module formalizes Section IV (`sections/fdiv.tex`) and Appendix E (`sections/appendix.tex`)
of Leonhard Grosse, Sara Saeidian, Tobias J. Oechtering, and Mikael Skoglund, *Dobrushin
Coefficients of Private Mechanisms Beyond Local Differential Privacy* (`arXiv:2601.09498v2`):

1. **Extremal output likelihood ratios $\Gamma_{\max}(\varepsilon, c)$,
   $\Gamma_{\min}(\varepsilon, c)$ and Proposition 2**:
   `gammaUpperBound`, `gammaLowerBound`, `gammaRatioSet`, `gammaMax`, `gammaMin`,
   `le_outputMarginal_of_mem_priorRegion`, `outputMarginal_le_of_mem_priorRegion`,
   `sSup_outputMarginal_priorRegion`, `sInf_outputMarginal_priorRegion`,
   `outputMarginal_le_gammaUpperBound_mul`, `gammaLowerBound_mul_le_outputMarginal`,
   `outputMarginal_div_le_gammaUpperBound`, `gammaLowerBound_le_outputMarginal_div`,
   `gammaMax_le_gammaUpperBound`, `gammaLowerBound_le_gammaMin_of_nonempty`, and
   `gammaLowerBound_le_gammaMin`.
2. **Binette's reverse Pinsker inequality and private $f$-divergence
   bounds**: `binette_coeff_nonneg`, `discreteFDiv_le_of_convexOn_Icc`,
   `discreteDobrushinCoeff_le_maxTVContraction`,
   `discreteFDiv_outputMarginal_le_maxTVContraction_mul`,
   `discreteFDiv_outputMarginal_le_xiCoeff_mul`, and
   `discreteFDiv_outputMarginal_le_xiCoeff_mul_of_finTvDist_le`.
3. **Corollaries 1 and 2 and canonical
   `InformationTheory.{discreteKLDiv, klDiv, hellingerSq}` bridges**:
   `convexOn_klGen`, `klGen_binette_coeff`,
   `discreteFDiv_klGen_outputMarginal_le_xiCoeff_mul`,
   `discreteKLDiv_outputMarginal_le_xiCoeff_mul`,
   `klDiv_toMeasure_outputMarginal_le_xiCoeff_mul`,
   `klDiv_discreteMarkovToKernel_comp_le_xiCoeff_mul`, `convexOn_hellingerGen`,
   `hellingerGen_binette_coeff`, `discreteFDiv_hellingerGen_outputMarginal_le_xiCoeff_mul`,
   `discreteHellingerSq_outputMarginal_le_xiCoeff_mul`,
   `hellingerSq_toMeasure_outputMarginal_le_xiCoeff_mul`, and
   `hellingerSq_discreteMarkovToKernel_comp_le_xiCoeff_mul`.

## Source correspondence

- Section IV (`sections/fdiv.tex:1-18`)
  and Appendix E (`sections/appendix.tex:130-152`):
  `gammaUpperBound`, `gammaLowerBound`, `gammaRatioSet`, `gammaMax`, `gammaMin`,
  `le_outputMarginal_of_mem_priorRegion`, `outputMarginal_le_of_mem_priorRegion`,
  `sSup_outputMarginal_priorRegion`, `sInf_outputMarginal_priorRegion`,
  `outputMarginal_le_gammaUpperBound_mul`, `gammaLowerBound_mul_le_outputMarginal`,
  `gammaMax_le_gammaUpperBound`, `gammaLowerBound_le_gammaMin`,
  `discreteFDiv_le_of_convexOn_Icc`, `discreteFDiv_outputMarginal_le_maxTVContraction_mul`,
  `discreteFDiv_outputMarginal_le_xiCoeff_mul`.
- Section IV, Corollary 1 and Corollary 2:
  `convexOn_klGen`, `klGen_binette_coeff`,
  `discreteFDiv_klGen_outputMarginal_le_xiCoeff_mul`,
  `discreteKLDiv_outputMarginal_le_xiCoeff_mul`,
  `klDiv_toMeasure_outputMarginal_le_xiCoeff_mul`,
  `klDiv_discreteMarkovToKernel_comp_le_xiCoeff_mul`, `convexOn_hellingerGen`,
  `hellingerGen_binette_coeff`, `discreteFDiv_hellingerGen_outputMarginal_le_xiCoeff_mul`,
  `discreteHellingerSq_outputMarginal_le_xiCoeff_mul`,
  `hellingerSq_toMeasure_outputMarginal_le_xiCoeff_mul`,
  `hellingerSq_discreteMarkovToKernel_comp_le_xiCoeff_mul`.

## Formalization notes

None.
-/

public section

open ProbabilityTheory InformationTheory MeasureTheory
open scoped BigOperators ENNReal

namespace Papers.arxiv_2601_09498

/-! ### 1. Extremal Output Likelihood Ratios $\Gamma_{\max}(\varepsilon, c)$ and
$\Gamma_{\min}(\varepsilon, c)$ -/

section GammaBounds

variable {X Y : Type*}

/-- Closed-form upper bound `(1 - |X| * c) * exp ε + 1` on the output likelihood ratio
`outputMarginal P K y / outputMarginal Q K y` for `K ∈ ℳ(ε, c)` and `P, Q ∈ 𝒬_X(c)`. -/
noncomputable def gammaUpperBound (X : Type*) [Fintype X] (ε c : ℝ) : ℝ :=
  (1 - (Fintype.card X : ℝ) * c) * Real.exp ε + 1

/-- Definitional unfolding of `gammaUpperBound`. -/
lemma gammaUpperBound_def (X : Type*) [Fintype X] (ε c : ℝ) :
    gammaUpperBound X ε c = (1 - (Fintype.card X : ℝ) * c) * Real.exp ε + 1 := by rfl

/-- Pointwise evaluation of `gammaUpperBound`. -/
@[simp, grind =]
lemma gammaUpperBound_apply [Fintype X] (ε c : ℝ) :
    gammaUpperBound X ε c = (1 - (Fintype.card X : ℝ) * c) * Real.exp ε + 1 := by rfl

/-- Closed-form lower bound `((1 - |X| * c) * exp ε + 1)⁻¹` on the output likelihood ratio
`outputMarginal P K y / outputMarginal Q K y` for `K ∈ ℳ(ε, c)` and `P, Q ∈ 𝒬_X(c)`. -/
noncomputable def gammaLowerBound (X : Type*) [Fintype X] (ε c : ℝ) : ℝ :=
  ((1 - (Fintype.card X : ℝ) * c) * Real.exp ε + 1)⁻¹

/-- Definitional unfolding of `gammaLowerBound`. -/
lemma gammaLowerBound_def (X : Type*) [Fintype X] (ε c : ℝ) :
    gammaLowerBound X ε c = ((1 - (Fintype.card X : ℝ) * c) * Real.exp ε + 1)⁻¹ := by rfl

/-- Pointwise evaluation of `gammaLowerBound`. -/
@[simp, grind =]
lemma gammaLowerBound_apply [Fintype X] (ε c : ℝ) :
    gammaLowerBound X ε c = ((1 - (Fintype.card X : ℝ) * c) * Real.exp ε + 1)⁻¹ := by rfl

/-- `gammaLowerBound` is the reciprocal of `gammaUpperBound`. -/
lemma gammaLowerBound_eq_inv_gammaUpperBound [Fintype X] (ε c : ℝ) :
    gammaLowerBound X ε c = (gammaUpperBound X ε c)⁻¹ := by rfl

/-- For `c ≤ 1 / |X|` on nonempty `X`, `1 ≤ gammaUpperBound X ε c`. -/
lemma one_le_gammaUpperBound [Fintype X] [Nonempty X] (ε : ℝ) {c : ℝ}
    (hc1 : c ≤ 1 / (Fintype.card X : ℝ)) :
    1 ≤ gammaUpperBound X ε c := by
  have hN : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  have h1Nc : 0 ≤ 1 - (Fintype.card X : ℝ) * c := by linarith [(le_div_iff₀' hN).mp hc1]
  rw [gammaUpperBound_apply]
  linarith [mul_nonneg h1Nc (Real.exp_pos ε).le]

/-- For `c < 1 / |X|` on nonempty `X`, `1 < gammaUpperBound X ε c`. -/
lemma one_lt_gammaUpperBound [Fintype X] [Nonempty X] (ε : ℝ) {c : ℝ}
    (hc1 : c < 1 / (Fintype.card X : ℝ)) :
    1 < gammaUpperBound X ε c := by
  have hN : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  have h1Nc : 0 < 1 - (Fintype.card X : ℝ) * c := by linarith [(lt_div_iff₀' hN).mp hc1]
  rw [gammaUpperBound_apply]
  linarith [mul_pos h1Nc (Real.exp_pos ε)]

/-- For `c ≤ 1 / |X|` on nonempty `X`, `0 < gammaUpperBound X ε c`. -/
lemma gammaUpperBound_pos [Fintype X] [Nonempty X] (ε : ℝ) {c : ℝ}
    (hc1 : c ≤ 1 / (Fintype.card X : ℝ)) :
    0 < gammaUpperBound X ε c :=
  zero_lt_one.trans_le (one_le_gammaUpperBound ε hc1)

/-- For `c ≤ 1 / |X|` on nonempty `X`, `0 < gammaLowerBound X ε c`. -/
lemma gammaLowerBound_pos [Fintype X] [Nonempty X] (ε : ℝ) {c : ℝ}
    (hc1 : c ≤ 1 / (Fintype.card X : ℝ)) :
    0 < gammaLowerBound X ε c :=
  inv_pos.mpr (gammaUpperBound_pos ε hc1)

/-- For `c ≤ 1 / |X|` on nonempty `X`, `gammaLowerBound X ε c ≤ 1`. -/
lemma gammaLowerBound_le_one [Fintype X] [Nonempty X] (ε : ℝ) {c : ℝ}
    (hc1 : c ≤ 1 / (Fintype.card X : ℝ)) :
    gammaLowerBound X ε c ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_gammaUpperBound ε hc1)

/-- For `c < 1 / |X|` on nonempty `X`, `gammaLowerBound X ε c < 1`. -/
lemma gammaLowerBound_lt_one [Fintype X] [Nonempty X] (ε : ℝ) {c : ℝ}
    (hc1 : c < 1 / (Fintype.card X : ℝ)) :
    gammaLowerBound X ε c < 1 :=
  inv_lt_one_of_one_lt₀ (one_lt_gammaUpperBound ε hc1)

/-- Set of output likelihood ratios `outputMarginal P K y / outputMarginal Q K y` over all
priors `P, Q ∈ 𝒬_X(c)`, mechanisms `K ∈ ℳ(ε, c)`, and outcomes `y ∈ Y` with
`0 < outputMarginal Q K y`. -/
def gammaRatioSet (X Y : Type*) [Fintype X] [Fintype Y] (ε c : ℝ) : Set ℝ :=
  {r : ℝ | ∃ P ∈ priorRegion X c, ∃ Q ∈ priorRegion X c,
    ∃ K ∈ pmlMechanismClass X Y ε c, ∃ y : Y,
      0 < outputMarginal Q K y ∧ r = outputMarginal P K y / outputMarginal Q K y}

/-- Definitional unfolding of `gammaRatioSet`. -/
lemma gammaRatioSet_def (X Y : Type*) [Fintype X] [Fintype Y] (ε c : ℝ) :
    gammaRatioSet X Y ε c =
      {r : ℝ | ∃ P ∈ priorRegion X c, ∃ Q ∈ priorRegion X c,
        ∃ K ∈ pmlMechanismClass X Y ε c, ∃ y : Y,
          0 < outputMarginal Q K y ∧ r = outputMarginal P K y / outputMarginal Q K y} := by rfl

/-- Membership characterization for `gammaRatioSet`. -/
@[simp, grind =]
lemma mem_gammaRatioSet_iff [Fintype X] [Fintype Y] {ε c r : ℝ} :
    r ∈ gammaRatioSet X Y ε c ↔
      ∃ P ∈ priorRegion X c, ∃ Q ∈ priorRegion X c,
        ∃ K ∈ pmlMechanismClass X Y ε c, ∃ y : Y,
          0 < outputMarginal Q K y ∧ r = outputMarginal P K y / outputMarginal Q K y := Iff.rfl

/-- Supremum output likelihood ratio `Γ_max(ε, c)` over all `P, Q ∈ 𝒬_X(c)`, `K ∈ ℳ(ε, c)`,
and `y ∈ Y` with `0 < outputMarginal Q K y`. -/
noncomputable def gammaMax (X Y : Type*) [Fintype X] [Fintype Y] (ε c : ℝ) : ℝ :=
  sSup (gammaRatioSet X Y ε c)

/-- Definitional unfolding of `gammaMax`. -/
lemma gammaMax_def (X Y : Type*) [Fintype X] [Fintype Y] (ε c : ℝ) :
    gammaMax X Y ε c = sSup (gammaRatioSet X Y ε c) := by rfl

/-- Infimum output likelihood ratio `Γ_min(ε, c)` over all `P, Q ∈ 𝒬_X(c)`, `K ∈ ℳ(ε, c)`,
and `y ∈ Y` with `0 < outputMarginal Q K y`. -/
noncomputable def gammaMin (X Y : Type*) [Fintype X] [Fintype Y] (ε c : ℝ) : ℝ :=
  sInf (gammaRatioSet X Y ε c)

/-- Definitional unfolding of `gammaMin`. -/
lemma gammaMin_def (X Y : Type*) [Fintype X] [Fintype Y] (ε c : ℝ) :
    gammaMin X Y ε c = sInf (gammaRatioSet X Y ε c) := by rfl

/-- **Prior-region output marginal lower bound**: for `0 ≤ c ≤ 1 / |X|` on nonempty `X`,
any `P ∈ 𝒬_X(c)`, any kernel `K`, and any `y : Y`,
`c * (∑ x, K x y) + (1 - |X| * c) * min_x K x y ≤ outputMarginal P K y`. -/
theorem le_outputMarginal_of_mem_priorRegion [Fintype X] [Nonempty X]
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / (Fintype.card X : ℝ))
    {P : X → ℝ} (hP : P ∈ priorRegion X c) (K : X → Y → ℝ) (y : Y) :
    c * (∑ x : X, K x y) +
      (1 - (Fintype.card X : ℝ) * c) *
        Finset.inf' Finset.univ Finset.univ_nonempty (fun x ↦ K x y) ≤
      outputMarginal P K y := by
  have hN : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  have h1Nc : 0 ≤ 1 - (Fintype.card X : ℝ) * c := by linarith [(le_div_iff₀' hN).mp hc1]
  obtain ⟨W, hW, hPeq⟩ := (mem_priorRegion_iff_exists_affine hc0 hc1).mp hP
  have hPeval : P = fun x ↦ (1 - (Fintype.card X : ℝ) * c) * W x + c := funext hPeq
  rw [hPeval, outputMarginal_affine_const]
  set m := Finset.inf' Finset.univ Finset.univ_nonempty (fun x ↦ K x y)
  have hm : m ≤ outputMarginal W K y := by
    calc m = ∑ x : X, m * W x := by rw [← Finset.mul_sum, hW.sum_eq_one, mul_one]
      _ ≤ ∑ x : X, W x * K x y :=
        Finset.sum_le_sum fun x hx ↦ by
          rw [mul_comm (W x) (K x y)]
          exact mul_le_mul_of_nonneg_right (Finset.inf'_le (fun z ↦ K z y) hx) (hW.nonneg x)
      _ = outputMarginal W K y := (outputMarginal_apply W K y).symm
  linarith [mul_le_mul_of_nonneg_left hm h1Nc]

/-- **Prior-region output marginal upper bound**: for `0 ≤ c ≤ 1 / |X|` on nonempty `X`,
any `P ∈ 𝒬_X(c)`, any kernel `K`, and any `y : Y`,
`outputMarginal P K y ≤ c * (∑ x, K x y) + (1 - |X| * c) * max_x K x y`. -/
theorem outputMarginal_le_of_mem_priorRegion [Fintype X] [Nonempty X]
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / (Fintype.card X : ℝ))
    {P : X → ℝ} (hP : P ∈ priorRegion X c) (K : X → Y → ℝ) (y : Y) :
    outputMarginal P K y ≤
      c * (∑ x : X, K x y) +
        (1 - (Fintype.card X : ℝ) * c) *
          Finset.sup' Finset.univ Finset.univ_nonempty (fun x ↦ K x y) := by
  have hN : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  have h1Nc : 0 ≤ 1 - (Fintype.card X : ℝ) * c := by linarith [(le_div_iff₀' hN).mp hc1]
  obtain ⟨W, hW, hPeq⟩ := (mem_priorRegion_iff_exists_affine hc0 hc1).mp hP
  have hPeval : P = fun x ↦ (1 - (Fintype.card X : ℝ) * c) * W x + c := funext hPeq
  rw [hPeval, outputMarginal_affine_const]
  set M := Finset.sup' Finset.univ Finset.univ_nonempty (fun x ↦ K x y)
  have hM : outputMarginal W K y ≤ M := by
    calc outputMarginal W K y = ∑ x : X, W x * K x y := outputMarginal_apply W K y
      _ ≤ ∑ x : X, M * W x :=
        Finset.sum_le_sum fun x hx ↦ by
          rw [mul_comm (W x) (K x y)]
          exact mul_le_mul_of_nonneg_right (Finset.le_sup' (fun z ↦ K z y) hx) (hW.nonneg x)
      _ = M := by rw [← Finset.mul_sum, hW.sum_eq_one, mul_one]
  linarith [mul_le_mul_of_nonneg_left hM h1Nc]

/-- Exact supremum of `outputMarginal P K y` over `P ∈ 𝒬_X(c)` for `0 ≤ c ≤ 1 / |X|`. -/
theorem sSup_outputMarginal_priorRegion [Fintype X] [Nonempty X]
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / (Fintype.card X : ℝ)) (K : X → Y → ℝ) (y : Y) :
    sSup ((fun P ↦ outputMarginal P K y) '' priorRegion X c) =
      c * (∑ x : X, K x y) +
        (1 - (Fintype.card X : ℝ) * c) *
          Finset.sup' Finset.univ Finset.univ_nonempty (fun x ↦ K x y) := by
  classical
  set B := c * (∑ x : X, K x y) +
    (1 - (Fintype.card X : ℝ) * c) * Finset.sup' Finset.univ Finset.univ_nonempty (fun x ↦ K x y)
  have hle : ∀ r ∈ (fun P ↦ outputMarginal P K y) '' priorRegion X c, r ≤ B := by
    rintro _ ⟨P, hP, rfl⟩
    exact outputMarginal_le_of_mem_priorRegion hc0 hc1 hP K y
  obtain ⟨xStar, _, hxStar⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun x ↦ K x y)
  have hmem : B ∈ (fun P ↦ outputMarginal P K y) '' priorRegion X c := by
    refine ⟨vertexPrior c xStar, vertexPrior_mem_priorRegion hc0 hc1 xStar, ?_⟩
    dsimp only
    rw [outputMarginal_vertexPrior, ← hxStar]
  exact le_antisymm (csSup_le ⟨B, hmem⟩ hle) (le_csSup ⟨B, hle⟩ hmem)

/-- Exact infimum of `outputMarginal P K y` over `P ∈ 𝒬_X(c)` for `0 ≤ c ≤ 1 / |X|`. -/
theorem sInf_outputMarginal_priorRegion [Fintype X] [Nonempty X]
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / (Fintype.card X : ℝ)) (K : X → Y → ℝ) (y : Y) :
    sInf ((fun P ↦ outputMarginal P K y) '' priorRegion X c) =
      c * (∑ x : X, K x y) +
        (1 - (Fintype.card X : ℝ) * c) *
          Finset.inf' Finset.univ Finset.univ_nonempty (fun x ↦ K x y) := by
  classical
  set B := c * (∑ x : X, K x y) +
    (1 - (Fintype.card X : ℝ) * c) * Finset.inf' Finset.univ Finset.univ_nonempty (fun x ↦ K x y)
  have hge : ∀ r ∈ (fun P ↦ outputMarginal P K y) '' priorRegion X c, B ≤ r := by
    rintro _ ⟨P, hP, rfl⟩
    exact le_outputMarginal_of_mem_priorRegion hc0 hc1 hP K y
  obtain ⟨xStar, _, hxStar⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun x ↦ K x y)
  have hmem : B ∈ (fun P ↦ outputMarginal P K y) '' priorRegion X c := by
    refine ⟨vertexPrior c xStar, vertexPrior_mem_priorRegion hc0 hc1 xStar, ?_⟩
    dsimp only
    rw [outputMarginal_vertexPrior, ← hxStar]
  exact le_antisymm (csInf_le ⟨B, hge⟩ hmem) (le_csInf ⟨B, hmem⟩ hge)

/-- **Multiplicative upper bound on output distributions under `(ε, c)`-PML** (Appendix E): for
`0 ≤ c ≤ 1 / |X|`, `K ∈ ℳ(ε, c)`, `P, Q ∈ 𝒬_X(c)`, and `y : Y`,
`outputMarginal P K y ≤ ((1 - |X| * c) * exp ε + 1) * outputMarginal Q K y`. -/
theorem outputMarginal_le_gammaUpperBound_mul [Fintype X] [Fintype Y]
    {ε c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / (Fintype.card X : ℝ))
    {K : X → Y → ℝ} (hK_mem : K ∈ pmlMechanismClass X Y ε c)
    {P Q : X → ℝ} (hP : P ∈ priorRegion X c) (hQ : Q ∈ priorRegion X c) (y : Y) :
    outputMarginal P K y ≤ gammaUpperBound X ε c * outputMarginal Q K y := by
  have : Nonempty X := (mem_priorRegion_iff.mp hP).1.nonempty
  have hN : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  have h1Nc : 0 ≤ 1 - (Fintype.card X : ℝ) * c := by linarith [(le_div_iff₀' hN).mp hc1]
  obtain ⟨hK, hSup⟩ := (mem_pmlMechanismClass_iff_sup'_le hc0 hc1).mp hK_mem
  set S := ∑ x : X, K x y
  set M := Finset.sup' Finset.univ Finset.univ_nonempty (fun x ↦ K x y)
  set m := Finset.inf' Finset.univ Finset.univ_nonempty (fun x ↦ K x y)
  have hm_nn : 0 ≤ m := by
    obtain ⟨x₀, _, hx₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun x ↦ K x y)
    dsimp [m]; rw [hx₀]; exact hK.nonneg x₀ y
  have hP_le : outputMarginal P K y ≤ c * S + (1 - (Fintype.card X : ℝ) * c) * M :=
    outputMarginal_le_of_mem_priorRegion hc0 hc1 hP K y
  have hQ_ge : c * S + (1 - (Fintype.card X : ℝ) * c) * m ≤ outputMarginal Q K y :=
    le_outputMarginal_of_mem_priorRegion hc0 hc1 hQ K y
  have hM_le : M ≤ Real.exp ε * (c * S + (1 - (Fintype.card X : ℝ) * c) * m) := hSup y
  calc outputMarginal P K y
      ≤ c * S + (1 - (Fintype.card X : ℝ) * c) * M := hP_le
    _ ≤ c * S + (1 - (Fintype.card X : ℝ) * c) *
          (Real.exp ε * (c * S + (1 - (Fintype.card X : ℝ) * c) * m)) :=
        add_le_add_right (mul_le_mul_of_nonneg_left hM_le h1Nc) _
    _ ≤ (c * S + (1 - (Fintype.card X : ℝ) * c) * m) +
          (1 - (Fintype.card X : ℝ) * c) *
            (Real.exp ε * (c * S + (1 - (Fintype.card X : ℝ) * c) * m)) := by
        linarith [mul_nonneg h1Nc hm_nn]
    _ = gammaUpperBound X ε c * (c * S + (1 - (Fintype.card X : ℝ) * c) * m) := by
        rw [gammaUpperBound_apply]; ring
    _ ≤ gammaUpperBound X ε c * outputMarginal Q K y :=
        mul_le_mul_of_nonneg_left hQ_ge (gammaUpperBound_pos ε hc1).le

/-- **Multiplicative lower bound on output distributions under `(ε, c)`-PML** (Appendix E): for
`0 ≤ c ≤ 1 / |X|`, `K ∈ ℳ(ε, c)`, `P, Q ∈ 𝒬_X(c)`, and `y : Y`,
`((1 - |X| * c) * exp ε + 1)⁻¹ * outputMarginal Q K y ≤ outputMarginal P K y`. -/
theorem gammaLowerBound_mul_le_outputMarginal [Fintype X] [Fintype Y]
    {ε c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / (Fintype.card X : ℝ))
    {K : X → Y → ℝ} (hK_mem : K ∈ pmlMechanismClass X Y ε c)
    {P Q : X → ℝ} (hP : P ∈ priorRegion X c) (hQ : Q ∈ priorRegion X c) (y : Y) :
    gammaLowerBound X ε c * outputMarginal Q K y ≤ outputMarginal P K y := by
  have : Nonempty X := (mem_priorRegion_iff.mp hP).1.nonempty
  have hQ_le := outputMarginal_le_gammaUpperBound_mul hc0 hc1 hK_mem hQ hP y
  have hpos := gammaUpperBound_pos (X := X) ε hc1
  rw [gammaLowerBound_eq_inv_gammaUpperBound, inv_mul_le_iff₀ hpos]
  exact hQ_le

/-- **Ratio upper bound on output distributions under `(ε, c)`-PML**: when
`0 < outputMarginal Q K y`, `outputMarginal P K y / outputMarginal Q K y ≤ gammaUpperBound X ε c`.
-/
theorem outputMarginal_div_le_gammaUpperBound [Fintype X] [Fintype Y]
    {ε c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / (Fintype.card X : ℝ))
    {K : X → Y → ℝ} (hK_mem : K ∈ pmlMechanismClass X Y ε c)
    {P Q : X → ℝ} (hP : P ∈ priorRegion X c) (hQ : Q ∈ priorRegion X c) {y : Y}
    (hy : 0 < outputMarginal Q K y) :
    outputMarginal P K y / outputMarginal Q K y ≤ gammaUpperBound X ε c :=
  (div_le_iff₀ hy).mpr (outputMarginal_le_gammaUpperBound_mul hc0 hc1 hK_mem hP hQ y)

/-- **Ratio lower bound on output distributions under `(ε, c)`-PML**: when
`0 < outputMarginal Q K y`, `gammaLowerBound X ε c ≤ outputMarginal P K y / outputMarginal Q K y`.
-/
theorem gammaLowerBound_le_outputMarginal_div [Fintype X] [Fintype Y]
    {ε c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / (Fintype.card X : ℝ))
    {K : X → Y → ℝ} (hK_mem : K ∈ pmlMechanismClass X Y ε c)
    {P Q : X → ℝ} (hP : P ∈ priorRegion X c) (hQ : Q ∈ priorRegion X c) {y : Y}
    (hy : 0 < outputMarginal Q K y) :
    gammaLowerBound X ε c ≤ outputMarginal P K y / outputMarginal Q K y :=
  (le_div_iff₀ hy).mpr (gammaLowerBound_mul_le_outputMarginal hc0 hc1 hK_mem hP hQ y)

/-- For `c ≤ 1 / |X|` and `0 ≤ ε` on nonempty finite `X, Y`, `1 ∈ gammaRatioSet X Y ε c`. -/
lemma one_mem_gammaRatioSet [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {ε c : ℝ} (hc1 : c ≤ 1 / (Fintype.card X : ℝ)) (hε : 0 ≤ ε) :
    (1 : ℝ) ∈ gammaRatioSet X Y ε c := by
  let K : X → Y → ℝ := fun _ ↦ uniformDist Y
  have hK : IsDiscreteMarkovKernel K :=
    isDiscreteMarkovKernel_iff.mpr fun _ ↦ isProbDist_uniformDist Y
  have hmarg : ∀ P : X → ℝ, IsProbDist P → ∀ y : Y,
      outputMarginal P K y = 1 / (Fintype.card Y : ℝ) := fun P hP y ↦ by
    rw [outputMarginal_apply]
    change (∑ x : X, P x * uniformDist Y y) = 1 / (Fintype.card Y : ℝ)
    rw [uniformDist_apply Y y, ← one_div, ← Finset.sum_mul, hP.sum_eq_one, one_mul]
  have hK_mem : K ∈ pmlMechanismClass X Y ε c := by
    refine mem_pmlMechanismClass_def_iff.mpr ⟨hK, satisfiesEpscPML_iff.mpr fun P hP x y ↦ ?_⟩
    have hP_prob : IsProbDist P := (mem_priorRegion_iff.mp hP).1
    rw [hmarg P hP_prob y]
    change uniformDist Y y ≤ Real.exp ε * (1 / (Fintype.card Y : ℝ))
    rw [uniformDist_apply Y y, ← one_div]
    have hY : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.mpr Fintype.card_pos
    exact le_mul_of_one_le_left (by positivity) (Real.one_le_exp hε)
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  have hU : uniformDist X ∈ priorRegion X c := uniformDist_mem_priorRegion hc1
  have hy₀ : 0 < outputMarginal (uniformDist X) K y₀ := by
    rw [hmarg (uniformDist X) (isProbDist_uniformDist X) y₀]
    exact one_div_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  exact ⟨uniformDist X, hU, uniformDist X, hU, K, hK_mem, y₀, hy₀, (div_self hy₀.ne').symm⟩

/-- Nonemptiness of `gammaRatioSet X Y ε c` for `c ≤ 1 / |X|` and `0 ≤ ε`. -/
lemma gammaRatioSet_nonempty [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {ε c : ℝ} (hc1 : c ≤ 1 / (Fintype.card X : ℝ)) (hε : 0 ≤ ε) :
    (gammaRatioSet X Y ε c).Nonempty :=
  ⟨1, one_mem_gammaRatioSet hc1 hε⟩

/-- **Proposition 2 upper bound**: for `0 ≤ c ≤ 1 / |X|` on nonempty
`X`, `Γ_max(ε, c) ≤ (1 - |X| * c) * exp ε + 1`. -/
theorem gammaMax_le_gammaUpperBound [Fintype X] [Nonempty X] [Fintype Y]
    {ε c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / (Fintype.card X : ℝ)) :
    gammaMax X Y ε c ≤ gammaUpperBound X ε c := by
  rw [gammaMax_def]
  rcases (gammaRatioSet X Y ε c).eq_empty_or_nonempty with hemp | hne
  · rw [hemp, Real.sSup_empty]; exact (gammaUpperBound_pos ε hc1).le
  · refine csSup_le hne ?_
    rintro r ⟨P, hP, Q, hQ, K, hK_mem, y, hy, rfl⟩
    exact outputMarginal_div_le_gammaUpperBound hc0 hc1 hK_mem hP hQ hy

/-- **Proposition 2 lower bound under nonemptiness**: for
`0 ≤ c ≤ 1 / |X|`, `((1 - |X| * c) * exp ε + 1)⁻¹ ≤ Γ_min(ε, c)`. -/
theorem gammaLowerBound_le_gammaMin_of_nonempty [Fintype X] [Fintype Y]
    {ε c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / (Fintype.card X : ℝ))
    (hne : (gammaRatioSet X Y ε c).Nonempty) :
    gammaLowerBound X ε c ≤ gammaMin X Y ε c := by
  rw [gammaMin_def]
  refine le_csInf hne ?_
  rintro r ⟨P, hP, Q, hQ, K, hK_mem, y, hy, rfl⟩
  exact gammaLowerBound_le_outputMarginal_div hc0 hc1 hK_mem hP hQ hy

/-- **Proposition 2 lower bound**: for `0 ≤ c ≤ 1 / |X|` and `0 ≤ ε`
on nonempty `X, Y`, `((1 - |X| * c) * exp ε + 1)⁻¹ ≤ Γ_min(ε, c)`. -/
theorem gammaLowerBound_le_gammaMin [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {ε c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / (Fintype.card X : ℝ)) (hε : 0 ≤ ε) :
    gammaLowerBound X ε c ≤ gammaMin X Y ε c :=
  gammaLowerBound_le_gammaMin_of_nonempty hc0 hc1 (gammaRatioSet_nonempty hc1 hε)

end GammaBounds

/-! ### 2. Binette's Reverse Pinsker Inequality and General Private $f$-Divergence Bounds -/

section BinetteReversePinsker

variable {X Y : Type*}

private lemma sum_max_sub_zero_eq_finTvDist [Fintype Y] {P Q : Y → ℝ}
    (hP : IsProbDist P) (hQ : IsProbDist Q) :
    (∑ y : Y, max (P y - Q y) 0) = finTvDist P Q := by
  let dp : Y → ℝ := fun y ↦ max (P y - Q y) 0
  let dm : Y → ℝ := fun y ↦ max (Q y - P y) 0
  have hsub : ∀ y, dp y - dm y = P y - Q y := fun y ↦ by
    dsimp [dp, dm]
    rcases le_total (P y) (Q y) with hle | hge
    · rw [max_eq_right (sub_nonpos.mpr hle), max_eq_left (sub_nonneg.mpr hle)]; ring
    · rw [max_eq_left (sub_nonneg.mpr hge), max_eq_right (sub_nonpos.mpr hge)]; ring
  have hadd : ∀ y, dp y + dm y = |P y - Q y| := fun y ↦ by
    dsimp [dp, dm]
    rcases le_total (P y) (Q y) with hle | hge
    · rw [max_eq_right (sub_nonpos.mpr hle), max_eq_left (sub_nonneg.mpr hle),
        abs_of_nonpos (sub_nonpos.mpr hle)]; ring
    · rw [max_eq_left (sub_nonneg.mpr hge), max_eq_right (sub_nonpos.mpr hge),
        abs_of_nonneg (sub_nonneg.mpr hge)]; ring
  have hsum_sub : (∑ y : Y, dp y) - ∑ y : Y, dm y = 0 := by
    rw [← Finset.sum_sub_distrib]; simp_rw [hsub]
    rw [Finset.sum_sub_distrib, hP.sum_eq_one, hQ.sum_eq_one, sub_self]
  have hsum_add : (∑ y : Y, dp y) + ∑ y : Y, dm y = 2 * finTvDist P Q := by
    rw [← Finset.sum_add_distrib]; simp_rw [hadd]; rw [finTvDist_apply]; ring
  linarith

private lemma convexOn_secant_right {f : ℝ → ℝ} {γmin γmax t : ℝ}
    (hmin : γmin < 1) (hmax : 1 < γmax)
    (hf : ConvexOn ℝ (Set.Icc γmin γmax) f) (hf1 : f 1 = 0)
    (ht1 : 1 ≤ t) (ht2 : t ≤ γmax) :
    f t ≤ (f γmax / (γmax - 1)) * (t - 1) := by
  have hpos : 0 < γmax - 1 := sub_pos.mpr hmax
  set u := (γmax - t) / (γmax - 1)
  set v := (t - 1) / (γmax - 1)
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr ht2) hpos.le
  have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr ht1) hpos.le
  have huv : u + v = 1 := by
    dsimp [u, v]; rw [← add_div, show γmax - t + (t - 1) = γmax - 1 by ring, div_self hpos.ne']
  have hcomb : u • (1 : ℝ) + v • γmax = t := by
    change u * 1 + v * γmax = t; dsimp [u, v]; field_simp [hpos.ne']; ring
  have hineq := hf.2 ⟨hmin.le, hmax.le⟩ ⟨(hmin.trans hmax).le, le_rfl⟩ hu hv huv
  rw [hcomb, hf1] at hineq
  simp only [smul_eq_mul, mul_zero, zero_add] at hineq
  exact hineq.trans_eq (by dsimp [v]; ring)

private lemma convexOn_secant_left {f : ℝ → ℝ} {γmin γmax t : ℝ}
    (hmin : γmin < 1) (hmax : 1 < γmax)
    (hf : ConvexOn ℝ (Set.Icc γmin γmax) f) (hf1 : f 1 = 0)
    (ht1 : γmin ≤ t) (ht2 : t ≤ 1) :
    f t ≤ (f γmin / (1 - γmin)) * (1 - t) := by
  have hpos : 0 < 1 - γmin := sub_pos.mpr hmin
  set u := (t - γmin) / (1 - γmin)
  set v := (1 - t) / (1 - γmin)
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr ht1) hpos.le
  have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr ht2) hpos.le
  have huv : u + v = 1 := by
    dsimp [u, v]; rw [← add_div, show t - γmin + (1 - t) = 1 - γmin by ring, div_self hpos.ne']
  have hcomb : u • (1 : ℝ) + v • γmin = t := by
    change u * 1 + v * γmin = t; dsimp [u, v]; field_simp [hpos.ne']; ring
  have hineq := hf.2 ⟨hmin.le, hmax.le⟩ ⟨le_rfl, (hmin.trans hmax).le⟩ hu hv huv
  rw [hcomb, hf1] at hineq
  simp only [smul_eq_mul, mul_zero, zero_add] at hineq
  exact hineq.trans_eq (by dsimp [v]; ring)

/-- For `γmin < 1 < γmax` and `f` convex on `[γmin, γmax]` with `f 1 = 0`, Binette's secant
coefficient `f γmin / (1 - γmin) + f γmax / (γmax - 1)` is nonnegative. -/
lemma binette_coeff_nonneg {f : ℝ → ℝ} {γmin γmax : ℝ}
    (hmin : γmin < 1) (hmax : 1 < γmax)
    (hf : ConvexOn ℝ (Set.Icc γmin γmax) f) (hf1 : f 1 = 0) :
    0 ≤ f γmin / (1 - γmin) + f γmax / (γmax - 1) := by
  have h1 : 0 < 1 - γmin := sub_pos.mpr hmin
  have h2 : 0 < γmax - 1 := sub_pos.mpr hmax
  have h3 : 0 < γmax - γmin := by linarith
  set u := (γmax - 1) / (γmax - γmin)
  set v := (1 - γmin) / (γmax - γmin)
  have hu : 0 ≤ u := div_nonneg h2.le h3.le
  have hv : 0 ≤ v := div_nonneg h1.le h3.le
  have huv : u + v = 1 := by
    dsimp [u, v]
    rw [← add_div, show γmax - 1 + (1 - γmin) = γmax - γmin by ring, div_self h3.ne']
  have hcomb : u • γmin + v • γmax = 1 := by
    change u * γmin + v * γmax = 1; dsimp [u, v]; field_simp [h3.ne']; ring
  have hle : γmin ≤ γmax := (hmin.trans hmax).le
  have hineq := hf.2 ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hu hv huv
  rw [hcomb, hf1] at hineq
  simp only [smul_eq_mul] at hineq
  have hfac : u * f γmin + v * f γmax =
      ((1 - γmin) * (γmax - 1) / (γmax - γmin)) *
        (f γmin / (1 - γmin) + f γmax / (γmax - 1)) := by
    dsimp [u, v]; field_simp [h1.ne', h2.ne', h3.ne']
  rw [hfac] at hineq
  exact nonneg_of_mul_nonneg_right hineq (div_pos (mul_pos h1 h2) h3)

/-- **Binette's discrete reverse Pinsker inequality**: for probability distributions `P, Q` on `Y`
with `γmin * Q y ≤ P y ≤ γmax * Q y` (`γmin < 1 < γmax`) and convex `f` on `[γmin, γmax]` with
`f 1 = 0`, `discreteFDiv f P Q ≤ (f γmin / (1 - γmin) + f γmax / (γmax - 1)) * finTvDist P Q`. -/
theorem discreteFDiv_le_of_convexOn_Icc [Fintype Y] {f : ℝ → ℝ} {P Q : Y → ℝ}
    {γmin γmax : ℝ} (hP : IsProbDist P) (hQ : IsProbDist Q)
    (hmin : γmin < 1) (hmax : 1 < γmax)
    (hBounds : ∀ y : Y, γmin * Q y ≤ P y ∧ P y ≤ γmax * Q y)
    (hf : ConvexOn ℝ (Set.Icc γmin γmax) f) (hf1 : f 1 = 0) :
    discreteFDiv f P Q ≤
      (f γmin / (1 - γmin) + f γmax / (γmax - 1)) * finTvDist P Q := by
  classical
  set cL := f γmin / (1 - γmin)
  set cR := f γmax / (γmax - 1)
  have hpoint : ∀ y ∈ Finset.univ.filter (fun y : Y ↦ 0 < Q y),
      Q y * f (P y / Q y) ≤ cL * max (Q y - P y) 0 + cR * max (P y - Q y) 0 := by
    intro y hy
    have hQy : 0 < Q y := (Finset.mem_filter.mp hy).2
    have hlo : γmin ≤ P y / Q y := (le_div_iff₀ hQy).mpr (hBounds y).1
    have hhi : P y / Q y ≤ γmax := (div_le_iff₀ hQy).mpr (hBounds y).2
    rcases le_total (Q y) (P y) with hQP | hPQ
    · have ht1 : 1 ≤ P y / Q y := (one_le_div hQy).mpr hQP
      have hsec := convexOn_secant_right hmin hmax hf hf1 ht1 hhi
      have hmul := mul_le_mul_of_nonneg_left hsec hQy.le
      have hId : Q y * ((f γmax / (γmax - 1)) * (P y / Q y - 1)) = cR * (P y - Q y) := by
        dsimp [cR]; field_simp [hQy.ne']
      rw [hId] at hmul
      rw [max_eq_right (sub_nonpos.mpr hQP), max_eq_left (sub_nonneg.mpr hQP), mul_zero, zero_add]
      exact hmul
    · have ht1 : P y / Q y ≤ 1 := (div_le_one hQy).mpr hPQ
      have hsec := convexOn_secant_left hmin hmax hf hf1 hlo ht1
      have hmul := mul_le_mul_of_nonneg_left hsec hQy.le
      have hId : Q y * ((f γmin / (1 - γmin)) * (1 - P y / Q y)) = cL * (Q y - P y) := by
        dsimp [cL]; field_simp [hQy.ne']
      rw [hId] at hmul
      rw [max_eq_left (sub_nonneg.mpr hPQ), max_eq_right (sub_nonpos.mpr hPQ), mul_zero, add_zero]
      exact hmul
  have hsum_eq :
      (∑ y : Y with 0 < Q y, (cL * max (Q y - P y) 0 + cR * max (P y - Q y) 0)) =
        ∑ y : Y, (cL * max (Q y - P y) 0 + cR * max (P y - Q y) 0) := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun y _ hy ↦ ?_
    have hQy_le : Q y ≤ 0 :=
      not_lt.mp fun hpos ↦ hy (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hpos⟩)
    have hQy0 : Q y = 0 := le_antisymm hQy_le (hQ.nonneg y)
    have hPy0 : P y = 0 := by
      have hle := (hBounds y).2; rw [hQy0, mul_zero] at hle
      exact le_antisymm hle (hP.nonneg y)
    simp [hPy0, hQy0]
  calc discreteFDiv f P Q
      = ∑ y : Y with 0 < Q y, Q y * f (P y / Q y) := discreteFDiv_def f P Q
    _ ≤ ∑ y : Y with 0 < Q y, (cL * max (Q y - P y) 0 + cR * max (P y - Q y) 0) :=
        Finset.sum_le_sum hpoint
    _ = ∑ y : Y, (cL * max (Q y - P y) 0 + cR * max (P y - Q y) 0) := hsum_eq
    _ = cL * (∑ y : Y, max (Q y - P y) 0) + cR * (∑ y : Y, max (P y - Q y) 0) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = (cL + cR) * finTvDist P Q := by
        rw [sum_max_sub_zero_eq_finTvDist hQ hP, sum_max_sub_zero_eq_finTvDist hP hQ,
          finTvDist_comm Q P]; ring

private lemma bddAbove_maxTVContractionSet [Fintype X] [Nonempty X] [Fintype Y] (ε c : ℝ) :
    BddAbove {r : ℝ | ∃ K ∈ pmlMechanismClass X Y ε c, r = tvContraction K} := by
  refine ⟨1, ?_⟩
  rintro r ⟨K, hK_mem, rfl⟩
  rw [tvContraction_eq_discreteDobrushinCoeff]
  exact discreteDobrushinCoeff_le_one (mem_pmlMechanismClass_def_iff.mp hK_mem).1

/-- For any mechanism `K ∈ ℳ(ε, c)` on nonempty `X`,
`discreteDobrushinCoeff K ≤ maxTVContraction X Y ε c`. -/
lemma discreteDobrushinCoeff_le_maxTVContraction [Fintype X] [Nonempty X] [Fintype Y]
    {ε c : ℝ} {K : X → Y → ℝ} (hK_mem : K ∈ pmlMechanismClass X Y ε c) :
    discreteDobrushinCoeff K ≤ maxTVContraction X Y ε c := by
  rw [maxTVContraction_def, ← tvContraction_eq_discreteDobrushinCoeff]
  exact le_csSup (bddAbove_maxTVContractionSet ε c) ⟨K, hK_mem, rfl⟩

/-- **Private $f$-divergence bound in terms of `maxTVContraction`**:
for `0 ≤ c < 1 / |X|`, `K ∈ ℳ(ε, c)`, `P, Q ∈ 𝒬_X(c)`, and convex `f` on `[γmin, γmax]` with
`f 1 = 0`,
`discreteFDiv f (outputMarginal P K) (outputMarginal Q K) ≤`
`  maxTVContraction X Y ε c * (f γmin / (1 - γmin) + f γmax / (γmax - 1)) * finTvDist P Q`. -/
theorem discreteFDiv_outputMarginal_le_maxTVContraction_mul [Fintype X] [Fintype Y]
    {f : ℝ → ℝ} {ε c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1 / (Fintype.card X : ℝ))
    {K : X → Y → ℝ} (hK_mem : K ∈ pmlMechanismClass X Y ε c)
    {P Q : X → ℝ} (hP : P ∈ priorRegion X c) (hQ : Q ∈ priorRegion X c)
    (hf : ConvexOn ℝ (Set.Icc (gammaLowerBound X ε c) (gammaUpperBound X ε c)) f)
    (hf1 : f 1 = 0) :
    discreteFDiv f (outputMarginal P K) (outputMarginal Q K) ≤
      maxTVContraction X Y ε c *
        (f (gammaLowerBound X ε c) / (1 - gammaLowerBound X ε c) +
          f (gammaUpperBound X ε c) / (gammaUpperBound X ε c - 1)) *
        finTvDist P Q := by
  have hP_prob : IsProbDist P := (mem_priorRegion_iff.mp hP).1
  have hQ_prob : IsProbDist Q := (mem_priorRegion_iff.mp hQ).1
  have : Nonempty X := hP_prob.nonempty
  have hK : IsDiscreteMarkovKernel K := (mem_pmlMechanismClass_def_iff.mp hK_mem).1
  have hmin : gammaLowerBound X ε c < 1 := gammaLowerBound_lt_one ε hc1
  have hmax : 1 < gammaUpperBound X ε c := one_lt_gammaUpperBound ε hc1
  have hbin := discreteFDiv_le_of_convexOn_Icc
    (isProbDist_outputMarginal hP_prob hK) (isProbDist_outputMarginal hQ_prob hK)
    hmin hmax
    (fun y ↦ ⟨gammaLowerBound_mul_le_outputMarginal hc0 hc1.le hK_mem hP hQ y,
      outputMarginal_le_gammaUpperBound_mul hc0 hc1.le hK_mem hP hQ y⟩)
    hf hf1
  have hC_nn := binette_coeff_nonneg hmin hmax hf hf1
  have htv : finTvDist (outputMarginal P K) (outputMarginal Q K) ≤
      maxTVContraction X Y ε c * finTvDist P Q :=
    (finTvDist_outputMarginal_le_discreteDobrushinCoeff_mul K hP_prob hQ_prob).trans
      (mul_le_mul_of_nonneg_right (discreteDobrushinCoeff_le_maxTVContraction hK_mem)
        (finTvDist_nonneg P Q))
  calc discreteFDiv f (outputMarginal P K) (outputMarginal Q K)
      ≤ (f (gammaLowerBound X ε c) / (1 - gammaLowerBound X ε c) +
          f (gammaUpperBound X ε c) / (gammaUpperBound X ε c - 1)) *
          finTvDist (outputMarginal P K) (outputMarginal Q K) := hbin
    _ ≤ (f (gammaLowerBound X ε c) / (1 - gammaLowerBound X ε c) +
          f (gammaUpperBound X ε c) / (gammaUpperBound X ε c - 1)) *
          (maxTVContraction X Y ε c * finTvDist P Q) :=
        mul_le_mul_of_nonneg_left htv hC_nn
    _ = maxTVContraction X Y ε c *
          (f (gammaLowerBound X ε c) / (1 - gammaLowerBound X ε c) +
            f (gammaUpperBound X ε c) / (gammaUpperBound X ε c - 1)) *
          finTvDist P Q := by ring

/-- **Private $f$-divergence bound in terms of `xiCoeff` (`Ξ(ε, c)`)**: for `0 ≤ c < 1 / |X|`,
`K ∈ ℳ(ε, c)`, `P, Q ∈ 𝒬_X(c)`, and convex `f` on `[γmin, γmax]` with `f 1 = 0`,
`discreteFDiv f (outputMarginal P K) (outputMarginal Q K) ≤`
`  xiCoeff X ε c * (f γmin / (1 - γmin) + f γmax / (γmax - 1)) * finTvDist P Q`. -/
theorem discreteFDiv_outputMarginal_le_xiCoeff_mul [Fintype X] [Fintype Y]
    {f : ℝ → ℝ} {ε c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1 / (Fintype.card X : ℝ))
    {K : X → Y → ℝ} (hK_mem : K ∈ pmlMechanismClass X Y ε c)
    {P Q : X → ℝ} (hP : P ∈ priorRegion X c) (hQ : Q ∈ priorRegion X c)
    (hf : ConvexOn ℝ (Set.Icc (gammaLowerBound X ε c) (gammaUpperBound X ε c)) f)
    (hf1 : f 1 = 0) :
    discreteFDiv f (outputMarginal P K) (outputMarginal Q K) ≤
      xiCoeff X ε c *
        (f (gammaLowerBound X ε c) / (1 - gammaLowerBound X ε c) +
          f (gammaUpperBound X ε c) / (gammaUpperBound X ε c - 1)) *
        finTvDist P Q := by
  have hP_prob : IsProbDist P := (mem_priorRegion_iff.mp hP).1
  have hQ_prob : IsProbDist Q := (mem_priorRegion_iff.mp hQ).1
  have : Nonempty X := hP_prob.nonempty
  have hK : IsDiscreteMarkovKernel K := (mem_pmlMechanismClass_def_iff.mp hK_mem).1
  have hmin : gammaLowerBound X ε c < 1 := gammaLowerBound_lt_one ε hc1
  have hmax : 1 < gammaUpperBound X ε c := one_lt_gammaUpperBound ε hc1
  have hbin := discreteFDiv_le_of_convexOn_Icc
    (isProbDist_outputMarginal hP_prob hK) (isProbDist_outputMarginal hQ_prob hK)
    hmin hmax
    (fun y ↦ ⟨gammaLowerBound_mul_le_outputMarginal hc0 hc1.le hK_mem hP hQ y,
      outputMarginal_le_gammaUpperBound_mul hc0 hc1.le hK_mem hP hQ y⟩)
    hf hf1
  have hC_nn := binette_coeff_nonneg hmin hmax hf hf1
  have htv : finTvDist (outputMarginal P K) (outputMarginal Q K) ≤
      xiCoeff X ε c * finTvDist P Q :=
    (finTvDist_outputMarginal_le_discreteDobrushinCoeff_mul K hP_prob hQ_prob).trans
      (mul_le_mul_of_nonneg_right
        (discreteDobrushinCoeff_le_xiCoeff_of_mem_pmlMechanismClass hc0 hc1.le hK_mem)
        (finTvDist_nonneg P Q))
  calc discreteFDiv f (outputMarginal P K) (outputMarginal Q K)
      ≤ (f (gammaLowerBound X ε c) / (1 - gammaLowerBound X ε c) +
          f (gammaUpperBound X ε c) / (gammaUpperBound X ε c - 1)) *
          finTvDist (outputMarginal P K) (outputMarginal Q K) := hbin
    _ ≤ (f (gammaLowerBound X ε c) / (1 - gammaLowerBound X ε c) +
          f (gammaUpperBound X ε c) / (gammaUpperBound X ε c - 1)) *
          (xiCoeff X ε c * finTvDist P Q) :=
        mul_le_mul_of_nonneg_left htv hC_nn
    _ = xiCoeff X ε c *
          (f (gammaLowerBound X ε c) / (1 - gammaLowerBound X ε c) +
            f (gammaUpperBound X ε c) / (gammaUpperBound X ε c - 1)) *
          finTvDist P Q := by ring

/-- **Private $f$-divergence bound under `finTvDist P Q ≤ δ`**: replaces `finTvDist P Q` by any
upper bound `δ` when `0 ≤ ε`. -/
theorem discreteFDiv_outputMarginal_le_xiCoeff_mul_of_finTvDist_le [Fintype X] [Fintype Y]
    {f : ℝ → ℝ} {ε c δ : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1 / (Fintype.card X : ℝ)) (hε : 0 ≤ ε)
    {K : X → Y → ℝ} (hK_mem : K ∈ pmlMechanismClass X Y ε c)
    {P Q : X → ℝ} (hP : P ∈ priorRegion X c) (hQ : Q ∈ priorRegion X c)
    (hf : ConvexOn ℝ (Set.Icc (gammaLowerBound X ε c) (gammaUpperBound X ε c)) f)
    (hf1 : f 1 = 0) (hδ : finTvDist P Q ≤ δ) :
    discreteFDiv f (outputMarginal P K) (outputMarginal Q K) ≤
      xiCoeff X ε c *
        (f (gammaLowerBound X ε c) / (1 - gammaLowerBound X ε c) +
          f (gammaUpperBound X ε c) / (gammaUpperBound X ε c - 1)) * δ := by
  have : Nonempty X := (mem_priorRegion_iff.mp hP).1.nonempty
  have hmin : gammaLowerBound X ε c < 1 := gammaLowerBound_lt_one ε hc1
  have hmax : 1 < gammaUpperBound X ε c := one_lt_gammaUpperBound ε hc1
  refine (discreteFDiv_outputMarginal_le_xiCoeff_mul hc0 hc1 hK_mem hP hQ hf hf1).trans ?_
  exact mul_le_mul_of_nonneg_left hδ
    (mul_nonneg (xiCoeff_nonneg hε hc1.le) (binette_coeff_nonneg hmin hmax hf hf1))

end BinetteReversePinsker

/-! ### 3. Corollaries for Relative Entropy, Hellinger, and Canonical Bridges -/

section RelativeEntropyAndHellinger

variable {X Y : Type*}

/-- Normalization of `klGen` at `1`: `klGen 1 = 0`. -/
lemma klGen_one : klGen 1 = 0 := by simp [klGen_apply]

/-- Convexity of the Kullback--Leibler generator `klGen` (`t ↦ t * log t`) on `[0, ∞)`. -/
theorem convexOn_klGen : ConvexOn ℝ (Set.Ici 0) klGen := by
  rw [klGen_def]
  exact Real.convexOn_mul_log

/-- Closed-form Binette secant coefficient for `klGen` at reciprocal bounds `γ⁻¹` and `γ > 1`:
`klGen γ⁻¹ / (1 - γ⁻¹) + klGen γ / (γ - 1) = log γ`. -/
theorem klGen_binette_coeff {γ : ℝ} (hγ : 1 < γ) :
    klGen γ⁻¹ / (1 - γ⁻¹) + klGen γ / (γ - 1) = Real.log γ := by
  have hpos : 0 < γ := zero_lt_one.trans hγ
  have hsub : γ - 1 ≠ 0 := (sub_pos.mpr hγ).ne'
  have hinv_sub : 1 - γ⁻¹ ≠ 0 := (sub_pos.mpr (inv_lt_one_of_one_lt₀ hγ)).ne'
  simp only [klGen_apply, Real.log_inv]
  field_simp [hpos.ne', hsub, hinv_sub]
  ring

private lemma eq_uniformDist_of_mem_priorRegion_of_eq_one_div [Fintype X] [Nonempty X]
    {c : ℝ} (hc : c = 1 / (Fintype.card X : ℝ)) {P : X → ℝ} (hP : P ∈ priorRegion X c) :
    P = uniformDist X := by
  have hN : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨W, _, hPeq⟩ := (mem_priorRegion_iff_exists_affine (by rw [hc]; positivity) hc.le).mp hP
  ext x
  rw [hPeq x, uniformDist_apply X x, ← one_div, hc, mul_one_div_cancel hN.ne', sub_self,
    zero_mul, zero_add]

private lemma discreteFDiv_self [Fintype Y] {f : ℝ → ℝ} (hf1 : f 1 = 0) (P : Y → ℝ) :
    discreteFDiv f P P = 0 := by
  rw [discreteFDiv_def]
  refine Finset.sum_eq_zero fun y hy ↦ ?_
  have hpos : 0 < P y := (Finset.mem_filter.mp hy).2
  rw [div_self hpos.ne', hf1, mul_zero]

/-- **Corollary 1 (`\label{corr:relativeentropy}`, `discreteFDiv klGen`)**: for `0 ≤ c ≤ 1 / |X|`,
`0 ≤ ε`, `K ∈ ℳ(ε, c)`, and `P, Q ∈ 𝒬_X(c)` with `finTvDist P Q ≤ δ`,
`discreteFDiv klGen (outputMarginal P K) (outputMarginal Q K) ≤`
`  xiCoeff X ε c * Real.log ((1 - |X| * c) * Real.exp ε + 1) * δ`. -/
theorem discreteFDiv_klGen_outputMarginal_le_xiCoeff_mul [Fintype X] [Fintype Y]
    {ε c δ : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / (Fintype.card X : ℝ)) (hε : 0 ≤ ε)
    {K : X → Y → ℝ} (hK_mem : K ∈ pmlMechanismClass X Y ε c)
    {P Q : X → ℝ} (hP : P ∈ priorRegion X c) (hQ : Q ∈ priorRegion X c)
    (hδ : finTvDist P Q ≤ δ) :
    discreteFDiv klGen (outputMarginal P K) (outputMarginal Q K) ≤
      xiCoeff X ε c *
        Real.log ((1 - (Fintype.card X : ℝ) * c) * Real.exp ε + 1) * δ := by
  have : Nonempty X := (mem_priorRegion_iff.mp hP).1.nonempty
  rcases eq_or_lt_of_le hc1 with hc_eq | hc_lt
  · have hP_eq := eq_uniformDist_of_mem_priorRegion_of_eq_one_div hc_eq hP
    have hQ_eq := eq_uniformDist_of_mem_priorRegion_of_eq_one_div hc_eq hQ
    have hN : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
    rw [hP_eq, hQ_eq, discreteFDiv_self klGen_one, hc_eq, mul_one_div_cancel hN.ne',
      sub_self, zero_mul, zero_add, Real.log_one, mul_zero, zero_mul]
  · have hγ : 1 < gammaUpperBound X ε c := one_lt_gammaUpperBound ε hc_lt
    have hcvx : ConvexOn ℝ (Set.Icc (gammaLowerBound X ε c) (gammaUpperBound X ε c)) klGen :=
      convexOn_klGen.subset (fun t ht ↦ (gammaLowerBound_pos ε hc1).le.trans ht.1) (convex_Icc _ _)
    have hbound := discreteFDiv_outputMarginal_le_xiCoeff_mul_of_finTvDist_le
      hc0 hc_lt hε hK_mem hP hQ hcvx klGen_one hδ
    rwa [gammaLowerBound_eq_inv_gammaUpperBound, klGen_binette_coeff hγ,
      gammaUpperBound_apply] at hbound

/-- **Corollary 1 (`\label{corr:relativeentropy}`, `InformationTheory.discreteKLDiv`)**: when
`0 < outputMarginal Q K y` for all `y : Y`,
`InformationTheory.discreteKLDiv (outputMarginal P K) (outputMarginal Q K) ≤`
`  xiCoeff X ε c * Real.log ((1 - |X| * c) * Real.exp ε + 1) * δ`. -/
theorem discreteKLDiv_outputMarginal_le_xiCoeff_mul [Fintype X] [Fintype Y]
    {ε c δ : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / (Fintype.card X : ℝ)) (hε : 0 ≤ ε)
    {K : X → Y → ℝ} (hK_mem : K ∈ pmlMechanismClass X Y ε c)
    {P Q : X → ℝ} (hP : P ∈ priorRegion X c) (hQ : Q ∈ priorRegion X c)
    (hQ_pos : ∀ y : Y, 0 < outputMarginal Q K y) (hδ : finTvDist P Q ≤ δ) :
    discreteKLDiv (outputMarginal P K) (outputMarginal Q K) ≤
      xiCoeff X ε c *
        Real.log ((1 - (Fintype.card X : ℝ) * c) * Real.exp ε + 1) * δ := by
  rw [← discreteFDiv_klGen_eq_discreteKLDiv (outputMarginal P K) hQ_pos]
  exact discreteFDiv_klGen_outputMarginal_le_xiCoeff_mul hc0 hc1 hε hK_mem hP hQ hδ

private lemma outputMarginal_absCont_priorRegion [Fintype X] [Fintype Y]
    {ε c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / (Fintype.card X : ℝ))
    {K : X → Y → ℝ} (hK_mem : K ∈ pmlMechanismClass X Y ε c)
    {P Q : X → ℝ} (hP : P ∈ priorRegion X c) (hQ : Q ∈ priorRegion X c) :
    ∀ y : Y, outputMarginal Q K y = 0 → outputMarginal P K y = 0 := fun y hy ↦ by
  have hP_prob : IsProbDist P := (mem_priorRegion_iff.mp hP).1
  have hK : IsDiscreteMarkovKernel K := (mem_pmlMechanismClass_def_iff.mp hK_mem).1
  have hle := outputMarginal_le_gammaUpperBound_mul hc0 hc1 hK_mem hP hQ y
  rw [hy, mul_zero] at hle
  exact le_antisymm hle (outputMarginal_nonneg hP_prob.nonneg hK.nonneg y)

/-- **Corollary 1 for `InformationTheory.klDiv`**:
`klDiv hKP.toPMF.toMeasure hKQ.toPMF.toMeasure ≤`
`  ENNReal.ofReal (xiCoeff X ε c * log ((1 - |X| * c) * exp ε + 1) * δ)`. -/
theorem klDiv_toMeasure_outputMarginal_le_xiCoeff_mul [Fintype X] [Fintype Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {ε c δ : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / (Fintype.card X : ℝ)) (hε : 0 ≤ ε)
    {K : X → Y → ℝ} (hK_mem : K ∈ pmlMechanismClass X Y ε c)
    {P Q : X → ℝ} (hP : P ∈ priorRegion X c) (hQ : Q ∈ priorRegion X c)
    (hδ : finTvDist P Q ≤ δ) :
    let hKP := isProbDist_outputMarginal (mem_priorRegion_iff.mp hP).1
      (mem_pmlMechanismClass_def_iff.mp hK_mem).1
    let hKQ := isProbDist_outputMarginal (mem_priorRegion_iff.mp hQ).1
      (mem_pmlMechanismClass_def_iff.mp hK_mem).1
    klDiv hKP.toPMF.toMeasure hKQ.toPMF.toMeasure ≤
      ENNReal.ofReal (xiCoeff X ε c *
        Real.log ((1 - (Fintype.card X : ℝ) * c) * Real.exp ε + 1) * δ) := by
  intro hKP hKQ
  have hPQ_ac := outputMarginal_absCont_priorRegion hc0 hc1 hK_mem hP hQ
  rw [klDiv_toPMF_toMeasure_eq_ofReal_discreteKLDiv hKP hKQ hPQ_ac]
  have hkl_eq : discreteKLDiv (outputMarginal P K) (outputMarginal Q K) =
      discreteFDiv klGen (outputMarginal P K) (outputMarginal Q K) := by
    rw [discreteFDiv_def, discreteKLDiv_eq_sum,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun y : Y ↦ 0 < outputMarginal Q K y)]
    have hzero :
        ∑ y ∈ Finset.univ.filter (fun y : Y ↦ ¬ 0 < outputMarginal Q K y),
          outputMarginal P K y * Real.log (outputMarginal P K y / outputMarginal Q K y) = 0 :=
      Finset.sum_eq_zero fun y hy ↦ by
        rw [hPQ_ac y (le_antisymm (not_lt.mp (Finset.mem_filter.mp hy).2) (hKQ.nonneg y)),
          zero_mul]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    rw [klGen_apply, ← mul_assoc, mul_div_cancel₀ _ (Finset.mem_filter.mp hy).2.ne']
  rw [hkl_eq]
  exact ENNReal.ofReal_le_ofReal
    (discreteFDiv_klGen_outputMarginal_le_xiCoeff_mul hc0 hc1 hε hK_mem hP hQ hδ)

/-- **Corollary 1 for `discreteMarkovToKernel`**:
`klDiv (discreteMarkovToKernel hK ∘ₘ hP.toPMF.toMeasure)`
`  (discreteMarkovToKernel hK ∘ₘ hQ.toPMF.toMeasure) ≤`
`  ENNReal.ofReal (xiCoeff X ε c * Real.log ((1 - |X| * c) * Real.exp ε + 1) * δ)`. -/
theorem klDiv_discreteMarkovToKernel_comp_le_xiCoeff_mul [Fintype X] [Fintype Y]
    [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {ε c δ : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / (Fintype.card X : ℝ)) (hε : 0 ≤ ε)
    {K : X → Y → ℝ} (hK_mem : K ∈ pmlMechanismClass X Y ε c)
    {P Q : X → ℝ} (hP : P ∈ priorRegion X c) (hQ : Q ∈ priorRegion X c)
    (hδ : finTvDist P Q ≤ δ) :
    let hK := (mem_pmlMechanismClass_def_iff.mp hK_mem).1
    let hP_prob := (mem_priorRegion_iff.mp hP).1
    let hQ_prob := (mem_priorRegion_iff.mp hQ).1
    klDiv (discreteMarkovToKernel hK ∘ₘ hP_prob.toPMF.toMeasure)
        (discreteMarkovToKernel hK ∘ₘ hQ_prob.toPMF.toMeasure) ≤
      ENNReal.ofReal (xiCoeff X ε c *
        Real.log ((1 - (Fintype.card X : ℝ) * c) * Real.exp ε + 1) * δ) := by
  intro hK hP_prob hQ_prob
  rw [discreteMarkovToKernel_comp_toMeasure hK hP_prob,
    discreteMarkovToKernel_comp_toMeasure hK hQ_prob]
  exact klDiv_toMeasure_outputMarginal_le_xiCoeff_mul hc0 hc1 hε hK_mem hP hQ hδ

/-- Normalization of `hellingerGen` at `1`: `hellingerGen 1 = 0`. -/
lemma hellingerGen_one : hellingerGen 1 = 0 := by simp [hellingerGen_apply]

/-- Convexity of the squared Hellinger generator `hellingerGen` (`t ↦ (√t - 1)^2`) on `[0, ∞)`. -/
theorem convexOn_hellingerGen : ConvexOn ℝ (Set.Ici 0) hellingerGen := by
  refine ⟨convex_Ici 0, fun x hx y hy u v hu hv huv ↦ ?_⟩
  have hconc := Real.strictConcaveOn_sqrt.concaveOn.2 hx hy hu hv huv
  simp only [smul_eq_mul, hellingerGen_apply] at hconc ⊢
  have hexp {z : ℝ} (hz : 0 ≤ z) : (Real.sqrt z - 1) ^ 2 = z - 2 * Real.sqrt z + 1 := by
    rw [sub_sq, Real.sq_sqrt hz]; ring
  rw [hexp (add_nonneg (mul_nonneg hu hx) (mul_nonneg hv hy)), hexp hx, hexp hy]
  linarith

/-- Closed-form Binette secant coefficient for `hellingerGen` at reciprocal bounds `γ⁻¹` and
`γ > 1`: `hellingerGen γ⁻¹ / (1 - γ⁻¹) + hellingerGen γ / (γ - 1) = 2 - 4 / (√γ + 1)`. -/
theorem hellingerGen_binette_coeff {γ : ℝ} (hγ : 1 < γ) :
    hellingerGen γ⁻¹ / (1 - γ⁻¹) + hellingerGen γ / (γ - 1) =
      2 - 4 / (Real.sqrt γ + 1) := by
  have hpos : 0 < γ := zero_lt_one.trans hγ
  set s := Real.sqrt γ
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hpos
  have hs_sq : s ^ 2 = γ := Real.sq_sqrt hpos.le
  have hs_gt : 1 < s := by nlinarith [hs_sq, hs_pos]
  have hs_sub : s - 1 ≠ 0 := (sub_pos.mpr hs_gt).ne'
  have hs_add : s + 1 ≠ 0 := by linarith
  have hsub : γ - 1 ≠ 0 := (sub_pos.mpr hγ).ne'
  have hinv_sub : 1 - γ⁻¹ ≠ 0 := (sub_pos.mpr (inv_lt_one_of_one_lt₀ hγ)).ne'
  simp only [hellingerGen_apply, Real.sqrt_inv]
  change (s⁻¹ - 1) ^ 2 / (1 - γ⁻¹) + (s - 1) ^ 2 / (γ - 1) = 2 - 4 / (s + 1)
  rw [← hs_sq] at hsub hinv_sub ⊢
  field_simp [hs_pos.ne', hs_sub, hs_add, hsub, hinv_sub]
  ring

/-- **Corollary 2 (`\label{corr:hellinger}`, `discreteFDiv hellingerGen`)**: for `0 ≤ c ≤ 1 / |X|`,
`0 ≤ ε`, `K ∈ ℳ(ε, c)`, and `P, Q ∈ 𝒬_X(c)` with `finTvDist P Q ≤ δ`,
`discreteFDiv hellingerGen (outputMarginal P K) (outputMarginal Q K) ≤`
`  xiCoeff X ε c * (2 - 4 / (Real.sqrt ((1 - |X| * c) * Real.exp ε + 1) + 1)) * δ`. -/
theorem discreteFDiv_hellingerGen_outputMarginal_le_xiCoeff_mul [Fintype X] [Fintype Y]
    {ε c δ : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / (Fintype.card X : ℝ)) (hε : 0 ≤ ε)
    {K : X → Y → ℝ} (hK_mem : K ∈ pmlMechanismClass X Y ε c)
    {P Q : X → ℝ} (hP : P ∈ priorRegion X c) (hQ : Q ∈ priorRegion X c)
    (hδ : finTvDist P Q ≤ δ) :
    discreteFDiv hellingerGen (outputMarginal P K) (outputMarginal Q K) ≤
      xiCoeff X ε c *
        (2 - 4 / (Real.sqrt ((1 - (Fintype.card X : ℝ) * c) * Real.exp ε + 1) + 1)) * δ := by
  have : Nonempty X := (mem_priorRegion_iff.mp hP).1.nonempty
  rcases eq_or_lt_of_le hc1 with hc_eq | hc_lt
  · have hP_eq := eq_uniformDist_of_mem_priorRegion_of_eq_one_div hc_eq hP
    have hQ_eq := eq_uniformDist_of_mem_priorRegion_of_eq_one_div hc_eq hQ
    have hN : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
    rw [hP_eq, hQ_eq, discreteFDiv_self hellingerGen_one, hc_eq, mul_one_div_cancel hN.ne',
      sub_self, zero_mul, zero_add, Real.sqrt_one]
    norm_num
  · have hγ : 1 < gammaUpperBound X ε c := one_lt_gammaUpperBound ε hc_lt
    have hcvx : ConvexOn ℝ (Set.Icc (gammaLowerBound X ε c) (gammaUpperBound X ε c)) hellingerGen :=
      convexOn_hellingerGen.subset
        (fun t ht ↦ (gammaLowerBound_pos ε hc1).le.trans ht.1) (convex_Icc _ _)
    have hbound := discreteFDiv_outputMarginal_le_xiCoeff_mul_of_finTvDist_le
      hc0 hc_lt hε hK_mem hP hQ hcvx hellingerGen_one hδ
    rwa [gammaLowerBound_eq_inv_gammaUpperBound, hellingerGen_binette_coeff hγ,
      gammaUpperBound_apply] at hbound

/-- **Corollary 2 (`\label{corr:hellinger}`, `discreteHellingerSq`)**: when
`0 < outputMarginal Q K y` for all `y : Y`,
`discreteHellingerSq (outputMarginal P K) (outputMarginal Q K) ≤`
`  xiCoeff X ε c * (2 - 4 / (Real.sqrt ((1 - |X| * c) * Real.exp ε + 1) + 1)) * δ`. -/
theorem discreteHellingerSq_outputMarginal_le_xiCoeff_mul [Fintype X] [Fintype Y]
    {ε c δ : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / (Fintype.card X : ℝ)) (hε : 0 ≤ ε)
    {K : X → Y → ℝ} (hK_mem : K ∈ pmlMechanismClass X Y ε c)
    {P Q : X → ℝ} (hP : P ∈ priorRegion X c) (hQ : Q ∈ priorRegion X c)
    (hQ_pos : ∀ y : Y, 0 < outputMarginal Q K y) (hδ : finTvDist P Q ≤ δ) :
    discreteHellingerSq (outputMarginal P K) (outputMarginal Q K) ≤
      xiCoeff X ε c *
        (2 - 4 / (Real.sqrt ((1 - (Fintype.card X : ℝ) * c) * Real.exp ε + 1) + 1)) * δ := by
  have hK : IsDiscreteMarkovKernel K := (mem_pmlMechanismClass_def_iff.mp hK_mem).1
  have hP_prob : IsProbDist P := (mem_priorRegion_iff.mp hP).1
  rw [← discreteFDiv_hellingerGen_eq_discreteHellingerSq
    (outputMarginal_nonneg hP_prob.nonneg hK.nonneg) hQ_pos]
  exact discreteFDiv_hellingerGen_outputMarginal_le_xiCoeff_mul hc0 hc1 hε hK_mem hP hQ hδ

/-- **Corollary 2 for `InformationTheory.hellingerSq`**:
`hellingerSq hKP.toPMF.toMeasure hKQ.toPMF.toMeasure ≤`
`  xiCoeff X ε c * (2 - 4 / (Real.sqrt ((1 - |X| * c) * Real.exp ε + 1) + 1)) * δ`. -/
theorem hellingerSq_toMeasure_outputMarginal_le_xiCoeff_mul [Fintype X] [Fintype Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {ε c δ : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / (Fintype.card X : ℝ)) (hε : 0 ≤ ε)
    {K : X → Y → ℝ} (hK_mem : K ∈ pmlMechanismClass X Y ε c)
    {P Q : X → ℝ} (hP : P ∈ priorRegion X c) (hQ : Q ∈ priorRegion X c)
    (hδ : finTvDist P Q ≤ δ) :
    let hKP := isProbDist_outputMarginal (mem_priorRegion_iff.mp hP).1
      (mem_pmlMechanismClass_def_iff.mp hK_mem).1
    let hKQ := isProbDist_outputMarginal (mem_priorRegion_iff.mp hQ).1
      (mem_pmlMechanismClass_def_iff.mp hK_mem).1
    hellingerSq hKP.toPMF.toMeasure hKQ.toPMF.toMeasure ≤
      xiCoeff X ε c *
        (2 - 4 / (Real.sqrt ((1 - (Fintype.card X : ℝ) * c) * Real.exp ε + 1) + 1)) * δ := by
  intro hKP hKQ
  have : Nonempty X := (mem_priorRegion_iff.mp hP).1.nonempty
  have hPQ_ac := outputMarginal_absCont_priorRegion hc0 hc1 hK_mem hP hQ
  have heq := ofReal_hellingerSq_toPMF_toMeasure_eq hKP hKQ hPQ_ac
  have hdiscrete :
      discreteHellingerSq (outputMarginal P K) (outputMarginal Q K) ≤
        xiCoeff X ε c *
          (2 - 4 / (Real.sqrt ((1 - (Fintype.card X : ℝ) * c) * Real.exp ε + 1) + 1)) * δ := by
    rw [← discreteFDiv_hellingerGen_outputMarginal_eq_aux hKP.nonneg hKQ.nonneg hPQ_ac]
    exact discreteFDiv_hellingerGen_outputMarginal_le_xiCoeff_mul hc0 hc1 hε hK_mem hP hQ hδ
  have hC_nn : 0 ≤ xiCoeff X ε c *
      (2 - 4 / (Real.sqrt ((1 - (Fintype.card X : ℝ) * c) * Real.exp ε + 1) + 1)) * δ := by
    have hsqrt_ge : 1 ≤ Real.sqrt ((1 - (Fintype.card X : ℝ) * c) * Real.exp ε + 1) := by
      refine Real.one_le_sqrt.mpr ?_
      have hN : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
      have h1Nc : 0 ≤ 1 - (Fintype.card X : ℝ) * c := by linarith [(le_div_iff₀' hN).mp hc1]
      linarith [mul_nonneg h1Nc (Real.exp_pos ε).le]
    have hdiv_le : 4 / (Real.sqrt ((1 - (Fintype.card X : ℝ) * c) * Real.exp ε + 1) + 1) ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    exact mul_nonneg (mul_nonneg (xiCoeff_nonneg hε hc1) (by linarith))
      ((finTvDist_nonneg P Q).trans hδ)
  have hofReal_le : ENNReal.ofReal (hellingerSq hKP.toPMF.toMeasure hKQ.toPMF.toMeasure) ≤
      ENNReal.ofReal (xiCoeff X ε c *
        (2 - 4 / (Real.sqrt ((1 - (Fintype.card X : ℝ) * c) * Real.exp ε + 1) + 1)) * δ) := by
    rw [heq]; exact ENNReal.ofReal_le_ofReal hdiscrete
  exact (ENNReal.ofReal_le_ofReal_iff hC_nn).mp hofReal_le
where
  discreteFDiv_hellingerGen_outputMarginal_eq_aux {R S : Y → ℝ}
      (hR : ∀ y, 0 ≤ R y) (hS : ∀ y, 0 ≤ S y) (hRS : ∀ y, S y = 0 → R y = 0) :
      discreteFDiv hellingerGen R S = discreteHellingerSq R S := by
    rw [discreteFDiv_def, discreteHellingerSq_def,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun y : Y ↦ 0 < S y)]
    have hzero : ∑ y ∈ Finset.univ.filter (fun y : Y ↦ ¬ 0 < S y),
        (Real.sqrt (R y) - Real.sqrt (S y)) ^ 2 = 0 :=
      Finset.sum_eq_zero fun y hy ↦ by
        have hS0 : S y = 0 := le_antisymm (not_lt.mp (Finset.mem_filter.mp hy).2) (hS y)
        rw [hRS y hS0, hS0, Real.sqrt_zero, sub_self, sq, zero_mul]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hy_pos : 0 < S y := (Finset.mem_filter.mp hy).2
    have hsqrtS : Real.sqrt (S y) ≠ 0 := (Real.sqrt_pos.mpr hy_pos).ne'
    have h1 :
        Real.sqrt (R y / S y) - 1 = (Real.sqrt (R y) - Real.sqrt (S y)) / Real.sqrt (S y) := by
      rw [Real.sqrt_div (hR y), sub_div, div_self hsqrtS]
    rw [hellingerGen_apply, h1, div_pow, Real.sq_sqrt hy_pos.le, mul_div_cancel₀ _ hy_pos.ne']

/-- **Corollary 2 for `discreteMarkovToKernel`**:
`hellingerSq (discreteMarkovToKernel hK ∘ₘ hP.toPMF.toMeasure)`
`  (discreteMarkovToKernel hK ∘ₘ hQ.toPMF.toMeasure) ≤`
`  xiCoeff X ε c * (2 - 4 / (Real.sqrt ((1 - |X| * c) * Real.exp ε + 1) + 1)) * δ`. -/
theorem hellingerSq_discreteMarkovToKernel_comp_le_xiCoeff_mul [Fintype X] [Fintype Y]
    [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {ε c δ : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / (Fintype.card X : ℝ)) (hε : 0 ≤ ε)
    {K : X → Y → ℝ} (hK_mem : K ∈ pmlMechanismClass X Y ε c)
    {P Q : X → ℝ} (hP : P ∈ priorRegion X c) (hQ : Q ∈ priorRegion X c)
    (hδ : finTvDist P Q ≤ δ) :
    let hK := (mem_pmlMechanismClass_def_iff.mp hK_mem).1
    let hP_prob := (mem_priorRegion_iff.mp hP).1
    let hQ_prob := (mem_priorRegion_iff.mp hQ).1
    hellingerSq (discreteMarkovToKernel hK ∘ₘ hP_prob.toPMF.toMeasure)
        (discreteMarkovToKernel hK ∘ₘ hQ_prob.toPMF.toMeasure) ≤
      xiCoeff X ε c *
        (2 - 4 / (Real.sqrt ((1 - (Fintype.card X : ℝ) * c) * Real.exp ε + 1) + 1)) * δ := by
  intro hK hP_prob hQ_prob
  rw [discreteMarkovToKernel_comp_toMeasure hK hP_prob,
    discreteMarkovToKernel_comp_toMeasure hK hQ_prob]
  exact hellingerSq_toMeasure_outputMarginal_le_xiCoeff_mul hc0 hc1 hε hK_mem hP hQ hδ

end RelativeEntropyAndHellinger

end Papers.arxiv_2601_09498
