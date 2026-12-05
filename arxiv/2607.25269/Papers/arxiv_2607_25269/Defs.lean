module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nabadwip Sarkar and Pradip Das, "Improved Bohr inequalities involving Fréchet derivatives
associated with Holomorphic mappings in Banach spaces", arXiv:2607.25269,
https://arxiv.org/abs/2607.25269. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.BanachHolomorphic.Schwarz

import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
import TauCeti.Analysis.Complex.Conformal.PseudoHyperbolic

/-!
# Definitions, Bohr Sums, and Extremal Mappings for Banach-Space Bohr Inequalities

Defines the norming dual set $T(x)$, the four refined and higher-order Fréchet-derivative Bohr
sums, and the extremal Möbius and higher-order Schwarz mappings from Sarkar--Das
(`arXiv:2607.25269`), together with their analyticity, vanishing-order, Taylor polynomial,
radial Fréchet derivative, and closed-form evaluation formulas.

## Main declarations

* **Norming dual set**:
  - `dualNormingSet`, `dualNormingSet_def`, `mem_dualNormingSet_iff`,
    `Papers.arxiv_2607_25269.nonempty_dualNormingSet`.
* **Bohr operators and comparison bounds**:
  - `Papers.arxiv_2607_25269.refinedBohrSumOne`, `Papers.arxiv_2607_25269.refinedBohrSumOne_def`,
    `Papers.arxiv_2607_25269.refinedBohrSumOne_apply`.
  - `Papers.arxiv_2607_25269.refinedBohrSumTwo`, `Papers.arxiv_2607_25269.refinedBohrSumTwo_def`,
    `refinedBohrSumTwo_apply`, `refinedBohrSumTwo_le_refinedBohrSumOne`.
  - `derivBohrSumOne`, `derivBohrSumOne_def`, `derivBohrSumOne_apply`.
  - `derivBohrSumTwo`, `derivBohrSumTwo_def`, `derivBohrSumTwo_apply`,
    `Papers.arxiv_2607_25269.derivBohrSumTwo_le_derivBohrSumOne`.
* **Extremal mappings and exact evaluations**:
  - `extremalMapOne`, `extremalMapOne_def`, `extremalMapOne_apply`,
    `differentiableOn_extremalMapOne`, `mapsTo_ball_extremalMapOne`,
    `Papers.arxiv_2607_25269.extremalMapOne_zero`.
  - `extremalMapTwo`, `extremalMapTwo_def`, `extremalMapTwo_apply`,
    `differentiableOn_extremalMapTwo`, `mapsTo_ball_extremalMapTwo`,
    `Papers.arxiv_2607_25269.extremalMapTwo_zero`.
  - `Papers.arxiv_2607_25269.extremalSchwarzMap`, `Papers.arxiv_2607_25269.extremalSchwarzMap_def`,
    `extremalSchwarzMap_apply`, `isBanachSchwarzMap_extremalSchwarzMap`,
    `hasZeroOrderAt_extremalSchwarzMap`, `extremalSchwarzMap_smul`.
  - `taylorHomogPoly_extremalMapOne`, `taylorHomogPoly_extremalMapTwo`,
    `iteratedFDeriv_extremalMapOne_smul`, `fderiv_extremalMapOne_smul`,
    `iteratedFDeriv_extremalMapTwo_smul`, `fderiv_extremalMapTwo_smul`.
  - `refinedBohrSumOne_extremalMapOne`, `refinedBohrSumTwo_extremalMapTwo`,
    `derivBohrSumOne_extremalMapTwo`, `derivBohrSumTwo_extremalMapTwo`.

## Source correspondence

* `Banach_4_S_file_.tex` (v2):
  - §1 ($T(x)$): `dualNormingSet`, `nonempty_dualNormingSet`.
  - Theorems 3.1--3.4: `refinedBohrSumOne`, `refinedBohrSumTwo`,
    `derivBohrSumOne`, `derivBohrSumTwo`.
  - Extremal mappings $F_1$, $F_2$, and $\mu_m(z) = l_{z_0}(z)^{m-1} z$:
    `extremalMapOne`, `extremalMapTwo`, `extremalSchwarzMap`, and the
    exact evaluations `refinedBohrSumOne_extremalMapOne`,
    `refinedBohrSumTwo_extremalMapTwo`, `derivBohrSumOne_extremalMapTwo`,
    `derivBohrSumTwo_extremalMapTwo`.
-/

@[expose] public section

namespace Papers.arxiv_2607_25269

open Complex Filter Metric Set
open scoped BigOperators ContDiff NNReal Topology

/-! ### 1. Norming dual set `T(x)` -/

section DualNormingSet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The norming dual set `T(x) = {ℓ | ℓ x = (‖x‖ : ℂ) ∧ ‖ℓ‖ = 1}` of continuous complex linear
functionals attaining the norm of `x : E`. -/
def dualNormingSet (x : E) : Set (StrongDual ℂ E) :=
  {ℓ | ℓ x = (‖x‖ : ℂ) ∧ ‖ℓ‖ = 1}

/-- Definitional unfolding of `Papers.arxiv_2607_25269.dualNormingSet`. -/
theorem dualNormingSet_def (x : E) :
    dualNormingSet x = {ℓ : StrongDual ℂ E | ℓ x = (‖x‖ : ℂ) ∧ ‖ℓ‖ = 1} :=
  rfl

@[simp, grind =]
theorem mem_dualNormingSet_iff {x : E} {ℓ : StrongDual ℂ E} :
    ℓ ∈ dualNormingSet x ↔ ℓ x = (‖x‖ : ℂ) ∧ ‖ℓ‖ = 1 :=
  Iff.rfl

/-- By the Hahn--Banach theorem, `Papers.arxiv_2607_25269.dualNormingSet x` is nonempty whenever
`x ≠ 0`. -/
theorem nonempty_dualNormingSet {x : E} (hx : x ≠ 0) : (dualNormingSet x).Nonempty := by
  obtain ⟨ℓ, hnorm, happ⟩ := exists_dual_vector ℂ x (norm_ne_zero_iff.mpr hx)
  exact ⟨ℓ, happ, hnorm⟩

end DualNormingSet

/-! ### 2. Four Bohr operators and comparison inequalities -/

section BohrSums

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- First refined Bohr sum involving `‖F (μ_m z)‖`, the first and second Fréchet derivatives at
`μ_m z`, and the refined Taylor polynomial tail at `μ_k z`. -/
noncomputable def refinedBohrSumOne (F : E → ℂ) (μ_m μ_k : E → E) (k : ℕ) (z : E) : ℝ :=
  ‖F (μ_m z)‖ + ‖fderiv ℂ F (μ_m z) (μ_m z)‖ +
    (2 : ℝ)⁻¹ * ‖iteratedFDeriv ℂ 2 F (μ_m z) (fun _ ↦ μ_m z)‖ +
    (∑' j : ℕ, ‖taylorHomogPoly F (j + 3) (μ_k z)‖) +
    ‖taylorHomogPoly F 1 (μ_k z)‖ ^ 2 * ‖z‖ ^ k / (1 - ‖z‖ ^ k) +
    (1 / (1 + ‖F 0‖) + ‖z‖ ^ k / (1 - ‖z‖ ^ k)) *
      (∑' j : ℕ, ‖taylorHomogPoly F (j + 2) (μ_k z)‖ ^ 2)

/-- Definitional unfolding of `Papers.arxiv_2607_25269.refinedBohrSumOne`. -/
theorem refinedBohrSumOne_def (F : E → ℂ) (μ_m μ_k : E → E) (k : ℕ) :
    refinedBohrSumOne F μ_m μ_k k = fun z : E ↦
      ‖F (μ_m z)‖ + ‖fderiv ℂ F (μ_m z) (μ_m z)‖ +
        (2 : ℝ)⁻¹ * ‖iteratedFDeriv ℂ 2 F (μ_m z) (fun _ ↦ μ_m z)‖ +
        (∑' j : ℕ, ‖taylorHomogPoly F (j + 3) (μ_k z)‖) +
        ‖taylorHomogPoly F 1 (μ_k z)‖ ^ 2 * ‖z‖ ^ k / (1 - ‖z‖ ^ k) +
        (1 / (1 + ‖F 0‖) + ‖z‖ ^ k / (1 - ‖z‖ ^ k)) *
          (∑' j : ℕ, ‖taylorHomogPoly F (j + 2) (μ_k z)‖ ^ 2) := rfl

@[simp, grind =]
theorem refinedBohrSumOne_apply (F : E → ℂ) (μ_m μ_k : E → E) (k : ℕ) (z : E) :
    refinedBohrSumOne F μ_m μ_k k z =
      ‖F (μ_m z)‖ + ‖fderiv ℂ F (μ_m z) (μ_m z)‖ +
        (2 : ℝ)⁻¹ * ‖iteratedFDeriv ℂ 2 F (μ_m z) (fun _ ↦ μ_m z)‖ +
        (∑' j : ℕ, ‖taylorHomogPoly F (j + 3) (μ_k z)‖) +
        ‖taylorHomogPoly F 1 (μ_k z)‖ ^ 2 * ‖z‖ ^ k / (1 - ‖z‖ ^ k) +
        (1 / (1 + ‖F 0‖) + ‖z‖ ^ k / (1 - ‖z‖ ^ k)) *
          (∑' j : ℕ, ‖taylorHomogPoly F (j + 2) (μ_k z)‖ ^ 2) := rfl

/-- Second refined Bohr sum, sharpening `Papers.arxiv_2607_25269.refinedBohrSumOne` by replacing
`‖F (μ_m z)‖` with `‖F (μ_m z)‖ ^ 2`. -/
noncomputable def refinedBohrSumTwo (F : E → ℂ) (μ_m μ_k : E → E) (k : ℕ) (z : E) : ℝ :=
  ‖F (μ_m z)‖ ^ 2 + ‖fderiv ℂ F (μ_m z) (μ_m z)‖ +
    (2 : ℝ)⁻¹ * ‖iteratedFDeriv ℂ 2 F (μ_m z) (fun _ ↦ μ_m z)‖ +
    (∑' j : ℕ, ‖taylorHomogPoly F (j + 3) (μ_k z)‖) +
    ‖taylorHomogPoly F 1 (μ_k z)‖ ^ 2 * ‖z‖ ^ k / (1 - ‖z‖ ^ k) +
    (1 / (1 + ‖F 0‖) + ‖z‖ ^ k / (1 - ‖z‖ ^ k)) *
      (∑' j : ℕ, ‖taylorHomogPoly F (j + 2) (μ_k z)‖ ^ 2)

/-- Definitional unfolding of `Papers.arxiv_2607_25269.refinedBohrSumTwo`. -/
theorem refinedBohrSumTwo_def (F : E → ℂ) (μ_m μ_k : E → E) (k : ℕ) :
    refinedBohrSumTwo F μ_m μ_k k = fun z : E ↦
      ‖F (μ_m z)‖ ^ 2 + ‖fderiv ℂ F (μ_m z) (μ_m z)‖ +
        (2 : ℝ)⁻¹ * ‖iteratedFDeriv ℂ 2 F (μ_m z) (fun _ ↦ μ_m z)‖ +
        (∑' j : ℕ, ‖taylorHomogPoly F (j + 3) (μ_k z)‖) +
        ‖taylorHomogPoly F 1 (μ_k z)‖ ^ 2 * ‖z‖ ^ k / (1 - ‖z‖ ^ k) +
        (1 / (1 + ‖F 0‖) + ‖z‖ ^ k / (1 - ‖z‖ ^ k)) *
          (∑' j : ℕ, ‖taylorHomogPoly F (j + 2) (μ_k z)‖ ^ 2) := rfl

@[simp, grind =]
theorem refinedBohrSumTwo_apply (F : E → ℂ) (μ_m μ_k : E → E) (k : ℕ) (z : E) :
    refinedBohrSumTwo F μ_m μ_k k z =
      ‖F (μ_m z)‖ ^ 2 + ‖fderiv ℂ F (μ_m z) (μ_m z)‖ +
        (2 : ℝ)⁻¹ * ‖iteratedFDeriv ℂ 2 F (μ_m z) (fun _ ↦ μ_m z)‖ +
        (∑' j : ℕ, ‖taylorHomogPoly F (j + 3) (μ_k z)‖) +
        ‖taylorHomogPoly F 1 (μ_k z)‖ ^ 2 * ‖z‖ ^ k / (1 - ‖z‖ ^ k) +
        (1 / (1 + ‖F 0‖) + ‖z‖ ^ k / (1 - ‖z‖ ^ k)) *
          (∑' j : ℕ, ‖taylorHomogPoly F (j + 2) (μ_k z)‖ ^ 2) := rfl

/-- First higher-order derivative Bohr sum `‖F (μ_m z)‖ + ∑' k, ((k + N)!)⁻¹ * ‖D^{k+N} F ...‖`.
-/
noncomputable def derivBohrSumOne (F : E → ℂ) (μ_m : E → E) (N : ℕ) (z : E) : ℝ :=
  ‖F (μ_m z)‖ +
    ∑' k : ℕ, ((k + N).factorial : ℝ)⁻¹ * ‖iteratedFDeriv ℂ (k + N) F (μ_m z) (fun _ ↦ μ_m z)‖

/-- Definitional unfolding of `Papers.arxiv_2607_25269.derivBohrSumOne`. -/
theorem derivBohrSumOne_def (F : E → ℂ) (μ_m : E → E) (N : ℕ) :
    derivBohrSumOne F μ_m N = fun z : E ↦ ‖F (μ_m z)‖ +
      ∑' k : ℕ, ((k + N).factorial : ℝ)⁻¹ *
        ‖iteratedFDeriv ℂ (k + N) F (μ_m z) (fun _ ↦ μ_m z)‖ := rfl

@[simp, grind =]
theorem derivBohrSumOne_apply (F : E → ℂ) (μ_m : E → E) (N : ℕ) (z : E) :
    derivBohrSumOne F μ_m N z = ‖F (μ_m z)‖ +
      ∑' k : ℕ, ((k + N).factorial : ℝ)⁻¹ *
        ‖iteratedFDeriv ℂ (k + N) F (μ_m z) (fun _ ↦ μ_m z)‖ := rfl

/-- Second higher-order derivative Bohr sum, sharpening `Papers.arxiv_2607_25269.derivBohrSumOne`
with `‖F (μ_m z)‖ ^ 2`. -/
noncomputable def derivBohrSumTwo (F : E → ℂ) (μ_m : E → E) (N : ℕ) (z : E) : ℝ :=
  ‖F (μ_m z)‖ ^ 2 +
    ∑' k : ℕ, ((k + N).factorial : ℝ)⁻¹ * ‖iteratedFDeriv ℂ (k + N) F (μ_m z) (fun _ ↦ μ_m z)‖

/-- Definitional unfolding of `Papers.arxiv_2607_25269.derivBohrSumTwo`. -/
theorem derivBohrSumTwo_def (F : E → ℂ) (μ_m : E → E) (N : ℕ) :
    derivBohrSumTwo F μ_m N = fun z : E ↦ ‖F (μ_m z)‖ ^ 2 +
      ∑' k : ℕ, ((k + N).factorial : ℝ)⁻¹ *
        ‖iteratedFDeriv ℂ (k + N) F (μ_m z) (fun _ ↦ μ_m z)‖ := rfl

@[simp, grind =]
theorem derivBohrSumTwo_apply (F : E → ℂ) (μ_m : E → E) (N : ℕ) (z : E) :
    derivBohrSumTwo F μ_m N z = ‖F (μ_m z)‖ ^ 2 +
      ∑' k : ℕ, ((k + N).factorial : ℝ)⁻¹ *
        ‖iteratedFDeriv ℂ (k + N) F (μ_m z) (fun _ ↦ μ_m z)‖ := rfl

/-- Comparison `refinedBohrSumTwo ≤ Papers.arxiv_2607_25269.refinedBohrSumOne`
whenever `‖F (μ_m z)‖ ≤ 1`. -/
theorem refinedBohrSumTwo_le_refinedBohrSumOne {F : E → ℂ} {μ_m μ_k : E → E} {k : ℕ} {z : E}
    (hF : ‖F (μ_m z)‖ ≤ 1) :
    refinedBohrSumTwo F μ_m μ_k k z ≤ refinedBohrSumOne F μ_m μ_k k z := by
  simp only [refinedBohrSumTwo_apply, refinedBohrSumOne_apply]
  have hsq : ‖F (μ_m z)‖ ^ 2 ≤ ‖F (μ_m z)‖ := by nlinarith [norm_nonneg (F (μ_m z))]
  linarith

/-- Comparison `Papers.arxiv_2607_25269.derivBohrSumTwo ≤ Papers.arxiv_2607_25269.derivBohrSumOne`
whenever `‖F (μ_m z)‖ ≤ 1`. -/
theorem derivBohrSumTwo_le_derivBohrSumOne {F : E → ℂ} {μ_m : E → E} {N : ℕ} {z : E}
    (hF : ‖F (μ_m z)‖ ≤ 1) :
    derivBohrSumTwo F μ_m N z ≤ derivBohrSumOne F μ_m N z := by
  simp only [derivBohrSumTwo_apply, derivBohrSumOne_apply]
  have hsq : ‖F (μ_m z)‖ ^ 2 ≤ ‖F (μ_m z)‖ := by nlinarith [norm_nonneg (F (μ_m z))]
  linarith

end BohrSums

/-! ### 3. Extremal mappings and their properties -/

section ExtremalMaps

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- First extremal Möbius mapping `z ↦ (b + ℓ z) / (1 + b * ℓ z)`. -/
noncomputable def extremalMapOne (b : ℝ) (ℓ : E →L[ℂ] ℂ) (z : E) : ℂ :=
  ((b : ℂ) + ℓ z) / (1 + (b : ℂ) * ℓ z)

/-- Definitional unfolding of `Papers.arxiv_2607_25269.extremalMapOne`. -/
theorem extremalMapOne_def (b : ℝ) (ℓ : E →L[ℂ] ℂ) :
    extremalMapOne b ℓ = fun z : E ↦ ((b : ℂ) + ℓ z) / (1 + (b : ℂ) * ℓ z) :=
  rfl

@[simp, grind =]
theorem extremalMapOne_apply (b : ℝ) (ℓ : E →L[ℂ] ℂ) (z : E) :
    extremalMapOne b ℓ z = ((b : ℂ) + ℓ z) / (1 + (b : ℂ) * ℓ z) := rfl

/-- Second extremal Möbius mapping `z ↦ (b - ℓ z) / (1 - b * ℓ z)`. -/
noncomputable def extremalMapTwo (b : ℝ) (ℓ : E →L[ℂ] ℂ) (z : E) : ℂ :=
  ((b : ℂ) - ℓ z) / (1 - (b : ℂ) * ℓ z)

/-- Definitional unfolding of `Papers.arxiv_2607_25269.extremalMapTwo`. -/
theorem extremalMapTwo_def (b : ℝ) (ℓ : E →L[ℂ] ℂ) :
    extremalMapTwo b ℓ = fun z : E ↦ ((b : ℂ) - ℓ z) / (1 - (b : ℂ) * ℓ z) := rfl

@[simp, grind =]
theorem extremalMapTwo_apply (b : ℝ) (ℓ : E →L[ℂ] ℂ) (z : E) :
    extremalMapTwo b ℓ z = ((b : ℂ) - ℓ z) / (1 - (b : ℂ) * ℓ z) := rfl

/-- Extremal higher-order Banach Schwarz mapping `z ↦ (ℓ z) ^ (m - 1) • z`. -/
noncomputable def extremalSchwarzMap (ℓ : E →L[ℂ] ℂ) (m : ℕ) (z : E) : E :=
  (ℓ z) ^ (m - 1) • z

/-- Definitional unfolding of `Papers.arxiv_2607_25269.extremalSchwarzMap`. -/
theorem extremalSchwarzMap_def (ℓ : E →L[ℂ] ℂ) (m : ℕ) :
    extremalSchwarzMap ℓ m = fun z : E ↦ (ℓ z) ^ (m - 1) • z := rfl

@[simp, grind =]
theorem extremalSchwarzMap_apply (ℓ : E →L[ℂ] ℂ) (m : ℕ) (z : E) :
    extremalSchwarzMap ℓ m z = (ℓ z) ^ (m - 1) • z := rfl

private lemma extremalMapTwo_eq_extremalMapOne_neg (b : ℝ) (ℓ : E →L[ℂ] ℂ) :
    extremalMapTwo b ℓ = extremalMapOne b (-ℓ) := by
  ext z; simp [sub_eq_add_neg]

private lemma norm_apply_lt_one_of_mem_ball {ℓ : E →L[ℂ] ℂ} (hℓ : ‖ℓ‖ ≤ 1)
    {z : E} (hz : z ∈ Metric.ball (0 : E) 1) : ‖ℓ z‖ < 1 := by
  calc ‖ℓ z‖ ≤ ‖ℓ‖ * ‖z‖ := ℓ.le_opNorm z
    _ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hℓ (norm_nonneg z)
    _ = ‖z‖ := one_mul ‖z‖
    _ < 1 := mem_ball_zero_iff.mp hz

private lemma norm_neg_ofReal_lt_one {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) :
    ‖-(b : ℂ)‖ < 1 := by
  rwa [norm_neg, Complex.norm_real, Real.norm_of_nonneg hb0]

/-- `Papers.arxiv_2607_25269.extremalMapOne b ℓ` is complex differentiable on
`Metric.ball (0 : E) 1` whenever `0 ≤ b < 1` and `‖ℓ‖ ≤ 1`. -/
theorem differentiableOn_extremalMapOne {b : ℝ} {ℓ : E →L[ℂ] ℂ}
    (hb0 : 0 ≤ b) (hb1 : b < 1) (hℓ : ‖ℓ‖ ≤ 1) :
    DifferentiableOn ℂ (extremalMapOne b ℓ) (Metric.ball (0 : E) 1) := by
  intro z hz
  have hden : 1 + (b : ℂ) * ℓ z ≠ 0 := by
    have h := TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
      (norm_apply_lt_one_of_mem_ball hℓ hz).le (norm_neg_ofReal_lt_one hb0 hb1)
    simpa [map_neg, Complex.conj_ofReal] using h
  have hnum : DifferentiableAt ℂ (fun ζ : ℂ ↦ (b : ℂ) + ζ) (ℓ z) :=
    (differentiableAt_const (b : ℂ)).add differentiableAt_id
  have hd : DifferentiableAt ℂ (fun ζ : ℂ ↦ 1 + (b : ℂ) * ζ) (ℓ z) :=
    (differentiableAt_const (1 : ℂ)).add ((differentiableAt_const (b : ℂ)).mul differentiableAt_id)
  exact ((hnum.fun_div hd hden).comp z ℓ.differentiableAt).differentiableWithinAt

/-- `Papers.arxiv_2607_25269.extremalMapOne b ℓ` maps `Metric.ball (0 : E) 1` into
`Metric.ball (0 : ℂ) 1` whenever `0 ≤ b < 1` and `‖ℓ‖ ≤ 1`. -/
theorem mapsTo_ball_extremalMapOne {b : ℝ} {ℓ : E →L[ℂ] ℂ}
    (hb0 : 0 ≤ b) (hb1 : b < 1) (hℓ : ‖ℓ‖ ≤ 1) :
    Set.MapsTo (extremalMapOne b ℓ) (Metric.ball (0 : E) 1) (Metric.ball (0 : ℂ) 1) := by
  intro z hz
  rw [mem_ball_zero_iff, extremalMapOne_apply]
  have hlt := TauCeti.pseudoHyperbolicExpr_lt_one_of_norm_lt_one
    (norm_apply_lt_one_of_mem_ball hℓ hz) (norm_neg_ofReal_lt_one hb0 hb1)
  simpa [TauCeti.pseudoHyperbolicExpr_def, map_neg, Complex.conj_ofReal, add_comm] using hlt

/-- Value of `Papers.arxiv_2607_25269.extremalMapOne b ℓ` at the origin. -/
theorem extremalMapOne_zero (b : ℝ) (ℓ : E →L[ℂ] ℂ) : extremalMapOne b ℓ 0 = (b : ℂ) := by simp

/-- `Papers.arxiv_2607_25269.extremalMapTwo b ℓ` is complex differentiable on
`Metric.ball (0 : E) 1` whenever `0 ≤ b < 1` and `‖ℓ‖ ≤ 1`. -/
theorem differentiableOn_extremalMapTwo {b : ℝ} {ℓ : E →L[ℂ] ℂ}
    (hb0 : 0 ≤ b) (hb1 : b < 1) (hℓ : ‖ℓ‖ ≤ 1) :
    DifferentiableOn ℂ (extremalMapTwo b ℓ) (Metric.ball (0 : E) 1) := by
  rw [extremalMapTwo_eq_extremalMapOne_neg]
  exact differentiableOn_extremalMapOne hb0 hb1 (by simpa using hℓ)

/-- `Papers.arxiv_2607_25269.extremalMapTwo b ℓ` maps `Metric.ball (0 : E) 1` into
`Metric.ball (0 : ℂ) 1` whenever `0 ≤ b < 1` and `‖ℓ‖ ≤ 1`. -/
theorem mapsTo_ball_extremalMapTwo {b : ℝ} {ℓ : E →L[ℂ] ℂ}
    (hb0 : 0 ≤ b) (hb1 : b < 1) (hℓ : ‖ℓ‖ ≤ 1) :
    Set.MapsTo (extremalMapTwo b ℓ) (Metric.ball (0 : E) 1) (Metric.ball (0 : ℂ) 1) := by
  rw [extremalMapTwo_eq_extremalMapOne_neg]
  exact mapsTo_ball_extremalMapOne hb0 hb1 (by simpa using hℓ)

/-- Value of `Papers.arxiv_2607_25269.extremalMapTwo b ℓ` at the origin. -/
theorem extremalMapTwo_zero (b : ℝ) (ℓ : E →L[ℂ] ℂ) : extremalMapTwo b ℓ 0 = (b : ℂ) := by simp

/-- For `1 ≤ m` and `‖ℓ‖ ≤ 1`, `Papers.arxiv_2607_25269.extremalSchwarzMap ℓ m` is a Banach Schwarz
mapping on `Metric.ball (0 : E) 1`. -/
theorem isBanachSchwarzMap_extremalSchwarzMap {ℓ : E →L[ℂ] ℂ} {m : ℕ}
    (hm : 1 ≤ m) (hℓ : ‖ℓ‖ ≤ 1) :
    IsBanachSchwarzMap (extremalSchwarzMap ℓ m) := by
  rw [isBanachSchwarzMap_iff]
  refine ⟨?_, ?_, ?_⟩
  · exact ((ℓ.differentiable.pow (m - 1)).smul differentiable_id).differentiableOn
  · intro z hz
    rw [mem_ball_zero_iff] at hz ⊢
    rw [extremalSchwarzMap_apply, norm_smul, norm_pow]
    have hℓz : ‖ℓ z‖ ≤ ‖z‖ := (ℓ.le_opNorm z).trans (mul_le_of_le_one_left (norm_nonneg z) hℓ)
    calc ‖ℓ z‖ ^ (m - 1) * ‖z‖ ≤ ‖z‖ ^ (m - 1) * ‖z‖ := by gcongr
      _ = ‖z‖ ^ m := by rw [← pow_succ, Nat.sub_add_cancel hm]
      _ < 1 := pow_lt_one₀ (norm_nonneg z) hz (by omega)
  · simp

private lemma prod_update_last_castSucc {n : ℕ} [DecidableEq (Fin (n + 1))]
    (ℓ : E →L[ℂ] ℂ) (v : Fin (n + 1) → E) (z : E) :
    (∏ k : Fin n, ℓ (Function.update v (Fin.last n) z k.castSucc)) =
      ∏ k : Fin n, ℓ (v k.castSucc) :=
  Finset.prod_congr rfl fun k _ ↦ by rw [Function.update_of_ne (Fin.castSucc_lt_last k).ne]

private lemma prod_update_castSucc {n : ℕ} [DecidableEq (Fin (n + 1))]
    (ℓ : E →L[ℂ] ℂ) (v : Fin (n + 1) → E) (j : Fin n) (z : E) :
    (∏ k : Fin n, ℓ (Function.update v j.castSucc z k.castSucc)) =
      ℓ z * ∏ k ∈ Finset.univ.erase j, ℓ (v k.castSucc) := by
  classical
  rw [← Finset.mul_prod_erase Finset.univ (fun k : Fin n ↦
    ℓ (Function.update v j.castSucc z k.castSucc)) (Finset.mem_univ j), Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun k hk ↦ by
    rw [Function.update_of_ne (Fin.castSucc_injective n |>.ne (Finset.ne_of_mem_erase hk))]

private noncomputable def extremalSchwarzMultilinear (ℓ : E →L[ℂ] ℂ) (n : ℕ) :
    ContinuousMultilinearMap ℂ (fun _ : Fin (n + 1) ↦ E) E :=
  MultilinearMap.mkContinuous
    { toFun := fun v ↦ (∏ i : Fin n, ℓ (v i.castSucc)) • v (Fin.last n)
      map_update_add' := fun v i x y ↦ by
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp only [prod_update_last_castSucc, Function.update_self, smul_add]
        · have hlast (z : E) : Function.update v j.castSucc z (Fin.last n) = v (Fin.last n) :=
            Function.update_of_ne (Fin.castSucc_lt_last j).ne' z v
          simp only [hlast, prod_update_castSucc, map_add, add_mul, add_smul]
      map_update_smul' := fun v i c x ↦ by
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · rw [prod_update_last_castSucc, prod_update_last_castSucc, Function.update_self,
            Function.update_self, RingHom.id_apply, smul_comm]
        · have hlast (z : E) : Function.update v j.castSucc z (Fin.last n) = v (Fin.last n) :=
            Function.update_of_ne (Fin.castSucc_lt_last j).ne' z v
          simp only [hlast, prod_update_castSucc, map_smul, smul_eq_mul, RingHom.id_apply,
            mul_assoc, smul_smul] }
    (‖ℓ‖ ^ n) fun v ↦ by
      change ‖(∏ i : Fin n, ℓ (v i.castSucc)) • v (Fin.last n)‖ ≤ _
      rw [norm_smul, norm_prod]
      have hprod_le :
          (∏ i : Fin n, ‖ℓ (v i.castSucc)‖) ≤ ‖ℓ‖ ^ n * ∏ i : Fin n, ‖v i.castSucc‖ := by
        calc (∏ i : Fin n, ‖ℓ (v i.castSucc)‖)
            ≤ ∏ i : Fin n, ‖ℓ‖ * ‖v i.castSucc‖ := by gcongr with i; exact ℓ.le_opNorm _
          _ = ‖ℓ‖ ^ n * ∏ i : Fin n, ‖v i.castSucc‖ := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      calc (∏ i : Fin n, ‖ℓ (v i.castSucc)‖) * ‖v (Fin.last n)‖
          ≤ (‖ℓ‖ ^ n * ∏ i : Fin n, ‖v i.castSucc‖) * ‖v (Fin.last n)‖ :=
            mul_le_mul_of_nonneg_right hprod_le (norm_nonneg _)
        _ = ‖ℓ‖ ^ n * ∏ i : Fin (n + 1), ‖v i‖ := by rw [mul_assoc, Fin.prod_univ_castSucc]

/-- For `1 ≤ m` and `‖ℓ‖ = 1`, `Papers.arxiv_2607_25269.extremalSchwarzMap ℓ m` has a zero of exact
order `m` at the origin. -/
theorem hasZeroOrderAt_extremalSchwarzMap {ℓ : E →L[ℂ] ℂ} {m : ℕ}
    (hm : 1 ≤ m) (hℓ : ‖ℓ‖ = 1) :
    HasZeroOrderAt (extremalSchwarzMap ℓ m) m := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [Nat.succ_eq_add_one] at hn
  subst hn
  let M : ContinuousMultilinearMap ℂ (fun _ : Fin (n + 1) ↦ E) E :=
    extremalSchwarzMultilinear ℓ n
  have hdiag : extremalSchwarzMap ℓ (n + 1) = fun z : E ↦ M (fun _ ↦ z) := by
    ext z
    simp [M, extremalSchwarzMultilinear, Finset.prod_const]
  rw [hasZeroOrderAt_iff, hdiag]
  refine ⟨fun j hj ↦ ?_, fun hzero ↦ ?_⟩
  · let g : E →L[ℂ] (Fin (n + 1) → E) := ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℂ E
    have hcomp : (fun z : E ↦ M (fun _ ↦ z)) = M ∘ g := rfl
    rw [hcomp, g.iteratedFDeriv_comp_right M.contDiff 0 (le_top : (j : WithTop ℕ∞) ≤ ω)]
    have hM0 : iteratedFDeriv ℂ j M (g 0) = 0 := by
      rw [map_zero]
      have hle := M.norm_iteratedFDeriv_le j (0 : Fin (n + 1) → E)
      have hpow0 : ‖(0 : Fin (n + 1) → E)‖ ^ (Fintype.card (Fin (n + 1)) - j) = 0 := by
        rw [norm_zero, Fintype.card_fin]
        exact zero_pow (by omega)
      exact norm_le_zero_iff.mp (hle.trans_eq (by rw [hpow0, mul_zero]))
    ext v
    rw [hM0]
    simp
  · have hℓ_ne : ℓ ≠ 0 := fun h ↦ by simp [h] at hℓ
    obtain ⟨x₀, hx₀⟩ : ∃ x₀ : E, ℓ x₀ ≠ 0 := by
      by_contra! h
      exact hℓ_ne (ContinuousLinearMap.ext h)
    let x : E := (ℓ x₀)⁻¹ • x₀
    have hℓx : ℓ x = 1 := by simp [x, hx₀]
    have hx_ne : x ≠ 0 := fun hx ↦ by simp [hx] at hℓx
    have happ := DFunLike.congr_fun hzero (fun _ : Fin (n + 1) ↦ x)
    rw [M.iteratedFDeriv_comp_diagonal 0 (fun _ ↦ x)] at happ
    have hM : M (fun _ ↦ x) = x := by simp [M, extremalSchwarzMultilinear, hℓx]
    rw [hM, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℂ, _root_.zero_apply] at happ
    exact hx_ne
      ((smul_eq_zero.mp happ).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1))))

/-- Radial evaluation of `Papers.arxiv_2607_25269.extremalSchwarzMap`: for `1 ≤ m` and `ℓ z₀ = 1`,
`extremalSchwarzMap ℓ m ((r : ℂ) • z₀) = ((r ^ m : ℝ) : ℂ) • z₀`. -/
theorem extremalSchwarzMap_smul {ℓ : E →L[ℂ] ℂ} {m : ℕ} {z₀ : E}
    (hm : 1 ≤ m) (hℓz : ℓ z₀ = 1) (r : ℝ) :
    extremalSchwarzMap ℓ m ((r : ℂ) • z₀) = ((r ^ m : ℝ) : ℂ) • z₀ := by
  rw [extremalSchwarzMap_apply, map_smul, hℓz, smul_eq_mul, mul_one, smul_smul, ← pow_succ,
    Nat.sub_add_cancel hm, Complex.ofReal_pow]

/-! ### 4. Derivatives, Taylor terms, and closed-form Bohr sum evaluations -/

private noncomputable def moebiusOne (b : ℝ) (ζ : ℂ) : ℂ :=
  ((b : ℂ) + ζ) / (1 + (b : ℂ) * ζ)

private noncomputable def moebiusTwo (b : ℝ) (ζ : ℂ) : ℂ :=
  ((b : ℂ) - ζ) / (1 - (b : ℂ) * ζ)

private lemma ascFactorial_two_eq_factorial_succ (n : ℕ) :
    Nat.ascFactorial 2 n = (n + 1).factorial := by
  induction n with
  | zero => simp [Nat.ascFactorial_zero]
  | succ n ih =>
    rw [Nat.ascFactorial_succ, ih, show 2 + n = n + 2 by omega,
      show (n + 2) * (n + 1).factorial = (n + 2).factorial from (Nat.factorial_succ (n + 1)).symm]

private lemma iteratedDeriv_one_sub_mul_inv_pow (c : ℂ) (m r : ℕ) {ζ : ℂ}
    (hζ : 1 - c * ζ ≠ 0) :
    iteratedDeriv m (fun t : ℂ ↦ ((1 - c * t)⁻¹) ^ (r + 1)) ζ =
      ((Nat.ascFactorial (r + 1) m : ℕ) : ℂ) * c ^ m * ((1 - c * ζ)⁻¹) ^ (r + 1 + m) := by
  induction m generalizing r with
  | zero => simp [Nat.ascFactorial_zero]
  | succ m ih =>
    rw [iteratedDeriv_succ']
    have hU_open : IsOpen {t : ℂ | 1 - c * t ≠ 0} :=
      isOpen_compl_singleton.preimage (continuous_const.sub (continuous_const.mul continuous_id))
    have hderiv_ev : deriv (fun t : ℂ ↦ ((1 - c * t)⁻¹) ^ (r + 1)) =ᶠ[𝓝 ζ]
        fun t : ℂ ↦ (((r + 1 : ℕ) : ℂ) * c) * ((1 - c * t)⁻¹) ^ ((r + 1) + 1) := by
      filter_upwards [hU_open.mem_nhds hζ] with t ht
      have ht_line : HasDerivAt (fun s : ℂ ↦ 1 - c * s) (-c) t := by
        simpa using ((hasDerivAt_id t).const_mul c).const_sub 1
      have ht_inv : HasDerivAt (fun s : ℂ ↦ ((1 - c * s)⁻¹) ^ (r + 1))
          (((r + 1 : ℕ) : ℂ) * ((1 - c * t)⁻¹) ^ r * (-(-c) / (1 - c * t) ^ 2)) t :=
        (ht_line.inv ht).fun_pow (r + 1)
      rw [ht_inv.deriv, neg_neg, div_eq_mul_inv, ← inv_pow]
      ring
    rw [hderiv_ev.iteratedDeriv_eq m, iteratedDeriv_const_mul_field, ih (r + 1)]
    have hasc : ((r + 1 : ℕ) : ℂ) * (((r + 2).ascFactorial m : ℕ) : ℂ) =
        (((r + 1).ascFactorial (m + 1) : ℕ) : ℂ) := by
      exact_mod_cast (by rw [Nat.succ_ascFactorial, Nat.ascFactorial_succ] :
        (r + 1) * (r + 1 + 1).ascFactorial m = (r + 1).ascFactorial (m + 1))
    calc (((r + 1 : ℕ) : ℂ) * c) *
          ((((r + 2).ascFactorial m : ℕ) : ℂ) * c ^ m * ((1 - c * ζ)⁻¹) ^ (r + 1 + 1 + m))
        = (((r + 1 : ℕ) : ℂ) * (((r + 2).ascFactorial m : ℕ) : ℂ)) * (c * c ^ m) *
            ((1 - c * ζ)⁻¹) ^ (r + 1 + (m + 1)) := by ring_nf
      _ = (((r + 1).ascFactorial (m + 1) : ℕ) : ℂ) * c ^ (m + 1) *
            ((1 - c * ζ)⁻¹) ^ (r + 1 + (m + 1)) := by rw [hasc, ← pow_succ']

private lemma iteratedDeriv_moebiusOne (b : ℝ) {s : ℕ} (hs : 1 ≤ s) {ζ : ℂ}
    (hζ : 1 + (b : ℂ) * ζ ≠ 0) :
    iteratedDeriv s (moebiusOne b) ζ =
      (s.factorial : ℂ) * (1 - (b : ℂ) ^ 2) * (-(b : ℂ)) ^ (s - 1) /
        (1 + (b : ℂ) * ζ) ^ (s + 1) := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  rw [Nat.succ_eq_add_one] at hn
  subst hn
  rw [iteratedDeriv_succ']
  have hU_open : IsOpen {t : ℂ | 1 + (b : ℂ) * t ≠ 0} :=
    isOpen_compl_singleton.preimage (continuous_const.add (continuous_const.mul continuous_id))
  have hderiv_ev : deriv (moebiusOne b) =ᶠ[𝓝 ζ]
      fun t : ℂ ↦ (1 - (b : ℂ) ^ 2) * ((1 - (-(b : ℂ)) * t)⁻¹) ^ (1 + 1) := by
    filter_upwards [hU_open.mem_nhds hζ] with t ht
    have hnum : HasDerivAt (fun x : ℂ ↦ (b : ℂ) + x) 1 t := (hasDerivAt_id t).const_add (b : ℂ)
    have hden : HasDerivAt (fun x : ℂ ↦ 1 + (b : ℂ) * x) (b : ℂ) t := by
      simpa using ((hasDerivAt_id t).const_mul (b : ℂ)).const_add 1
    have hq : HasDerivAt (moebiusOne b)
        ((1 * (1 + (b : ℂ) * t) - ((b : ℂ) + t) * (b : ℂ)) / (1 + (b : ℂ) * t) ^ 2) t :=
      hnum.div hden ht
    rw [hq.deriv, show 1 - -(b : ℂ) * t = 1 + (b : ℂ) * t by ring, inv_pow]
    ring
  have hζ' : 1 - (-(b : ℂ)) * ζ ≠ 0 := by simpa [sub_neg_eq_add] using hζ
  rw [hderiv_ev.iteratedDeriv_eq n, iteratedDeriv_const_mul_field,
    iteratedDeriv_one_sub_mul_inv_pow (-(b : ℂ)) n 1 hζ', ascFactorial_two_eq_factorial_succ n,
    show 1 - -(b : ℂ) * ζ = 1 + (b : ℂ) * ζ by ring, inv_pow, Nat.add_sub_cancel,
    show 1 + 1 + n = n + 1 + 1 by omega]
  ring

private lemma iteratedDeriv_moebiusTwo (b : ℝ) {s : ℕ} (hs : 1 ≤ s) {ζ : ℂ}
    (hζ : 1 - (b : ℂ) * ζ ≠ 0) :
    iteratedDeriv s (moebiusTwo b) ζ =
      -(s.factorial : ℂ) * (1 - (b : ℂ) ^ 2) * (b : ℂ) ^ (s - 1) /
        (1 - (b : ℂ) * ζ) ^ (s + 1) := by
  have hcomp : moebiusTwo b = fun t : ℂ ↦ moebiusOne b (-t) := by
    ext t; simp [moebiusTwo, moebiusOne, sub_eq_add_neg]
  rw [hcomp, iteratedDeriv_comp_neg,
    iteratedDeriv_moebiusOne b hs (by simpa [sub_eq_add_neg] using hζ)]
  have hpow : (-1 : ℂ) ^ s * (-(b : ℂ)) ^ (s - 1) = -(b : ℂ) ^ (s - 1) := by
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
    rw [Nat.succ_eq_add_one] at hn; subst hn
    rw [Nat.add_sub_cancel, pow_succ', mul_assoc, ← mul_pow]
    ring
  rw [show 1 + (b : ℂ) * (-ζ) = 1 - (b : ℂ) * ζ by ring]
  calc (-1 : ℂ) ^ s * ((s.factorial : ℂ) * (1 - (b : ℂ) ^ 2) * (-(b : ℂ)) ^ (s - 1) /
          (1 - (b : ℂ) * ζ) ^ (s + 1))
      = (s.factorial : ℂ) * (1 - (b : ℂ) ^ 2) * ((-1 : ℂ) ^ s * (-(b : ℂ)) ^ (s - 1)) /
          (1 - (b : ℂ) * ζ) ^ (s + 1) := by ring
    _ = -(s.factorial : ℂ) * (1 - (b : ℂ) ^ 2) * (b : ℂ) ^ (s - 1) /
          (1 - (b : ℂ) * ζ) ^ (s + 1) := by rw [hpow]; ring

/-- Exact `s`-th Taylor homogeneous polynomial (`1 ≤ s`) of
`Papers.arxiv_2607_25269.extremalMapOne b ℓ`. -/
theorem taylorHomogPoly_extremalMapOne {b : ℝ} {ℓ : E →L[ℂ] ℂ} {s : ℕ}
    (hs : 1 ≤ s) (w : E) :
    taylorHomogPoly (extremalMapOne b ℓ) s w =
      (1 - (b : ℂ) ^ 2) * (-(b : ℂ)) ^ (s - 1) * (ℓ w) ^ s := by
  let U : Set ℂ := {t : ℂ | 1 + (b : ℂ) * t ≠ 0}
  have hU : IsOpen U :=
    isOpen_compl_singleton.preimage (continuous_const.add (continuous_const.mul continuous_id))
  have h0U : (0 : ℂ) ∈ U := by simp [U]
  have hdiff : DifferentiableOn ℂ (moebiusOne b) U := fun t ht ↦
    ((differentiableWithinAt_const (b : ℂ)).add differentiableWithinAt_id).div
      ((differentiableWithinAt_const (1 : ℂ)).add
        ((differentiableWithinAt_const (b : ℂ)).mul differentiableWithinAt_id)) ht
  have hV : IsOpen (ℓ ⁻¹' U) := hU.preimage ℓ.continuous
  have h0V : ℓ 0 ∈ U := by simpa using h0U
  have hwithin := ℓ.iteratedFDerivWithin_comp_right (hdiff.contDiffOn hU) hU.uniqueDiffOn
    hV.uniqueDiffOn h0V (le_top : (s : WithTop ℕ∞) ≤ ω)
  rw [iteratedFDerivWithin_of_isOpen s hV h0V, iteratedFDerivWithin_of_isOpen s hU h0V] at hwithin
  have hcomp_eq : extremalMapOne b ℓ = moebiusOne b ∘ ℓ := by ext z; simp [moebiusOne]
  rw [taylorHomogPoly_apply, hcomp_eq, hwithin,
    ContinuousMultilinearMap.compContinuousLinearMap_apply, map_zero,
    iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, iteratedDeriv_moebiusOne b hs (by simp)]
  simp only [Finset.prod_const, Finset.card_fin, smul_eq_mul, mul_zero, add_zero, one_pow, div_one]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)]

/-- Exact `s`-th Taylor homogeneous polynomial (`1 ≤ s`) of
`Papers.arxiv_2607_25269.extremalMapTwo b ℓ`. -/
theorem taylorHomogPoly_extremalMapTwo {b : ℝ} {ℓ : E →L[ℂ] ℂ} {s : ℕ}
    (hs : 1 ≤ s) (w : E) :
    taylorHomogPoly (extremalMapTwo b ℓ) s w =
      -(1 - (b : ℂ) ^ 2) * (b : ℂ) ^ (s - 1) * (ℓ w) ^ s := by
  rw [extremalMapTwo_eq_extremalMapOne_neg, taylorHomogPoly_extremalMapOne hs, neg_apply]
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  rw [Nat.succ_eq_add_one] at hn; subst hn
  have hpow : (-(b : ℂ)) ^ n * (-ℓ w) ^ (n + 1) = -((b : ℂ) ^ n * (ℓ w) ^ (n + 1)) := by
    rw [neg_pow (ℓ w), pow_succ, show (-(b : ℂ)) ^ n * ((-1 : ℂ) ^ n * (-1 : ℂ) * (ℓ w) ^ (n + 1)) =
      -(((-(b : ℂ) * (-1 : ℂ)) ^ n) * (ℓ w) ^ (n + 1)) by rw [mul_pow]; ring]
    simp
  rw [Nat.add_sub_cancel, mul_assoc, hpow]; ring

/-- Exact `s`-th radial Fréchet derivative (`1 ≤ s`) of
`Papers.arxiv_2607_25269.extremalMapOne b ℓ` at `(c : ℂ) • z₀`. -/
theorem iteratedFDeriv_extremalMapOne_smul {b c : ℝ} {ℓ : E →L[ℂ] ℂ} {z₀ : E} {s : ℕ}
    (hb0 : 0 ≤ b) (hb1 : b < 1) (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hℓ : ‖ℓ‖ ≤ 1) (hz₀ : ‖z₀‖ = 1) (hℓz : ℓ z₀ = 1) (hs : 1 ≤ s) :
    iteratedFDeriv ℂ s (extremalMapOne b ℓ) ((c : ℂ) • z₀) (fun _ ↦ (c : ℂ) • z₀) =
      (s.factorial : ℂ) * (1 - (b : ℂ) ^ 2) * (-(b : ℂ)) ^ (s - 1) * (c : ℂ) ^ s /
        (1 + (b : ℂ) * (c : ℂ)) ^ (s + 1) := by
  have hnorm_lt : ‖(c : ℂ)‖ * ‖z₀‖ < 1 := by
    rwa [Complex.norm_real, Real.norm_of_nonneg hc0, hz₀, mul_one]
  have hslice := (differentiableOn_extremalMapOne hb0 hb1 hℓ).iteratedDeriv_smul_eq_iteratedFDeriv
    z₀ hnorm_lt s
  have hfun : (fun ζ : ℂ ↦ extremalMapOne b ℓ (ζ • z₀)) = moebiusOne b := by
    ext ζ; simp [moebiusOne, hℓz]
  have hscale : iteratedFDeriv ℂ s (extremalMapOne b ℓ) ((c : ℂ) • z₀) (fun _ ↦ (c : ℂ) • z₀) =
      (c : ℂ) ^ s * iteratedFDeriv ℂ s (extremalMapOne b ℓ) ((c : ℂ) • z₀) (fun _ ↦ z₀) := by
    simpa only [Finset.prod_const, Finset.card_fin, smul_eq_mul] using
      (iteratedFDeriv ℂ s (extremalMapOne b ℓ) ((c : ℂ) • z₀)).map_smul_univ
        (fun _ : Fin s ↦ (c : ℂ)) (fun _ ↦ z₀)
  have hden : 1 + (b : ℂ) * (c : ℂ) ≠ 0 := by exact_mod_cast (by positivity : 0 < 1 + b * c).ne'
  rw [hscale, ← hslice, hfun, iteratedDeriv_moebiusOne b hs hden]; ring

/-- Exact radial Fréchet derivative of `Papers.arxiv_2607_25269.extremalMapOne b ℓ` at
`(c : ℂ) • z₀`. -/
theorem fderiv_extremalMapOne_smul {b c : ℝ} {ℓ : E →L[ℂ] ℂ} {z₀ : E}
    (hb0 : 0 ≤ b) (hb1 : b < 1) (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hℓ : ‖ℓ‖ ≤ 1) (hz₀ : ‖z₀‖ = 1) (hℓz : ℓ z₀ = 1) :
    fderiv ℂ (extremalMapOne b ℓ) ((c : ℂ) • z₀) ((c : ℂ) • z₀) =
      (1 - (b : ℂ) ^ 2) * (c : ℂ) / (1 + (b : ℂ) * (c : ℂ)) ^ 2 := by
  simpa [iteratedFDeriv_one_apply] using
    iteratedFDeriv_extremalMapOne_smul hb0 hb1 hc0 hc1 hℓ hz₀ hℓz le_rfl

/-- Exact `s`-th radial Fréchet derivative (`1 ≤ s`) of
`Papers.arxiv_2607_25269.extremalMapTwo b ℓ` at `(c : ℂ) • z₀`. -/
theorem iteratedFDeriv_extremalMapTwo_smul {b c : ℝ} {ℓ : E →L[ℂ] ℂ} {z₀ : E} {s : ℕ}
    (hb0 : 0 ≤ b) (hb1 : b < 1) (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hℓ : ‖ℓ‖ ≤ 1) (hz₀ : ‖z₀‖ = 1) (hℓz : ℓ z₀ = 1) (hs : 1 ≤ s) :
    iteratedFDeriv ℂ s (extremalMapTwo b ℓ) ((c : ℂ) • z₀) (fun _ ↦ (c : ℂ) • z₀) =
      -(s.factorial : ℂ) * (1 - (b : ℂ) ^ 2) * (b : ℂ) ^ (s - 1) * (c : ℂ) ^ s /
        (1 - (b : ℂ) * (c : ℂ)) ^ (s + 1) := by
  have hnorm_lt : ‖(c : ℂ)‖ * ‖z₀‖ < 1 := by
    rwa [Complex.norm_real, Real.norm_of_nonneg hc0, hz₀, mul_one]
  have hslice := (differentiableOn_extremalMapTwo hb0 hb1 hℓ).iteratedDeriv_smul_eq_iteratedFDeriv
    z₀ hnorm_lt s
  have hfun : (fun ζ : ℂ ↦ extremalMapTwo b ℓ (ζ • z₀)) = moebiusTwo b := by
    ext ζ; simp [moebiusTwo, hℓz]
  have hscale : iteratedFDeriv ℂ s (extremalMapTwo b ℓ) ((c : ℂ) • z₀) (fun _ ↦ (c : ℂ) • z₀) =
      (c : ℂ) ^ s * iteratedFDeriv ℂ s (extremalMapTwo b ℓ) ((c : ℂ) • z₀) (fun _ ↦ z₀) := by
    simpa only [Finset.prod_const, Finset.card_fin, smul_eq_mul] using
      (iteratedFDeriv ℂ s (extremalMapTwo b ℓ) ((c : ℂ) • z₀)).map_smul_univ
        (fun _ : Fin s ↦ (c : ℂ)) (fun _ ↦ z₀)
  have hden : 1 - (b : ℂ) * (c : ℂ) ≠ 0 := by exact_mod_cast (by nlinarith : 0 < 1 - b * c).ne'
  rw [hscale, ← hslice, hfun, iteratedDeriv_moebiusTwo b hs hden]; ring

/-- Exact radial Fréchet derivative of `Papers.arxiv_2607_25269.extremalMapTwo b ℓ` at
`(c : ℂ) • z₀`. -/
theorem fderiv_extremalMapTwo_smul {b c : ℝ} {ℓ : E →L[ℂ] ℂ} {z₀ : E}
    (hb0 : 0 ≤ b) (hb1 : b < 1) (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hℓ : ‖ℓ‖ ≤ 1) (hz₀ : ‖z₀‖ = 1) (hℓz : ℓ z₀ = 1) :
    fderiv ℂ (extremalMapTwo b ℓ) ((c : ℂ) • z₀) ((c : ℂ) • z₀) =
      -(1 - (b : ℂ) ^ 2) * (c : ℂ) / (1 - (b : ℂ) * (c : ℂ)) ^ 2 := by
  simpa [iteratedFDeriv_one_apply] using
    iteratedFDeriv_extremalMapTwo_smul hb0 hb1 hc0 hc1 hℓ hz₀ hℓz le_rfl

private lemma tsum_moebius_tail_one {b c : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1)
    (hc0 : 0 ≤ c) (hc1 : c < 1) :
    (∑' j : ℕ, (1 - b ^ 2) * b ^ (j + 2) * c ^ (j + 3)) =
      (1 - b ^ 2) * b ^ 2 * c ^ 3 / (1 - b * c) := by
  have hfun : (fun j : ℕ ↦ (1 - b ^ 2) * b ^ (j + 2) * c ^ (j + 3)) =
      fun j : ℕ ↦ ((1 - b ^ 2) * b ^ 2 * c ^ 3) * (b * c) ^ j := by
    ext j
    rw [pow_add, pow_add, mul_pow]
    ring
  rw [hfun, tsum_mul_left, tsum_geometric_of_lt_one (mul_nonneg hb0 hc0) (by nlinarith),
    div_eq_mul_inv]

private lemma tsum_moebius_tail_two {b c : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1)
    (hc0 : 0 ≤ c) (hc1 : c < 1) :
    (∑' j : ℕ, ((1 - b ^ 2) * b ^ (j + 1) * c ^ (j + 2)) ^ 2) =
      (1 - b ^ 2) ^ 2 * b ^ 2 * c ^ 4 / (1 - b ^ 2 * c ^ 2) := by
  have hfun : (fun j : ℕ ↦ ((1 - b ^ 2) * b ^ (j + 1) * c ^ (j + 2)) ^ 2) =
      fun j : ℕ ↦ ((1 - b ^ 2) ^ 2 * b ^ 2 * c ^ 4) * (b ^ 2 * c ^ 2) ^ j := by
    ext j
    rw [mul_pow, mul_pow, ← pow_mul b (j + 1) 2, ← pow_mul c (j + 2) 2,
      show (j + 1) * 2 = 2 * j + 2 by omega, show (j + 2) * 2 = 2 * j + 4 by omega,
      pow_add, pow_add, pow_mul b 2 j, pow_mul c 2 j, ← mul_pow]
    ring
  have hb2 : b ^ 2 < 1 := by nlinarith
  have hc2 : c ^ 2 < 1 := by nlinarith
  have hratio_lt : b ^ 2 * c ^ 2 < 1 := by nlinarith [sq_nonneg b, sq_nonneg c]
  rw [hfun, tsum_mul_left,
    tsum_geometric_of_lt_one (mul_nonneg (sq_nonneg b) (sq_nonneg c)) hratio_lt, div_eq_mul_inv]

private lemma norm_ofReal_div_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ‖((x / y : ℝ) : ℂ)‖ = x / y := by
  rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg hx hy)]

private lemma refinedBohrSum_tail_eval {F : E → ℂ} {b r : ℝ} {ℓ : E →L[ℂ] ℂ} {z₀ : E} {k : ℕ}
    (hb0 : 0 ≤ b) (hb1 : b < 1) (hr0 : 0 ≤ r) (hr1 : r < 1) (hk : 1 ≤ k)
    (hz₀ : ‖z₀‖ = 1) (hF0 : ‖F 0‖ = b)
    (hP_norm : ∀ s : ℕ, 1 ≤ s →
      ‖taylorHomogPoly F s (extremalSchwarzMap ℓ k ((r : ℂ) • z₀))‖ =
        (1 - b ^ 2) * b ^ (s - 1) * r ^ (k * s)) :
    (∑' j : ℕ, ‖taylorHomogPoly F (j + 3) (extremalSchwarzMap ℓ k ((r : ℂ) • z₀))‖) +
        ‖taylorHomogPoly F 1 (extremalSchwarzMap ℓ k ((r : ℂ) • z₀))‖ ^ 2 *
          ‖(r : ℂ) • z₀‖ ^ k / (1 - ‖(r : ℂ) • z₀‖ ^ k) +
        (1 / (1 + ‖F 0‖) + ‖(r : ℂ) • z₀‖ ^ k / (1 - ‖(r : ℂ) • z₀‖ ^ k)) *
          (∑' j : ℕ, ‖taylorHomogPoly F (j + 2) (extremalSchwarzMap ℓ k ((r : ℂ) • z₀))‖ ^ 2) =
      (1 - b ^ 2) * b ^ 2 * r ^ (3 * k) / (1 - b * r ^ k) +
        (1 - b ^ 2) ^ 2 * r ^ (3 * k) / (1 - r ^ k) +
        (1 / (1 + b) + r ^ k / (1 - r ^ k)) *
          ((1 - b ^ 2) ^ 2 * b ^ 2 * r ^ (4 * k) / (1 - b ^ 2 * r ^ (2 * k))) := by
  have hrk0 : 0 ≤ r ^ k := pow_nonneg hr0 k
  have hrk1 : r ^ k < 1 := pow_lt_one₀ hr0 hr1 (by omega : k ≠ 0)
  have hnorm_z : ‖(r : ℂ) • z₀‖ = r := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr0, hz₀, mul_one]
  have htsum1 : (∑' j : ℕ,
        ‖taylorHomogPoly F (j + 3) (extremalSchwarzMap ℓ k ((r : ℂ) • z₀))‖) =
      (1 - b ^ 2) * b ^ 2 * r ^ (3 * k) / (1 - b * r ^ k) := by
    have hfun : (fun j : ℕ ↦ ‖taylorHomogPoly F (j + 3)
          (extremalSchwarzMap ℓ k ((r : ℂ) • z₀))‖) =
        fun j : ℕ ↦ (1 - b ^ 2) * b ^ (j + 2) * (r ^ k) ^ (j + 3) := funext fun j ↦ by
      rw [hP_norm (j + 3) (by omega), show j + 3 - 1 = j + 2 by omega, ← pow_mul, mul_comm k]
    rw [hfun, tsum_moebius_tail_one hb0 hb1 hrk0 hrk1, ← pow_mul, mul_comm k 3]
  have hP1 : ‖taylorHomogPoly F 1 (extremalSchwarzMap ℓ k ((r : ℂ) • z₀))‖ ^ 2 *
        ‖(r : ℂ) • z₀‖ ^ k / (1 - ‖(r : ℂ) • z₀‖ ^ k) =
      (1 - b ^ 2) ^ 2 * r ^ (3 * k) / (1 - r ^ k) := by
    rw [hP_norm 1 le_rfl, hnorm_z]
    simp only [Nat.sub_self, pow_zero, mul_one]
    rw [mul_pow, ← pow_mul, mul_assoc, ← pow_add, show k * 2 + k = 3 * k by omega]
  have htsum2 : (∑' j : ℕ, ‖taylorHomogPoly F (j + 2)
        (extremalSchwarzMap ℓ k ((r : ℂ) • z₀))‖ ^ 2) =
      (1 - b ^ 2) ^ 2 * b ^ 2 * r ^ (4 * k) / (1 - b ^ 2 * r ^ (2 * k)) := by
    have hfun : (fun j : ℕ ↦ ‖taylorHomogPoly F (j + 2)
          (extremalSchwarzMap ℓ k ((r : ℂ) • z₀))‖ ^ 2) =
        fun j : ℕ ↦ ((1 - b ^ 2) * b ^ (j + 1) * (r ^ k) ^ (j + 2)) ^ 2 := funext fun j ↦ by
      rw [hP_norm (j + 2) (by omega), show j + 2 - 1 = j + 1 by omega, ← pow_mul, mul_comm k]
    rw [hfun, tsum_moebius_tail_two hb0 hb1 hrk0 hrk1, ← pow_mul, ← pow_mul, mul_comm k 4,
      mul_comm k 2]
  rw [htsum1, hP1, htsum2, hF0, hnorm_z]

/-- Exact radial evaluation of `Papers.arxiv_2607_25269.refinedBohrSumOne` on
`Papers.arxiv_2607_25269.extremalMapOne b ℓ` with `Papers.arxiv_2607_25269.extremalSchwarzMap ℓ m`
and `Papers.arxiv_2607_25269.extremalSchwarzMap ℓ k`. -/
theorem refinedBohrSumOne_extremalMapOne {b r : ℝ} {ℓ : E →L[ℂ] ℂ} {z₀ : E} {m k : ℕ}
    (hb0 : 0 ≤ b) (hb1 : b < 1) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hm : 1 ≤ m) (hk : 1 ≤ k) (hz₀ : ‖z₀‖ = 1) (hℓz : ℓ z₀ = 1) (hℓ : ‖ℓ‖ ≤ 1) :
    refinedBohrSumOne (extremalMapOne b ℓ) (extremalSchwarzMap ℓ m)
        (extremalSchwarzMap ℓ k) k ((r : ℂ) • z₀) =
      (b + r ^ m) / (1 + b * r ^ m) + (1 - b ^ 2) * r ^ m / (1 + b * r ^ m) ^ 2 +
        b * (1 - b ^ 2) * r ^ (2 * m) / (1 + b * r ^ m) ^ 3 +
        (1 - b ^ 2) * b ^ 2 * r ^ (3 * k) / (1 - b * r ^ k) +
        (1 - b ^ 2) ^ 2 * r ^ (3 * k) / (1 - r ^ k) +
        (1 / (1 + b) + r ^ k / (1 - r ^ k)) *
          ((1 - b ^ 2) ^ 2 * b ^ 2 * r ^ (4 * k) / (1 - b ^ 2 * r ^ (2 * k))) := by
  have hrm0 : 0 ≤ r ^ m := pow_nonneg hr0 m
  have hrm1 : r ^ m < 1 := pow_lt_one₀ hr0 hr1 (by omega)
  have hb2 : 0 ≤ 1 - b ^ 2 := by nlinarith
  have h1brm : 0 ≤ 1 + b * r ^ m := by positivity
  have hμm := extremalSchwarzMap_smul hm hℓz r
  have hμk := extremalSchwarzMap_smul hk hℓz r
  have hF_val : ‖extremalMapOne b ℓ (extremalSchwarzMap ℓ m ((r : ℂ) • z₀))‖ =
      (b + r ^ m) / (1 + b * r ^ m) := by
    rw [hμm, extremalMapOne_apply, map_smul, hℓz, smul_eq_mul, mul_one, Complex.ofReal_pow,
      show ((b : ℂ) + (r : ℂ) ^ m) / (1 + (b : ℂ) * (r : ℂ) ^ m) =
        (((b + r ^ m) / (1 + b * r ^ m) : ℝ) : ℂ) by push_cast; ring]
    exact norm_ofReal_div_nonneg (add_nonneg hb0 hrm0) h1brm
  have hfderiv_val : ‖fderiv ℂ (extremalMapOne b ℓ) (extremalSchwarzMap ℓ m ((r : ℂ) • z₀))
        (extremalSchwarzMap ℓ m ((r : ℂ) • z₀))‖ = (1 - b ^ 2) * r ^ m / (1 + b * r ^ m) ^ 2 := by
    rw [hμm, fderiv_extremalMapOne_smul hb0 hb1 hrm0 hrm1 hℓ hz₀ hℓz, Complex.ofReal_pow,
      show (1 - (b : ℂ) ^ 2) * (r : ℂ) ^ m / (1 + (b : ℂ) * (r : ℂ) ^ m) ^ 2 =
        (((1 - b ^ 2) * r ^ m / (1 + b * r ^ m) ^ 2 : ℝ) : ℂ) by push_cast; ring]
    exact norm_ofReal_div_nonneg (mul_nonneg hb2 hrm0) (sq_nonneg _)
  have hfderiv2_val : (2 : ℝ)⁻¹ * ‖iteratedFDeriv ℂ 2 (extremalMapOne b ℓ)
        (extremalSchwarzMap ℓ m ((r : ℂ) • z₀))
        (fun _ ↦ extremalSchwarzMap ℓ m ((r : ℂ) • z₀))‖ =
      b * (1 - b ^ 2) * r ^ (2 * m) / (1 + b * r ^ m) ^ 3 := by
    rw [hμm, iteratedFDeriv_extremalMapOne_smul hb0 hb1 hrm0 hrm1 hℓ hz₀ hℓz (by omega),
      Complex.ofReal_pow,
      show ((2 : ℕ).factorial : ℂ) * (1 - (b : ℂ) ^ 2) * (-(b : ℂ)) ^ (2 - 1) *
          ((r : ℂ) ^ m) ^ 2 / (1 + (b : ℂ) * (r : ℂ) ^ m) ^ (2 + 1) =
        -((2 * b * (1 - b ^ 2) * r ^ (2 * m) / (1 + b * r ^ m) ^ 3 : ℝ) : ℂ) by
          push_cast; rw [show (2 : ℕ).factorial = 2 by rfl, show 2 * m = m * 2 by ring, pow_mul]
          ring,
      norm_neg, norm_ofReal_div_nonneg (by positivity) (pow_nonneg h1brm 3)]
    ring
  have hP_norm : ∀ s : ℕ, 1 ≤ s →
      ‖taylorHomogPoly (extremalMapOne b ℓ) s (extremalSchwarzMap ℓ k ((r : ℂ) • z₀))‖ =
        (1 - b ^ 2) * b ^ (s - 1) * r ^ (k * s) := fun s hs ↦ by
    rw [hμk, taylorHomogPoly_extremalMapOne hs, map_smul, hℓz, smul_eq_mul, mul_one,
      norm_mul, norm_mul, norm_pow, norm_neg, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hb0, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hr0 k),
      show 1 - (b : ℂ) ^ 2 = ((1 - b ^ 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg hb2, ← pow_mul]
  have hF0 : ‖extremalMapOne b ℓ 0‖ = b := by
    rw [extremalMapOne_zero, Complex.norm_real, Real.norm_of_nonneg hb0]
  have htail := refinedBohrSum_tail_eval hb0 hb1 hr0 hr1 hk hz₀ hF0 hP_norm
  rw [refinedBohrSumOne_apply]; linarith [hF_val, hfderiv_val, hfderiv2_val, htail]

/-- Exact radial evaluation of `Papers.arxiv_2607_25269.refinedBohrSumTwo` on
`Papers.arxiv_2607_25269.extremalMapTwo b ℓ` with `Papers.arxiv_2607_25269.extremalSchwarzMap ℓ m`
and `Papers.arxiv_2607_25269.extremalSchwarzMap ℓ k`. -/
theorem refinedBohrSumTwo_extremalMapTwo {b r : ℝ} {ℓ : E →L[ℂ] ℂ} {z₀ : E} {m k : ℕ}
    (hb0 : 0 ≤ b) (hb1 : b < 1) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hm : 1 ≤ m) (hk : 1 ≤ k) (hz₀ : ‖z₀‖ = 1) (hℓz : ℓ z₀ = 1) (hℓ : ‖ℓ‖ ≤ 1) :
    refinedBohrSumTwo (extremalMapTwo b ℓ) (extremalSchwarzMap ℓ m)
        (extremalSchwarzMap ℓ k) k ((r : ℂ) • z₀) =
      ((b - r ^ m) / (1 - b * r ^ m)) ^ 2 + (1 - b ^ 2) * r ^ m / (1 - b * r ^ m) ^ 2 +
        b * (1 - b ^ 2) * r ^ (2 * m) / (1 - b * r ^ m) ^ 3 +
        (1 - b ^ 2) * b ^ 2 * r ^ (3 * k) / (1 - b * r ^ k) +
        (1 - b ^ 2) ^ 2 * r ^ (3 * k) / (1 - r ^ k) +
        (1 / (1 + b) + r ^ k / (1 - r ^ k)) *
          ((1 - b ^ 2) ^ 2 * b ^ 2 * r ^ (4 * k) / (1 - b ^ 2 * r ^ (2 * k))) := by
  have hrm0 : 0 ≤ r ^ m := pow_nonneg hr0 m
  have hrm1 : r ^ m < 1 := pow_lt_one₀ hr0 hr1 (by omega)
  have hb2 : 0 ≤ 1 - b ^ 2 := by nlinarith
  have h1brm : 0 ≤ 1 - b * r ^ m := by nlinarith
  have hμm := extremalSchwarzMap_smul hm hℓz r
  have hμk := extremalSchwarzMap_smul hk hℓz r
  have hF_val : ‖extremalMapTwo b ℓ (extremalSchwarzMap ℓ m ((r : ℂ) • z₀))‖ ^ 2 =
      ((b - r ^ m) / (1 - b * r ^ m)) ^ 2 := by
    rw [hμm, extremalMapTwo_apply, map_smul, hℓz, smul_eq_mul, mul_one, Complex.ofReal_pow,
      show ((b : ℂ) - (r : ℂ) ^ m) / (1 - (b : ℂ) * (r : ℂ) ^ m) =
        (((b - r ^ m) / (1 - b * r ^ m) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hfderiv_val : ‖fderiv ℂ (extremalMapTwo b ℓ) (extremalSchwarzMap ℓ m ((r : ℂ) • z₀))
        (extremalSchwarzMap ℓ m ((r : ℂ) • z₀))‖ = (1 - b ^ 2) * r ^ m / (1 - b * r ^ m) ^ 2 := by
    rw [hμm, fderiv_extremalMapTwo_smul hb0 hb1 hrm0 hrm1 hℓ hz₀ hℓz, Complex.ofReal_pow,
      show -(1 - (b : ℂ) ^ 2) * (r : ℂ) ^ m / (1 - (b : ℂ) * (r : ℂ) ^ m) ^ 2 =
        -(((1 - b ^ 2) * r ^ m / (1 - b * r ^ m) ^ 2 : ℝ) : ℂ) by push_cast; ring, norm_neg]
    exact norm_ofReal_div_nonneg (mul_nonneg hb2 hrm0) (sq_nonneg _)
  have hfderiv2_val : (2 : ℝ)⁻¹ * ‖iteratedFDeriv ℂ 2 (extremalMapTwo b ℓ)
        (extremalSchwarzMap ℓ m ((r : ℂ) • z₀))
        (fun _ ↦ extremalSchwarzMap ℓ m ((r : ℂ) • z₀))‖ =
      b * (1 - b ^ 2) * r ^ (2 * m) / (1 - b * r ^ m) ^ 3 := by
    rw [hμm, iteratedFDeriv_extremalMapTwo_smul hb0 hb1 hrm0 hrm1 hℓ hz₀ hℓz (by omega),
      Complex.ofReal_pow,
      show -((2 : ℕ).factorial : ℂ) * (1 - (b : ℂ) ^ 2) * (b : ℂ) ^ (2 - 1) *
          ((r : ℂ) ^ m) ^ 2 / (1 - (b : ℂ) * (r : ℂ) ^ m) ^ (2 + 1) =
        -((2 * b * (1 - b ^ 2) * r ^ (2 * m) / (1 - b * r ^ m) ^ 3 : ℝ) : ℂ) by
          push_cast; rw [show (2 : ℕ).factorial = 2 by rfl, show 2 * m = m * 2 by ring, pow_mul]
          ring,
      norm_neg, norm_ofReal_div_nonneg (by positivity) (pow_nonneg h1brm 3)]
    ring
  have hP_norm : ∀ s : ℕ, 1 ≤ s →
      ‖taylorHomogPoly (extremalMapTwo b ℓ) s (extremalSchwarzMap ℓ k ((r : ℂ) • z₀))‖ =
        (1 - b ^ 2) * b ^ (s - 1) * r ^ (k * s) := fun s hs ↦ by
    rw [hμk, taylorHomogPoly_extremalMapTwo hs, map_smul, hℓz, smul_eq_mul, mul_one,
      Complex.ofReal_pow,
      show -(1 - (b : ℂ) ^ 2) * (b : ℂ) ^ (s - 1) * ((r : ℂ) ^ k) ^ s =
        -(((1 - b ^ 2) * b ^ (s - 1) * r ^ (k * s) : ℝ) : ℂ) by
          push_cast; rw [← pow_mul, mul_comm k s]; ring,
      norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hF0 : ‖extremalMapTwo b ℓ 0‖ = b := by
    rw [extremalMapTwo_zero, Complex.norm_real, Real.norm_of_nonneg hb0]
  have htail := refinedBohrSum_tail_eval hb0 hb1 hr0 hr1 hk hz₀ hF0 hP_norm
  rw [refinedBohrSumTwo_apply]; linarith [hF_val, hfderiv_val, hfderiv2_val, htail]

private lemma tsum_derivBohrSum_extremalMapTwo {b r : ℝ} {ℓ : E →L[ℂ] ℂ} {z₀ : E} {m N : ℕ}
    (hb0 : 0 < b) (hb1 : b < 1) (hr0 : 0 ≤ r) (hr1 : r < 1) (h2b : 2 * b * r ^ m < 1)
    (hm : 1 ≤ m) (hN : 1 ≤ N) (hz₀ : ‖z₀‖ = 1) (hℓz : ℓ z₀ = 1) (hℓ : ‖ℓ‖ ≤ 1) :
    (∑' k : ℕ, ((k + N).factorial : ℝ)⁻¹ *
        ‖iteratedFDeriv ℂ (k + N) (extremalMapTwo b ℓ) (extremalSchwarzMap ℓ m ((r : ℂ) • z₀))
          (fun _ ↦ extremalSchwarzMap ℓ m ((r : ℂ) • z₀))‖) =
      (1 - b ^ 2) * b ^ (N - 1) * r ^ (m * N) / ((1 - b * r ^ m) ^ N * (1 - 2 * b * r ^ m)) := by
  have hrm0 : 0 ≤ r ^ m := pow_nonneg hr0 m
  have hrm1 : r ^ m < 1 := pow_lt_one₀ hr0 hr1 (by omega)
  have hb2 : 0 ≤ 1 - b ^ 2 := by nlinarith
  have h1brm_pos : 0 < 1 - b * r ^ m := by nlinarith
  have h1_2b_pos : 0 < 1 - 2 * b * r ^ m := by linarith
  have hμm := extremalSchwarzMap_smul hm hℓz r
  let q : ℝ := b * r ^ m / (1 - b * r ^ m)
  have hq0 : 0 ≤ q := div_nonneg (mul_nonneg hb0.le hrm0) h1brm_pos.le
  have hq1 : q < 1 := (div_lt_one h1brm_pos).mpr (by linarith)
  have hfun : (fun k : ℕ ↦ ((k + N).factorial : ℝ)⁻¹ *
        ‖iteratedFDeriv ℂ (k + N) (extremalMapTwo b ℓ) (extremalSchwarzMap ℓ m ((r : ℂ) • z₀))
          (fun _ ↦ extremalSchwarzMap ℓ m ((r : ℂ) • z₀))‖) =
      fun k : ℕ ↦ ((1 - b ^ 2) * b ^ (N - 1) * r ^ (m * N) / (1 - b * r ^ m) ^ (N + 1)) *
        q ^ k := by
    ext k
    rw [hμm, iteratedFDeriv_extremalMapTwo_smul hb0.le hb1 hrm0 hrm1 hℓ hz₀ hℓz (by omega),
      Complex.ofReal_pow,
      show -(((k + N).factorial : ℕ) : ℂ) * (1 - (b : ℂ) ^ 2) * (b : ℂ) ^ (k + N - 1) *
          ((r : ℂ) ^ m) ^ (k + N) / (1 - (b : ℂ) * (r : ℂ) ^ m) ^ (k + N + 1) =
        -((((k + N).factorial : ℝ) * (1 - b ^ 2) * b ^ (k + N - 1) * r ^ (m * (k + N)) /
            (1 - b * r ^ m) ^ (k + N + 1) : ℝ) : ℂ) by
          push_cast; rw [← pow_mul, mul_comm m]; ring,
      norm_neg, norm_ofReal_div_nonneg (by positivity) (pow_nonneg h1brm_pos.le _)]
    have hfact_ne : ((k + N).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + N))
    dsimp only [q]
    rw [div_pow, mul_pow, show b ^ (k + N - 1) = b ^ (N - 1) * b ^ k by
        rw [show k + N - 1 = (N - 1) + k by omega, pow_add],
      show r ^ (m * (k + N)) = r ^ (m * N) * (r ^ m) ^ k by
        rw [mul_add, pow_add, pow_mul, mul_comm],
      show (1 - b * r ^ m) ^ (k + N + 1) = (1 - b * r ^ m) ^ (N + 1) * (1 - b * r ^ m) ^ k by
        rw [show k + N + 1 = (N + 1) + k by omega, pow_add]]
    field_simp [hfact_ne, h1brm_pos.ne']
  rw [hfun, tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]
  have h1q : 1 - q = (1 - 2 * b * r ^ m) / (1 - b * r ^ m) := by
    dsimp only [q]; field_simp [h1brm_pos.ne']; ring
  rw [h1q, pow_succ]; field_simp [h1brm_pos.ne', h1_2b_pos.ne']
  rw [mul_assoc _ (1 - b * r ^ m) _, ← pow_succ']

/-- Exact radial evaluation of `Papers.arxiv_2607_25269.derivBohrSumOne` on
`Papers.arxiv_2607_25269.extremalMapTwo b ℓ` with
`Papers.arxiv_2607_25269.extremalSchwarzMap ℓ m`. -/
theorem derivBohrSumOne_extremalMapTwo {b r : ℝ} {ℓ : E →L[ℂ] ℂ} {z₀ : E} {m N : ℕ}
    (hb0 : 0 < b) (hb1 : b < 1) (hr0 : 0 ≤ r) (hr1 : r < 1) (h2b : 2 * b * r ^ m < 1)
    (hm : 1 ≤ m) (hN : 1 ≤ N) (hz₀ : ‖z₀‖ = 1) (hℓz : ℓ z₀ = 1) (hℓ : ‖ℓ‖ ≤ 1) :
    derivBohrSumOne (extremalMapTwo b ℓ) (extremalSchwarzMap ℓ m) N ((r : ℂ) • z₀) =
      |b - r ^ m| / (1 - b * r ^ m) +
        (1 - b ^ 2) * b ^ (N - 1) * r ^ (m * N) /
          ((1 - b * r ^ m) ^ N * (1 - 2 * b * r ^ m)) := by
  have h1brm : 0 ≤ 1 - b * r ^ m := by
    have := pow_lt_one₀ hr0 hr1 (by omega : m ≠ 0); nlinarith
  have hF_val : ‖extremalMapTwo b ℓ (extremalSchwarzMap ℓ m ((r : ℂ) • z₀))‖ =
      |b - r ^ m| / (1 - b * r ^ m) := by
    rw [extremalSchwarzMap_smul hm hℓz r, extremalMapTwo_apply, map_smul, hℓz, smul_eq_mul,
      mul_one, Complex.ofReal_pow,
      show ((b : ℂ) - (r : ℂ) ^ m) / (1 - (b : ℂ) * (r : ℂ) ^ m) =
        (((b - r ^ m) / (1 - b * r ^ m) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_nonneg h1brm]
  rw [derivBohrSumOne_apply, hF_val,
    tsum_derivBohrSum_extremalMapTwo hb0 hb1 hr0 hr1 h2b hm hN hz₀ hℓz hℓ]

/-- Exact radial evaluation of `Papers.arxiv_2607_25269.derivBohrSumTwo` on
`Papers.arxiv_2607_25269.extremalMapTwo b ℓ` with
`Papers.arxiv_2607_25269.extremalSchwarzMap ℓ m`. -/
theorem derivBohrSumTwo_extremalMapTwo {b r : ℝ} {ℓ : E →L[ℂ] ℂ} {z₀ : E} {m N : ℕ}
    (hb0 : 0 < b) (hb1 : b < 1) (hr0 : 0 ≤ r) (hr1 : r < 1) (h2b : 2 * b * r ^ m < 1)
    (hm : 1 ≤ m) (hN : 1 ≤ N) (hz₀ : ‖z₀‖ = 1) (hℓz : ℓ z₀ = 1) (hℓ : ‖ℓ‖ ≤ 1) :
    derivBohrSumTwo (extremalMapTwo b ℓ) (extremalSchwarzMap ℓ m) N ((r : ℂ) • z₀) =
      ((b - r ^ m) / (1 - b * r ^ m)) ^ 2 +
        (1 - b ^ 2) * b ^ (N - 1) * r ^ (m * N) /
          ((1 - b * r ^ m) ^ N * (1 - 2 * b * r ^ m)) := by
  have hF_val : ‖extremalMapTwo b ℓ (extremalSchwarzMap ℓ m ((r : ℂ) • z₀))‖ ^ 2 =
      ((b - r ^ m) / (1 - b * r ^ m)) ^ 2 := by
    rw [extremalSchwarzMap_smul hm hℓz r, extremalMapTwo_apply, map_smul, hℓz, smul_eq_mul,
      mul_one, Complex.ofReal_pow,
      show ((b : ℂ) - (r : ℂ) ^ m) / (1 - (b : ℂ) * (r : ℂ) ^ m) =
        (((b - r ^ m) / (1 - b * r ^ m) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [derivBohrSumTwo_apply, hF_val,
    tsum_derivBohrSum_extremalMapTwo hb0 hb1 hr0 hr1 h2b hm hN hz₀ hℓz hℓ]

end ExtremalMaps

end Papers.arxiv_2607_25269
