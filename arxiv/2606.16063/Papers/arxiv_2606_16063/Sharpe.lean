module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthik Sheshadri, "Contested Cluster
   Selectors: Local Ambiguity, Normal Forms, and Backtracking Cost in Random Constraint
   Satisfaction", arXiv:2606.16063, https://arxiv.org/abs/2606.16063. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Bernoulli.Basic

/-!
# Sharpe Ratio versus Mean Churn

Formalization of Section 11 (`main.tex:475-492`) of Karthik Sheshadri, *Contested Cluster
Selectors: Local Ambiguity, Normal Forms, and Backtracking Cost in Random Constraint Satisfaction*
(`arXiv:2606.16063`).

A two-point churn random variable `X` taking value `C` with probability `p` and `0` with
probability `1 - p` is modeled by Mathlib's `ProbabilityTheory.bernoulliMeasure C 0 p`. We prove
its mean `p * C`, variance `p * (1 - p) * C ^ 2`, and Proposition 11.1 (`main.tex:479-485`): for
`C > 0` and `p ∈ (0, 1)`, the Sharpe ratio `E[X] / √Var(X)` equals `√(p / (1 - p))`, independent of
the churn magnitude `C`.

## Main results

* `Papers.arxiv_2606_16063.integral_id_bernoulliMeasure_churn`,
  `Papers.arxiv_2606_16063.integral_of_hasLaw_bernoulliMeasure_churn`:
  `E[X] = p * C` (`main.tex:488`).
* `Papers.arxiv_2606_16063.variance_id_bernoulliMeasure_churn`,
  `Papers.arxiv_2606_16063.variance_of_hasLaw_bernoulliMeasure_churn`:
  `Var(X) = p * (1 - p) * C ^ 2` (`main.tex:488`).
* `Papers.arxiv_2606_16063.sharpeRatio_of_hasLaw_bernoulliMeasure`:
  Proposition 11.1 (`main.tex:479-485`), `P[X] / √Var[X; P] = √(p / (1 - p))`.
* `Papers.arxiv_2606_16063.sharpeRatio_indep_of_churn_magnitude`:
  invariance of the Sharpe ratio with respect to positive churn magnitude `C`.
-/

public section

namespace Papers.arxiv_2606_16063

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory unitInterval

/-- The Sharpe ratio `E[X] / √Var(X)` of a real-valued random variable `X` under measure `P`. -/
noncomputable def sharpeRatio {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (P : Measure Ω) : ℝ :=
  P[X] / Real.sqrt (Var[X; P])

private theorem map_mul_bernoulliMeasure_one (C : ℝ) (p : I) :
    (bernoulliMeasure (1 : ℝ) 0 p).map (fun x : ℝ ↦ C * x) = bernoulliMeasure C 0 p := by
  simpa only [mul_one, mul_zero] using map_bernoulliMeasure (1 : ℝ) 0 (fun x : ℝ ↦ C * x) p

/-- A scaled two-point churn distribution `Ber(C, 0, p)` has mean `p * C`. -/
theorem integral_id_bernoulliMeasure_churn (C : ℝ) (p : I) :
    ∫ x, x ∂bernoulliMeasure C 0 p = (p : ℝ) * C := by
  rw [integral_bernoulliMeasure]
  simp only [smul_eq_mul, mul_zero, add_zero]

/-- A scaled two-point churn distribution `Ber(C, 0, p)` has variance `p * (1 - p) * C ^ 2`. -/
theorem variance_id_bernoulliMeasure_churn (C : ℝ) (p : I) :
    Var[id; bernoulliMeasure C 0 p] = (p : ℝ) * (1 - (p : ℝ)) * C ^ 2 := by
  have hlaw : HasLaw (fun x : ℝ ↦ C * x) (bernoulliMeasure C 0 p)
      (bernoulliMeasure (1 : ℝ) 0 p) :=
    ⟨(measurable_const_mul C).aemeasurable, map_mul_bernoulliMeasure_one C p⟩
  have hvar : Var[id; bernoulliMeasure C 0 p] =
      Var[fun x : ℝ ↦ C * x; bernoulliMeasure (1 : ℝ) 0 p] :=
    hlaw.variance_eq.symm
  rw [hvar]
  change Var[C • (id : ℝ → ℝ); bernoulliMeasure (1 : ℝ) 0 p] = _
  rw [variance_smul, TauCeti.Probability.variance_id_bernoulliMeasure]
  ring

/-- A random variable `X` with churn `C` with probability `p` and `0` with probability `1 - p`
has expectation `p * C` (`main.tex:488`). -/
theorem integral_of_hasLaw_bernoulliMeasure_churn {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {C : ℝ} {p : I}
    (hX : HasLaw X (bernoulliMeasure C 0 p) P) :
    P[X] = (p : ℝ) * C := by
  rw [hX.integral_eq, integral_id_bernoulliMeasure_churn]

/-- A random variable `X` with churn `C` with probability `p` and `0` with probability `1 - p`
has variance `p * (1 - p) * C ^ 2` (`main.tex:488`). -/
theorem variance_of_hasLaw_bernoulliMeasure_churn {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {C : ℝ} {p : I}
    (hX : HasLaw X (bernoulliMeasure C 0 p) P) :
    Var[X; P] = (p : ℝ) * (1 - (p : ℝ)) * C ^ 2 := by
  rw [hX.variance_eq, variance_id_bernoulliMeasure_churn]

/-- **Proposition 11.1 (`main.tex:479-485`)**: If a variable has positive churn `C > 0` with
probability `p ∈ (0, 1)` and churn `0` with probability `1 - p`, then its Sharpe ratio equals
`√(p / (1 - p))`, independent of `C`. -/
theorem sharpeRatio_of_hasLaw_bernoulliMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {C : ℝ} {p : I}
    (hX : HasLaw X (bernoulliMeasure C 0 p) P)
    (hC : 0 < C) (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) :
    sharpeRatio X P = Real.sqrt ((p : ℝ) / (1 - (p : ℝ))) := by
  have h1p : 0 < 1 - (p : ℝ) := sub_pos.mpr hp₁
  have hmul : 0 ≤ (p : ℝ) * (1 - (p : ℝ)) := mul_nonneg hp₀.le h1p.le
  rw [sharpeRatio, integral_of_hasLaw_bernoulliMeasure_churn hX,
    variance_of_hasLaw_bernoulliMeasure_churn hX]
  rw [Real.sqrt_mul hmul, Real.sqrt_sq hC.le, Real.sqrt_mul hp₀.le]
  have hsqrt_p_ne : Real.sqrt (p : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hp₀).ne'
  have hsqrt_1p_ne : Real.sqrt (1 - (p : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr h1p).ne'
  have hC_ne : C ≠ 0 := hC.ne'
  rw [Real.sqrt_div hp₀.le]
  have hp_eq : (p : ℝ) = Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) :=
    (Real.mul_self_sqrt hp₀.le).symm
  calc
    (p : ℝ) * C / (Real.sqrt (p : ℝ) * Real.sqrt (1 - (p : ℝ)) * C)
        = (Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) * C) /
            (Real.sqrt (p : ℝ) * Real.sqrt (1 - (p : ℝ)) * C) := by rw [← hp_eq]
    _ = Real.sqrt (p : ℝ) / Real.sqrt (1 - (p : ℝ)) := by
          field_simp [hsqrt_p_ne, hsqrt_1p_ne, hC_ne]

/-- Direct law-level form of Proposition 11.1 (`main.tex:479-485`) for `Ber(C, 0, p)`. -/
theorem sharpeRatio_bernoulliMeasure {C : ℝ} {p : I}
    (hC : 0 < C) (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) :
    sharpeRatio id (bernoulliMeasure C 0 p) = Real.sqrt ((p : ℝ) / (1 - (p : ℝ))) :=
  sharpeRatio_of_hasLaw_bernoulliMeasure
    ⟨measurable_id.aemeasurable, Measure.map_id⟩ hC hp₀ hp₁

/-- **Magnitude invariance (`main.tex:484,491`)**: two positive-churn Bernoulli variables with the
same activation probability `p ∈ (0, 1)` have identical Sharpe ratios regardless of their churn
magnitudes `C₁, C₂ > 0`. -/
theorem sharpeRatio_indep_of_churn_magnitude {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {X₁ : Ω₁ → ℝ} {X₂ : Ω₂ → ℝ}
    {C₁ C₂ : ℝ} {p : I}
    (hX₁ : HasLaw X₁ (bernoulliMeasure C₁ 0 p) P₁)
    (hX₂ : HasLaw X₂ (bernoulliMeasure C₂ 0 p) P₂)
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) :
    sharpeRatio X₁ P₁ = sharpeRatio X₂ P₂ := by
  rw [sharpeRatio_of_hasLaw_bernoulliMeasure hX₁ hC₁ hp₀ hp₁,
    sharpeRatio_of_hasLaw_bernoulliMeasure hX₂ hC₂ hp₀ hp₁]

/-- Joint non-vacuity witness for Proposition 11.1 (`main.tex:479-485`): with activation
probability `p = 1/2`, churn magnitudes `C₁ = 10` and `C₂ = 100` have distinct means (`5` vs. `50`)
yet identical Sharpe ratio `1`. -/
theorem sharpeRatio_nonvacuity_witness :
    let p : I := ⟨(1 : ℝ) / 2, by norm_num, by norm_num⟩
    (∫ x, x ∂bernoulliMeasure (10 : ℝ) 0 p) = 5 ∧
    (∫ x, x ∂bernoulliMeasure (100 : ℝ) 0 p) = 50 ∧
    sharpeRatio id (bernoulliMeasure (10 : ℝ) 0 p) = 1 ∧
    sharpeRatio id (bernoulliMeasure (100 : ℝ) 0 p) = 1 := by
  intro p
  have hp₀ : 0 < (p : ℝ) := by norm_num [p]
  have hp₁ : (p : ℝ) < 1 := by norm_num [p]
  have hs : Real.sqrt ((p : ℝ) / (1 - (p : ℝ))) = 1 := by norm_num [p]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [integral_id_bernoulliMeasure_churn]; norm_num [p]
  · rw [integral_id_bernoulliMeasure_churn]; norm_num [p]
  · rw [sharpeRatio_bernoulliMeasure (by norm_num) hp₀ hp₁, hs]
  · rw [sharpeRatio_bernoulliMeasure (by norm_num) hp₀ hp₁, hs]

end Papers.arxiv_2606_16063
