module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Fauss, H. Vincent Poor, and
   Abdelhak M. Zoubir, "The Nonparametric Kiefer--Weiss Problem", arXiv:2605.31465 (v1),
   https://arxiv.org/abs/2605.31465. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/


public import Papers.arxiv_2605_31465.OptimalPolicy
public import Papers.arxiv_2605_31465.ExamplesModels

import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# The Nonparametric Kiefer–Weiss Problem: Example Bellman Equations and Involution Symmetry

This module formalizes the simplified log-domain Bellman equations and likelihood-ratio involution
symmetry for the two Section 7 numerical examples (`manuscript.tex:503-570`) of Michael Fauss,
H. Vincent Poor, and Abdelhak M. Zoubir, *The Nonparametric Kiefer--Weiss Problem*
(`arXiv:2605.31465v1`), under standard Lean axioms:

1. **Bernoulli(`1/3` vs `2/3`) log-LR Bellman equation (`\label{eq:rho_bernoulli}`)**:
   exact base-2 log-likelihood ratios `±1`, Bellman equation `\eqref{eq:rho_bernoulli}`, and
   uniqueness.
2. **Gaussian `N(0, 1)` vs `N(1, 1)` log-LR Bellman equation (`\label{eq:rho_gauss}`)**:
   a.e. natural log-likelihood ratio `x - 1 / 2`, Bellman equation `\eqref{eq:rho_gauss}`, and
   uniqueness.
3. **Involution symmetry of `m*` (`manuscript.tex:568`)**: general `mapStoppingPolicy` invariance
   showing `mStar P₀ P₁ z⁻¹ = mStar P₀ P₁ z` under a measure-swapping measurable involution,
   instantiated for Bernoulli (`Bool.not`) and Gaussian (`1 - ·`).

## Source correspondence

`manuscript.tex`:
* Section 7 (`\label{eq:rho_bernoulli}`): `logStepLR_bernoulliThird_two`,
  `minimalStoppingCostLLR_bernoulli_bellman`, `minimalStoppingCostLLR_bernoulli_eq_of_bellman`.
* Section 7 (`\label{eq:rho_gauss}`): `logStepLR_stdGaussian_ae_exp`,
  `minimalStoppingCostLLR_gaussian_bellman`, `minimalStoppingCostLLR_gaussian_eq_of_bellman`.
* Section 7.2 (`manuscript.tex:568`): `mapStoppingPolicy`, `stoppingCost_inv_of_involution`,
  `minimalStoppingCost_inv_of_involution`, `unlimitedRandGain_inv_of_involution`,
  `mStar_inv_of_involution`, `mStar_bernoulliThird_inv`, `mStar_bernoulliThird_pow_neg`,
  `mStar_stdGaussian_inv`, `mStar_stdGaussian_exp_neg`.
-/

public section

open Filter MeasureTheory ProbabilityTheory InformationTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2605_31465

/-! ### 1. Bernoulli Eq. (32) (`\label{eq:rho_bernoulli}`) -/

section BernoulliBellman

/-- Base-2 log-likelihood ratio in the Bernoulli(`1/3` vs `2/3`) model takes values `±1`. -/
theorem logStepLR_bernoulliThird_two (b : Bool) :
    logStepLR bernoulliThirdMeasure bernoulliTwoThirdsMeasure 2 b = if b then 1 else -1 := by
  rw [logStepLR_apply, stepLR_bernoulliThird_apply, Real.logb]
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  cases b <;> simp [Real.log_inv, neg_div, div_self hlog2]

private lemma integral_bernoulliThird_logStepLR (f : ℝ → ℝ) (lam : ℝ) :
    ∫ x₀, f (lam + logStepLR bernoulliThirdMeasure bernoulliTwoThirdsMeasure 2 x₀)
        ∂bernoulliThirdMeasure =
      (2 / 3 : ℝ) * f (lam - 1) + (1 / 3 : ℝ) * f (lam + 1) := by
  rw [integral_bernoulliThirdMeasure]
  simp only [logStepLR_bernoulliThird_two, ↓reduceIte, Bool.false_eq_true, smul_eq_mul,
    ← sub_eq_add_neg]
  ring

/-- **Section 7 Eq. (32) (`\label{eq:rho_bernoulli}`)**: log-domain Bellman equation for the
Bernoulli(`1/3` vs `2/3`) model with base `2`. -/
theorem minimalStoppingCostLLR_bernoulli_bellman (lam : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (kwCap ((2 : ℝ) ^ lam) -
        minimalStoppingCostLLR bernoulliThirdMeasure bernoulliTwoThirdsMeasure 2 lam n) /
        (n : ℝ) =
      ⨆ m ∈ Set.Ici n,
        (kwCap ((2 : ℝ) ^ lam) -
          ((2 / 3 : ℝ) *
              minimalStoppingCostLLR bernoulliThirdMeasure bernoulliTwoThirdsMeasure 2
                (lam - 1) (m - 1) +
            (1 / 3 : ℝ) *
              minimalStoppingCostLLR bernoulliThirdMeasure bernoulliTwoThirdsMeasure 2
                (lam + 1) (m - 1))) /
          (m : ℝ) := by
  rw [minimalStoppingCostLLR_bellman bernoulliTwoThirdsMeasure_ac_bernoulliThirdMeasure
    bernoulliThirdMeasure_ac_bernoulliTwoThirdsMeasure (by norm_num) (by norm_num) lam hn]
  refine iSup_congr fun m ↦ ?_
  by_cases hm : m ∈ Set.Ici n
  · simp only [ciSup_pos hm]
    rw [integral_bernoulliThird_logStepLR (fun r ↦
      minimalStoppingCostLLR bernoulliThirdMeasure bernoulliTwoThirdsMeasure 2 r (m - 1))]
  · simp [hm]

/-- Uniqueness of the bounded measurable solution to the Bernoulli log-domain Bellman equation
`\eqref{eq:rho_bernoulli}`. -/
theorem minimalStoppingCostLLR_bernoulli_eq_of_bellman (g : ℝ → ℕ → ℝ)
    (hg_meas : ∀ n : ℕ, Measurable (fun lam ↦ g lam n))
    (hg_icc : ∀ lam : ℝ, ∀ n : ℕ, g lam n ∈ Set.Icc (0 : ℝ) 1)
    (hg_zero : ∀ lam : ℝ, g lam 0 = kwCap ((2 : ℝ) ^ lam))
    (hg_bell : ∀ lam : ℝ, ∀ n : ℕ, 1 ≤ n →
      (kwCap ((2 : ℝ) ^ lam) - g lam n) / (n : ℝ) =
        ⨆ m ∈ Set.Ici n,
          (kwCap ((2 : ℝ) ^ lam) -
            ((2 / 3 : ℝ) * g (lam - 1) (m - 1) + (1 / 3 : ℝ) * g (lam + 1) (m - 1))) /
            (m : ℝ)) :
    ∀ lam : ℝ, ∀ n : ℕ,
      g lam n = minimalStoppingCostLLR bernoulliThirdMeasure bernoulliTwoThirdsMeasure 2 lam n := by
  refine minimalStoppingCostLLR_eq_of_bellman
    bernoulliTwoThirdsMeasure_ac_bernoulliThirdMeasure
    bernoulliThirdMeasure_ac_bernoulliTwoThirdsMeasure (by norm_num) (by norm_num)
    g hg_meas hg_icc hg_zero fun lam n hn ↦ ?_
  rw [hg_bell lam n hn]
  refine iSup_congr fun m ↦ ?_
  by_cases hm : m ∈ Set.Ici n
  · simp only [ciSup_pos hm]
    rw [integral_bernoulliThird_logStepLR (fun r ↦ g r (m - 1))]
  · simp [hm]

end BernoulliBellman

/-! ### 2. Gaussian Eq. (33) (`\label{eq:rho_gauss}`) -/

section GaussianBellman

private lemma exp_one_rpow_eq (lam : ℝ) : (Real.exp 1) ^ lam = Real.exp lam := by
  rw [Real.rpow_def_of_pos (Real.exp_pos 1), Real.log_exp, one_mul]

/-- Almost-everywhere natural log-likelihood ratio `x - 1 / 2` in the Gaussian `N(0, 1)` vs
`N(1, 1)` model. -/
theorem logStepLR_stdGaussian_ae_exp :
    logStepLR stdGaussianMeasure unitMeanGaussianMeasure (Real.exp 1) =ᵐ[stdGaussianMeasure]
      fun x ↦ x - 1 / 2 := by
  filter_upwards [stepLR_stdGaussian_ae] with x hx
  rw [logStepLR_apply, hx, Real.logb, Real.log_exp, Real.log_exp, div_one]

private lemma integral_stdGaussian_add_logStepLR (g : ℝ → ℝ) (lam : ℝ) :
    ∫ x₀, g (lam + logStepLR stdGaussianMeasure unitMeanGaussianMeasure (Real.exp 1) x₀)
        ∂stdGaussianMeasure =
      ∫ x₀, g (lam + x₀ - 1 / 2) ∂stdGaussianMeasure :=
  integral_congr_ae <| logStepLR_stdGaussian_ae_exp.mono fun x₀ hx₀ ↦ by
    change g (lam + logStepLR _ _ _ x₀) = g (lam + x₀ - 1 / 2)
    rw [show logStepLR stdGaussianMeasure unitMeanGaussianMeasure (Real.exp 1) x₀ = x₀ - 1 / 2
      from hx₀, ← add_sub_assoc]

/-- **Section 7 Eq. (33) (`\label{eq:rho_gauss}`)**: natural-logarithm Bellman equation for the
Gaussian `N(0, 1)` vs `N(1, 1)` model. -/
theorem minimalStoppingCostLLR_gaussian_bellman (lam : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (kwCap (Real.exp lam) -
        minimalStoppingCostLLR stdGaussianMeasure unitMeanGaussianMeasure (Real.exp 1) lam n) /
        (n : ℝ) =
      ⨆ m ∈ Set.Ici n,
        (kwCap (Real.exp lam) -
          ∫ x₀, minimalStoppingCostLLR stdGaussianMeasure unitMeanGaussianMeasure (Real.exp 1)
            (lam + x₀ - 1 / 2) (m - 1) ∂stdGaussianMeasure) /
          (m : ℝ) := by
  have hbell := minimalStoppingCostLLR_bellman
    unitMeanGaussianMeasure_ac_stdGaussianMeasure stdGaussianMeasure_ac_unitMeanGaussianMeasure
    (Real.exp_pos 1) (Real.one_lt_exp_iff.mpr zero_lt_one).ne' lam hn
  rw [exp_one_rpow_eq] at hbell; rw [hbell]
  refine iSup_congr fun m ↦ ?_
  by_cases hm : m ∈ Set.Ici n
  · simp only [ciSup_pos hm]
    rw [integral_stdGaussian_add_logStepLR (fun r ↦
      minimalStoppingCostLLR stdGaussianMeasure unitMeanGaussianMeasure (Real.exp 1) r (m - 1))]
  · simp [hm]

/-- Uniqueness of the bounded measurable solution to the Gaussian log-domain Bellman equation
`\eqref{eq:rho_gauss}`. -/
theorem minimalStoppingCostLLR_gaussian_eq_of_bellman (g : ℝ → ℕ → ℝ)
    (hg_meas : ∀ n : ℕ, Measurable (fun lam ↦ g lam n))
    (hg_icc : ∀ lam : ℝ, ∀ n : ℕ, g lam n ∈ Set.Icc (0 : ℝ) 1)
    (hg_zero : ∀ lam : ℝ, g lam 0 = kwCap (Real.exp lam))
    (hg_bell : ∀ lam : ℝ, ∀ n : ℕ, 1 ≤ n →
      (kwCap (Real.exp lam) - g lam n) / (n : ℝ) =
        ⨆ m ∈ Set.Ici n,
          (kwCap (Real.exp lam) - ∫ x₀, g (lam + x₀ - 1 / 2) (m - 1) ∂stdGaussianMeasure) /
            (m : ℝ)) :
    ∀ lam : ℝ, ∀ n : ℕ,
      g lam n =
        minimalStoppingCostLLR stdGaussianMeasure unitMeanGaussianMeasure (Real.exp 1) lam n := by
  refine minimalStoppingCostLLR_eq_of_bellman
    unitMeanGaussianMeasure_ac_stdGaussianMeasure stdGaussianMeasure_ac_unitMeanGaussianMeasure
    (Real.exp_pos 1) (Real.one_lt_exp_iff.mpr zero_lt_one).ne'
    g hg_meas hg_icc (fun lam ↦ by rw [exp_one_rpow_eq, hg_zero lam]) fun lam n hn ↦ ?_
  rw [exp_one_rpow_eq, hg_bell lam n hn]
  refine iSup_congr fun m ↦ ?_
  by_cases hm : m ∈ Set.Ici n
  · simp only [ciSup_pos hm]
    rw [integral_stdGaussian_add_logStepLR (fun r ↦ g r (m - 1))]
  · simp [hm]

end GaussianBellman

/-! ### 3. General Involution Symmetry and Bernoulli / Gaussian Instantiations -/

section InvolutionSymmetry

/-- Pushforward/pullback of a stopping policy `ψ` along a measurable map `T : X → X`:
at stage `t` on finite prefix `u`, evaluates `ψ.prob t (fun i ↦ T (u i))`. -/
def mapStoppingPolicy {X : Type*} [MeasurableSpace X] (T : X → X) (hT : Measurable T)
    (ψ : StoppingPolicy X) : StoppingPolicy X where
  prob t u := ψ.prob t (fun i ↦ T (u i))
  measurable_prob t := (ψ.measurable_prob t).comp
    (Measurable.of_eval fun i ↦ hT.comp (measurable_pi_apply i))
  prob_mem_Icc t u := ψ.prob_mem_Icc t (fun i ↦ T (u i))

/-- Definitional unfolding of `mapStoppingPolicy`. -/
theorem mapStoppingPolicy_def {X : Type*} [MeasurableSpace X] (T : X → X) (hT : Measurable T)
    (ψ : StoppingPolicy X) :
    mapStoppingPolicy T hT ψ =
      { prob := fun t u ↦ ψ.prob t (fun i ↦ T (u i))
        measurable_prob := fun t ↦ (ψ.measurable_prob t).comp
          (Measurable.of_eval fun i ↦ hT.comp (measurable_pi_apply i))
        prob_mem_Icc := fun t u ↦ ψ.prob_mem_Icc t (fun i ↦ T (u i)) } := by rfl

/-- Stagewise conditional stopping probability of `mapStoppingPolicy`. -/
@[simp, grind =]
theorem mapStoppingPolicy_prob {X : Type*} [MeasurableSpace X] (T : X → X) (hT : Measurable T)
    (ψ : StoppingPolicy X) (t : ℕ) (u : Fin t → X) :
    (mapStoppingPolicy T hT ψ).prob t u = ψ.prob t (fun i ↦ T (u i)) := by rfl

private lemma seqPrefix_comp_eq {X : Type*} (T : X → X) (t : ℕ) (x : ℕ → X) :
    seqPrefix t (T ∘ x) = fun i ↦ T (seqPrefix t x i) := by ext i; simp

/-- Survival probability of `mapStoppingPolicy T hT ψ` along `x` equals that of `ψ` along
`T ∘ x`. -/
theorem survivalProb_mapStoppingPolicy {X : Type*} [MeasurableSpace X] (T : X → X)
    (hT : Measurable T) (ψ : StoppingPolicy X) (t : ℕ) (x : ℕ → X) :
    survivalProb (mapStoppingPolicy T hT ψ) t x = survivalProb ψ t (T ∘ x) := by
  simp only [survivalProb_def, mapStoppingPolicy_prob]
  exact Finset.prod_congr rfl fun n _ ↦ by rw [seqPrefix_comp_eq]

/-- Stopping-time probability mass of `mapStoppingPolicy T hT ψ` along `x` equals that of `ψ`
along `T ∘ x`. -/
theorem stopMass_mapStoppingPolicy {X : Type*} [MeasurableSpace X] (T : X → X) (hT : Measurable T)
    (ψ : StoppingPolicy X) (t : ℕ) (x : ℕ → X) :
    stopMass (mapStoppingPolicy T hT ψ) t x = stopMass ψ t (T ∘ x) := by
  rw [stopMass_def, stopMass_def, survivalProb_mapStoppingPolicy, mapStoppingPolicy_prob,
    seqPrefix_comp_eq]

/-- Conditional expected sample size of `mapStoppingPolicy T hT ψ` along `x` equals that of `ψ`
along `T ∘ x`. -/
theorem condExpectedSampleSize_mapStoppingPolicy {X : Type*} [MeasurableSpace X] (T : X → X)
    (hT : Measurable T) (ψ : StoppingPolicy X) (x : ℕ → X) :
    condExpectedSampleSize (mapStoppingPolicy T hT ψ) x = condExpectedSampleSize ψ (T ∘ x) := by
  simp only [condExpectedSampleSize_def, survivalProb_mapStoppingPolicy]

/-- `mapStoppingPolicy T hT` preserves `feasibleStoppingPolicies X c`. -/
theorem mapStoppingPolicy_mem_feasibleStoppingPolicies {X : Type*} [MeasurableSpace X]
    (T : X → X) (hT : Measurable T) {c : ℝ} {ψ : StoppingPolicy X}
    (hψ : ψ ∈ feasibleStoppingPolicies X c) :
    mapStoppingPolicy T hT ψ ∈ feasibleStoppingPolicies X c := by
  rw [mem_feasibleStoppingPolicies_iff] at hψ ⊢
  intro x; rw [condExpectedSampleSize_mapStoppingPolicy]; exact hψ (T ∘ x)

/-- If `T ∘ T = id`, `mapStoppingPolicy T hT` is an involution on `StoppingPolicy X`. -/
theorem mapStoppingPolicy_mapStoppingPolicy {X : Type*} [MeasurableSpace X] {T : X → X}
    (hTT : T ∘ T = id) (hT : Measurable T) (ψ : StoppingPolicy X) :
    mapStoppingPolicy T hT (mapStoppingPolicy T hT ψ) = ψ := by
  ext t u; simp only [mapStoppingPolicy_prob]; congr 1; ext i; exact congrFun hTT (u i)

private lemma stepLR_involution_ae {X : Type*} [MeasurableSpace X] {P₀ P₁ : Measure X}
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] {T : X → X} (hTT : T ∘ T = id)
    (hT : Measurable T) (hmap0 : P₀.map T = P₁) (hmap1 : P₁.map T = P₀) (hP₀ : P₀ ≪ P₁) :
    ∀ᵐ x ∂P₀, stepLR P₀ P₁ (T x) = (stepLR P₀ P₁ x)⁻¹ := by
  let e : X ≃ᵐ X :=
    { toFun := T, invFun := T, left_inv := congrFun hTT, right_inv := congrFun hTT
      measurable_toFun := hT, measurable_invFun := hT }
  have h1 : (fun x ↦ P₁.rnDeriv P₀ (T x)) =ᵐ[P₁] P₀.rnDeriv P₁ := by
    have h := e.measurableEmbedding.rnDeriv_map P₀ P₁
    simpa only [e, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, hmap0, hmap1] using h
  filter_upwards [hP₀.ae_le h1, (Measure.inv_rnDeriv' hP₀).symm] with x hx1 hx2
  rw [stepLR_apply, stepLR_apply, hx1, hx2, Pi.inv_apply, ENNReal.toReal_inv]

private lemma pi_map_comp_eq {X : Type*} [MeasurableSpace X] {P₀ P₁ : Measure X}
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] {T : X → X} (hT : Measurable T)
    (hmap : P₀.map T = P₁) (t : ℕ) :
    (Measure.pi fun _ : Fin t ↦ P₀).map (fun u (i : Fin t) ↦ T (u i)) =
      Measure.pi fun _ : Fin t ↦ P₁ := by
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  have hmeas : Measurable (fun (u : Fin t → X) (i : Fin t) ↦ T (u i)) :=
    Measurable.of_eval fun i ↦ hT.comp (measurable_pi_apply i)
  rw [Measure.map_apply hmeas (.univ_pi hs),
    show (fun (u : Fin t → X) (i : Fin t) ↦ T (u i)) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun i ↦ T ⁻¹' s i) from by ext u; simp,
    Measure.pi_pi]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [← hmap, Measure.map_apply hT (hs i)]

private lemma prefixLR_involution_ae {X : Type*} [MeasurableSpace X] {P₀ P₁ : Measure X}
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] {T : X → X} (hTT : T ∘ T = id)
    (hT : Measurable T) (hmap0 : P₀.map T = P₁) (hmap1 : P₁.map T = P₀)
    (hP₀ : P₀ ≪ P₁) (t : ℕ) :
    ∀ᵐ u ∂(Measure.pi fun _ : Fin t ↦ P₀),
      prefixLR P₀ P₁ t (fun i ↦ T (u i)) = (prefixLR P₀ P₁ t u)⁻¹ := by
  have hall : ∀ᵐ u ∂(Measure.pi fun _ : Fin t ↦ P₀), ∀ i : Fin t,
      stepLR P₀ P₁ (T (u i)) = (stepLR P₀ P₁ (u i))⁻¹ := by
    rw [eventually_all]; intro i
    exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin t ↦ P₀) (i := i)).eventually
      (stepLR_involution_ae hTT hT hmap0 hmap1 hP₀)
  filter_upwards [hall] with u hu
  simp only [prefixLR_apply, Finset.prod_congr rfl fun i _ ↦ hu i, Finset.prod_inv_distrib]

private lemma mul_kwCap_inv_mul_eq {z r : ℝ} (hz : 0 < z) (hr : 0 ≤ r) :
    z * kwCap (z⁻¹ * r) = r * kwCap (z * r⁻¹) := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp
  · simp only [kwCap_def]
    rcases le_or_gt z r with hzr | hrz
    · rw [min_eq_left (by rw [inv_mul_eq_div, one_le_div hz]; exact hzr),
        min_eq_right (by rw [← div_eq_mul_inv, div_le_one hr_pos]; exact hzr), mul_one]
      field_simp [hr_pos.ne']
    · rw [min_eq_right (by rw [inv_mul_eq_div, div_le_one hz]; exact hrz.le),
        min_eq_left (by rw [← div_eq_mul_inv, one_le_div hr_pos]; exact hrz.le), mul_one]
      field_simp [hz.ne']

/-- **Section 7 Involution Symmetry (policy cost)**: if `T` is a measurable involution swapping
`P₀` and `P₁` under mutual absolute continuity, then for `0 < z`,
`z * stoppingCost P₀ P₁ z⁻¹ (mapStoppingPolicy T hT ψ) = stoppingCost P₀ P₁ z ψ`. -/
theorem stoppingCost_inv_of_involution {X : Type*} [MeasurableSpace X] {P₀ P₁ : Measure X}
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] {T : X → X} (hTT : T ∘ T = id)
    (hT : Measurable T) (hmap0 : P₀.map T = P₁) (hmap1 : P₁.map T = P₀) (hP₁ : P₁ ≪ P₀)
    (hP₀ : P₀ ≪ P₁) {z : ℝ} (hz : 0 < z) (ψ : StoppingPolicy X) :
    z * stoppingCost P₀ P₁ z⁻¹ (mapStoppingPolicy T hT ψ) = stoppingCost P₀ P₁ z ψ := by
  rw [stoppingCost_eq_tsum_integral P₀ P₁ (inv_nonneg.mpr hz.le),
    stoppingCost_eq_tsum_integral P₀ P₁ hz.le, ← tsum_mul_left]
  refine tsum_congr fun t ↦ ?_
  let f : (Fin t → X) → ℝ := fun u ↦
    kwCap (z * (prefixLR P₀ P₁ t u)⁻¹) * prefixStopMass ψ t (fun i ↦ T (u i))
  let g : (Fin t → X) → ℝ := fun u ↦ kwCap (z * prefixLR P₀ P₁ t u) * prefixStopMass ψ t u
  have hm_swap : Measurable (fun (u : Fin t → X) (i : Fin t) ↦ T (u i)) :=
    Measurable.of_eval fun i ↦ hT.comp (measurable_pi_apply i)
  have hf_meas : Measurable f :=
    (measurable_kwCap.comp (measurable_const.mul (measurable_prefixLR P₀ P₁ t).inv)).mul
      ((measurable_prefixStopMass ψ t).comp hm_swap)
  have hg_meas : Measurable g :=
    (measurable_kwCap.comp (measurable_const.mul (measurable_prefixLR P₀ P₁ t))).mul
      (measurable_prefixStopMass ψ t)
  have h1 : z * ∫ x, kwCap (z⁻¹ * seqLR P₀ P₁ t x) * stopMass (mapStoppingPolicy T hT ψ) t x
        ∂(iidSeqMeasure P₀) =
      ∫ x, f (seqPrefix t x) * seqLR P₀ P₁ t x ∂(iidSeqMeasure P₀) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only [f]
    rw [stopMass_mapStoppingPolicy, ← prefixStopMass_seqPrefix, ← seqLR_apply,
      seqPrefix_comp_eq, ← mul_assoc, mul_kwCap_inv_mul_eq hz (seqLR_nonneg P₀ P₁ t x)]
    ring
  rw [h1, ← integral_seqPrefix_eq_integral_mul_seqLR hP₁ t hf_meas,
    integral_seqPrefix_iidSeqMeasure P₁ t hf_meas.aestronglyMeasurable,
    ← pi_map_comp_eq hT hmap0 t, integral_map hm_swap.aemeasurable hf_meas.aestronglyMeasurable]
  have h2 : ∫ u, f (fun i ↦ T (u i)) ∂(Measure.pi fun _ : Fin t ↦ P₀) =
      ∫ u, g u ∂(Measure.pi fun _ : Fin t ↦ P₀) := by
    refine integral_congr_ae ?_
    filter_upwards [prefixLR_involution_ae hTT hT hmap0 hmap1 hP₀ t] with u hu
    dsimp only [f, g]
    rw [hu, inv_inv, show (fun i ↦ T (T (u i))) = u from funext fun i ↦ congrFun hTT (u i)]
  have h3 : ∫ x, kwCap (z * seqLR P₀ P₁ t x) * stopMass ψ t x ∂(iidSeqMeasure P₀) =
      ∫ u, g u ∂(Measure.pi fun _ : Fin t ↦ P₀) := by
    simpa only [g, prefixStopMass_seqPrefix, seqLR_apply] using
      integral_seqPrefix_iidSeqMeasure P₀ t hg_meas.aestronglyMeasurable
  rw [h2, h3]

/-- **Section 7 Involution Symmetry (minimal cost)**: under a measure-swapping involution,
`z * minimalStoppingCost P₀ P₁ z⁻¹ c = minimalStoppingCost P₀ P₁ z c` for `0 < z`. -/
theorem minimalStoppingCost_inv_of_involution {X : Type*} [MeasurableSpace X] {P₀ P₁ : Measure X}
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] {T : X → X} (hTT : T ∘ T = id)
    (hT : Measurable T) (hmap0 : P₀.map T = P₁) (hmap1 : P₁.map T = P₀) (hP₁ : P₁ ≪ P₀)
    (hP₀ : P₀ ≪ P₁) {z : ℝ} (hz : 0 < z) (c : ℝ) :
    z * minimalStoppingCost P₀ P₁ z⁻¹ c = minimalStoppingCost P₀ P₁ z c := by
  have hle : ∀ {w : ℝ}, 0 < w →
      w * minimalStoppingCost P₀ P₁ w⁻¹ c ≤ minimalStoppingCost P₀ P₁ w c := by
    intro w hw
    nth_rw 2 [minimalStoppingCost_def]
    refine le_csInf ⟨_, fixedSampleStoppingPolicy X 0,
      by rw [mem_feasibleStoppingPolicies_iff]; intro x; simp, rfl⟩ ?_
    rintro _ ⟨ψ, hψ, rfl⟩
    dsimp only
    rw [← stoppingCost_inv_of_involution hTT hT hmap0 hmap1 hP₁ hP₀ hw ψ]
    exact mul_le_mul_of_nonneg_left
      (minimalStoppingCost_le_stoppingCost P₀ P₁ (inv_pos.mpr hw).le
        (mapStoppingPolicy_mem_feasibleStoppingPolicies T hT hψ)) hw.le
  refine le_antisymm (hle hz) ?_
  have h2 := mul_le_mul_of_nonneg_left (hle (inv_pos.mpr hz)) hz.le
  rwa [inv_inv, ← mul_assoc, mul_inv_cancel₀ hz.ne', one_mul] at h2

/-- **Section 7 Involution Symmetry (unlimited-randomness gain)**: under a measure-swapping
involution, `unlimitedRandGain P₀ P₁ z b = z * unlimitedRandGain P₀ P₁ z⁻¹ b` for `0 < z`. -/
theorem unlimitedRandGain_inv_of_involution {X : Type*} [MeasurableSpace X] {P₀ P₁ : Measure X}
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] {T : X → X} (hTT : T ∘ T = id)
    (hT : Measurable T) (hmap0 : P₀.map T = P₁) (hmap1 : P₁.map T = P₀) (hP₁ : P₁ ≪ P₀)
    (hP₀ : P₀ ≪ P₁) {z : ℝ} (hz : 0 < z) (b : ℝ) :
    unlimitedRandGain P₀ P₁ z b = z * unlimitedRandGain P₀ P₁ z⁻¹ b := by
  have hkw : z * kwCap z⁻¹ = kwCap z := by simpa using mul_kwCap_inv_mul_eq hz zero_le_one
  have hint_eq :
      z * ∫ x₀, minimalStoppingCost P₀ P₁ (z⁻¹ * stepLR P₀ P₁ x₀) (b - 1) ∂P₀ =
        ∫ x₀, minimalStoppingCost P₀ P₁ (z * stepLR P₀ P₁ x₀) (b - 1) ∂P₀ := by
    rw [← integral_const_mul]
    have hcongr1 :
        ∫ x₀, z * minimalStoppingCost P₀ P₁ (z⁻¹ * stepLR P₀ P₁ x₀) (b - 1) ∂P₀ =
          ∫ x₀, (P₁.rnDeriv P₀ x₀).toReal *
            minimalStoppingCost P₀ P₁ (z * (stepLR P₀ P₁ x₀)⁻¹) (b - 1) ∂P₀ := by
      refine integral_congr_ae ?_
      filter_upwards [ae_stepLR_pos_of_ac hP₀] with x₀ hx₀
      have hw : 0 < z * (stepLR P₀ P₁ x₀)⁻¹ := mul_pos hz (inv_pos.mpr hx₀)
      have hsymm := minimalStoppingCost_inv_of_involution hTT hT hmap0 hmap1 hP₁ hP₀ hw (b - 1)
      rw [mul_inv, inv_inv] at hsymm
      calc z * minimalStoppingCost P₀ P₁ (z⁻¹ * stepLR P₀ P₁ x₀) (b - 1)
          = (stepLR P₀ P₁ x₀ * (stepLR P₀ P₁ x₀)⁻¹) *
              (z * minimalStoppingCost P₀ P₁ (z⁻¹ * stepLR P₀ P₁ x₀) (b - 1)) := by
            rw [mul_inv_cancel₀ hx₀.ne', one_mul]
        _ = stepLR P₀ P₁ x₀ * (z * (stepLR P₀ P₁ x₀)⁻¹ *
              minimalStoppingCost P₀ P₁ (z⁻¹ * stepLR P₀ P₁ x₀) (b - 1)) := by ring
        _ = (P₁.rnDeriv P₀ x₀).toReal *
              minimalStoppingCost P₀ P₁ (z * (stepLR P₀ P₁ x₀)⁻¹) (b - 1) := by
            rw [hsymm, ← stepLR_apply]
    have hm_inv :
        Measurable (fun x₀ ↦ minimalStoppingCost P₀ P₁ (z * (stepLR P₀ P₁ x₀)⁻¹) (b - 1)) :=
      ((continuousOn_iff_continuous_domRestrict.mp
        (continuousOn_minimalStoppingCost_z hP₁ (b - 1))).measurable).comp
        ((measurable_const.mul (measurable_stepLR P₀ P₁).inv).subtype_mk :
          Measurable fun x₀ : X ↦ (⟨z * (stepLR P₀ P₁ x₀)⁻¹,
            mul_nonneg hz.le (inv_nonneg.mpr (stepLR_nonneg P₀ P₁ x₀))⟩ : Set.Ici (0 : ℝ)))
    have hmap_int :
        ∫ x₀, minimalStoppingCost P₀ P₁ (z * (stepLR P₀ P₁ x₀)⁻¹) (b - 1) ∂P₁ =
          ∫ y₀, minimalStoppingCost P₀ P₁ (z * (stepLR P₀ P₁ (T y₀))⁻¹) (b - 1) ∂P₀ := by
      have hm := integral_map hT.aemeasurable hm_inv.aestronglyMeasurable (μ := P₀)
      rwa [hmap0] at hm
    rw [hcongr1, integral_toReal_rnDeriv_mul hP₁, hmap_int]
    refine integral_congr_ae ?_
    filter_upwards [stepLR_involution_ae hTT hT hmap0 hmap1 hP₀] with x₀ hx₀
    rw [hx₀, inv_inv]
  rw [unlimitedRandGain_apply, unlimitedRandGain_apply, mul_div_assoc', mul_sub, hkw, hint_eq]

/-- **Section 7 Involution Symmetry (`mStar`)**: under a measure-swapping involution,
`mStar P₀ P₁ z⁻¹ = mStar P₀ P₁ z` for `0 < z`. -/
theorem mStar_inv_of_involution {X : Type*} [MeasurableSpace X] {P₀ P₁ : Measure X}
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] {T : X → X} (hTT : T ∘ T = id)
    (hT : Measurable T) (hmap0 : P₀.map T = P₁) (hmap1 : P₁.map T = P₀) (hP₁ : P₁ ≪ P₀)
    (hP₀ : P₀ ≪ P₁) {z : ℝ} (hz : 0 < z) :
    mStar P₀ P₁ z⁻¹ = mStar P₀ P₁ z := by
  have hzinv : 0 < z⁻¹ := inv_pos.mpr hz
  have hsup : supUnlimitedRandGain P₀ P₁ z 1 = z * supUnlimitedRandGain P₀ P₁ z⁻¹ 1 := by
    refine le_antisymm ?_ ?_
    · refine supUnlimitedRandGain_le P₀ P₁ z 1
        (mul_nonneg hz.le (supUnlimitedRandGain_nonneg hP₁ hzinv.le le_rfl)) fun b hb ↦ ?_
      rw [unlimitedRandGain_inv_of_involution hTT hT hmap0 hmap1 hP₁ hP₀ hz b]
      exact mul_le_mul_of_nonneg_left
        (unlimitedRandGain_le_supUnlimitedRandGain P₀ P₁ hzinv.le le_rfl hb) hz.le
    · rw [← le_div_iff₀' hz]
      refine supUnlimitedRandGain_le P₀ P₁ z⁻¹ 1
        (div_nonneg (supUnlimitedRandGain_nonneg hP₁ hz.le le_rfl) hz.le) fun b hb ↦ ?_
      rw [le_div_iff₀' hz, ← unlimitedRandGain_inv_of_involution hTT hT hmap0 hmap1 hP₁ hP₀ hz b]
      exact unlimitedRandGain_le_supUnlimitedRandGain P₀ P₁ hz.le le_rfl hb
  have hset :
      {m : ℕ | 0 ≤ z⁻¹ ∧ 1 ≤ m ∧
          unlimitedRandGain P₀ P₁ z⁻¹ (m : ℝ) = supUnlimitedRandGain P₀ P₁ z⁻¹ 1} =
        {m : ℕ | 0 ≤ z ∧ 1 ≤ m ∧
          unlimitedRandGain P₀ P₁ z (m : ℝ) = supUnlimitedRandGain P₀ P₁ z 1} := by
    ext m
    simp only [Set.mem_ofPred_eq, hzinv.le, hz.le, true_and]
    refine and_congr_right fun _ ↦ ?_
    rw [unlimitedRandGain_inv_of_involution hTT hT hmap0 hmap1 hP₁ hP₀ hz (m : ℝ), hsup]
    exact ⟨fun h ↦ by rw [h], fun h ↦ mul_left_cancel₀ hz.ne' h⟩
  rw [mStar_def, mStar_def, hset]

/-- Pushforward of `bernoulliThirdMeasure` under `Bool.not` is `bernoulliTwoThirdsMeasure`. -/
theorem bernoulliThirdMeasure_map_not :
    bernoulliThirdMeasure.map Bool.not = bernoulliTwoThirdsMeasure := by
  ext s _
  rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
  by_cases ht : true ∈ s <;> by_cases hf : false ∈ s
  · have hs : s = Set.univ := Set.eq_univ_iff_forall.mpr fun b ↦ by cases b <;> assumption
    rw [hs, Set.preimage_univ, measure_univ, measure_univ]
  · have hs : s = {true} := by ext b; cases b <;> simp [ht, hf]
    have hp : Bool.not ⁻¹' {true} = {false} := by ext b; cases b <;> simp
    rw [hs, hp, bernoulliThirdMeasure_singleton_false, bernoulliTwoThirdsMeasure_singleton_true]
  · have hs : s = {false} := by ext b; cases b <;> simp [ht, hf]
    have hp : Bool.not ⁻¹' {false} = {true} := by ext b; cases b <;> simp
    rw [hs, hp, bernoulliThirdMeasure_singleton_true, bernoulliTwoThirdsMeasure_singleton_false]
  · have hs : s = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun b ↦ by cases b <;> assumption
    rw [hs, Set.preimage_empty, measure_empty, measure_empty]

/-- Pushforward of `bernoulliTwoThirdsMeasure` under `Bool.not` is `bernoulliThirdMeasure`. -/
theorem bernoulliTwoThirdsMeasure_map_not :
    bernoulliTwoThirdsMeasure.map Bool.not = bernoulliThirdMeasure := by
  rw [← bernoulliThirdMeasure_map_not,
    Measure.map_map Measurable.of_discrete Measurable.of_discrete,
    show Bool.not ∘ Bool.not = id from funext Bool.not_not, Measure.map_id]

/-- **Bernoulli Involution Symmetry**: `m*(1 / z) = m*(z)` for `0 < z`. -/
theorem mStar_bernoulliThird_inv {z : ℝ} (hz : 0 < z) :
    mStar bernoulliThirdMeasure bernoulliTwoThirdsMeasure z⁻¹ =
      mStar bernoulliThirdMeasure bernoulliTwoThirdsMeasure z :=
  mStar_inv_of_involution (funext Bool.not_not) Measurable.of_discrete
    bernoulliThirdMeasure_map_not bernoulliTwoThirdsMeasure_map_not
    bernoulliTwoThirdsMeasure_ac_bernoulliThirdMeasure
    bernoulliThirdMeasure_ac_bernoulliTwoThirdsMeasure hz

/-- **Bernoulli Log-Domain Symmetry (`manuscript.tex:568`)**: `m*(2^(-lam)) = m*(2^lam)` for all
`lam : ℝ`. -/
theorem mStar_bernoulliThird_pow_neg (lam : ℝ) :
    mStar bernoulliThirdMeasure bernoulliTwoThirdsMeasure ((2 : ℝ) ^ (-lam)) =
      mStar bernoulliThirdMeasure bernoulliTwoThirdsMeasure ((2 : ℝ) ^ lam) := by
  rw [Real.rpow_neg zero_le_two]
  exact mStar_bernoulliThird_inv (Real.rpow_pos_of_pos zero_lt_two lam)

private lemma gaussianReal_map_one_sub (m : ℝ) :
    (gaussianReal m 1).map (fun x : ℝ ↦ 1 - x) = gaussianReal (1 - m) 1 := by
  have hcomp : (fun x : ℝ ↦ 1 - x) = (fun y : ℝ ↦ y - (-1)) ∘ (fun x : ℝ ↦ -x) := by
    ext x; simp [Function.comp_apply]; ring
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_neg,
    gaussianReal_map_sub_const]
  congr 1; ring

/-- Pushforward of `stdGaussianMeasure` under `x ↦ 1 - x` is `unitMeanGaussianMeasure`. -/
theorem stdGaussianMeasure_map_one_sub :
    stdGaussianMeasure.map (fun x : ℝ ↦ 1 - x) = unitMeanGaussianMeasure := by
  rw [stdGaussianMeasure_def, unitMeanGaussianMeasure_def, gaussianReal_map_one_sub]; norm_num

/-- Pushforward of `unitMeanGaussianMeasure` under `x ↦ 1 - x` is `stdGaussianMeasure`. -/
theorem unitMeanGaussianMeasure_map_one_sub :
    unitMeanGaussianMeasure.map (fun x : ℝ ↦ 1 - x) = stdGaussianMeasure := by
  rw [stdGaussianMeasure_def, unitMeanGaussianMeasure_def, gaussianReal_map_one_sub]; norm_num

/-- **Gaussian Involution Symmetry**: `m*(1 / z) = m*(z)` for `0 < z`. -/
theorem mStar_stdGaussian_inv {z : ℝ} (hz : 0 < z) :
    mStar stdGaussianMeasure unitMeanGaussianMeasure z⁻¹ =
      mStar stdGaussianMeasure unitMeanGaussianMeasure z :=
  mStar_inv_of_involution (funext fun x ↦ by simp) (by fun_prop)
    stdGaussianMeasure_map_one_sub unitMeanGaussianMeasure_map_one_sub
    unitMeanGaussianMeasure_ac_stdGaussianMeasure
    stdGaussianMeasure_ac_unitMeanGaussianMeasure hz

/-- **Gaussian Log-Domain Symmetry (`manuscript.tex:568`)**: `m*(exp(-lam)) = m*(exp(lam))` for
all `lam : ℝ`. -/
theorem mStar_stdGaussian_exp_neg (lam : ℝ) :
    mStar stdGaussianMeasure unitMeanGaussianMeasure (Real.exp (-lam)) =
      mStar stdGaussianMeasure unitMeanGaussianMeasure (Real.exp lam) := by
  rw [Real.exp_neg]
  exact mStar_stdGaussian_inv (Real.exp_pos lam)

end InvolutionSymmetry

end Papers.arxiv_2605_31465
