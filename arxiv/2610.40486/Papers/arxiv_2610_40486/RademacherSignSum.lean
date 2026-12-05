module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yijia Fang, Hao Huang, "Average pairwise
   Hamming distance of a subset in a hypercube", arXiv:2610.40486,
   https://arxiv.org/abs/2610.40486v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2610_40486.CosineProduct
import Papers.arxiv_2610_40486.PhiLowerBound

/-!
# Rademacher Sign-Sum Bound and Equality Characterization

This module formalizes the Rademacher sign-sum inequality from `arXiv:2610.40486`: for independent
Rademacher random variables $\varepsilon_1, \dots, \varepsilon_n \in \{-1, 1\}$ and real
coefficients $a_1, \dots, a_n$ with $|a_i| \le 1$ and $\sum_{i=1}^n a_i^2 = 3$,
$$\mathbb{E}\left(\left|\sum_{i=1}^n \varepsilon_i a_i\right| - 2\right)_+ \le \frac{1}{4},$$
with equality if and only if exactly three of the coefficients $a_i$ equal $\pm 1$ and all
remaining coefficients vanish.

## Main declarations

- `Papers.arxiv_2610_40486.integral_rademacher_weighted_sum_sq`: second-moment identity
  $\mathbb{E}[(\sum_i \varepsilon_i a_i)^2] = \sum_i a_i^2$.
- `Papers.arxiv_2610_40486.integral_cos_mul_rademacher_weighted_sum`: characteristic-function
  identity $\mathbb{E}[\cos(t \sum_i \varepsilon_i a_i)] = \prod_i \cos(t a_i)$.
- `Papers.arxiv_2610_40486.rademacher_sign_sum_le`: sharp upper bound $1/4$ on
  $\mathbb{E}[(|\sum_i \varepsilon_i a_i| - 2)_+]$.
- `Papers.arxiv_2610_40486.rademacher_sign_sum_eq_iff`: exact characterization of equality.

## Source correspondence

- `main.tex` (`arXiv:2610.40486`):
  - Section 2 (`main.tex:165-183`, ): `integral_rademacher_weighted_sum_sq`,
    `integral_cos_mul_rademacher_weighted_sum`, `rademacher_sign_sum_le`,
    `rademacher_sign_sum_eq_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_40486

open MeasureTheory ProbabilityTheory

section RademacherMoments

private lemma ae_rademacher_pm_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {ε : Fin n → Ω → ℝ}
    (hlaw : ∀ i : Fin n, HasLaw (ε i) TauCeti.Probability.rademacherMeasure P) :
    ∀ᵐ ω ∂P, ∀ i : Fin n, ε i ω = 1 ∨ ε i ω = -1 :=
  Filter.eventually_all.mpr fun i ↦
    TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure (hlaw i).map_eq

private lemma aemeasurable_weightedSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {ε : Fin n → Ω → ℝ}
    (hlaw : ∀ i : Fin n, HasLaw (ε i) TauCeti.Probability.rademacherMeasure P)
    (a : Fin n → ℝ) :
    AEMeasurable (fun ω ↦ ∑ i : Fin n, ε i ω * a i) P :=
  Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ (hlaw i).aemeasurable.mul_const (a i)

private lemma ae_abs_weightedSum_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {ε : Fin n → Ω → ℝ}
    (hlaw : ∀ i : Fin n, HasLaw (ε i) TauCeti.Probability.rademacherMeasure P)
    (a : Fin n → ℝ) :
    ∀ᵐ ω ∂P, |∑ i : Fin n, ε i ω * a i| ≤ ∑ i : Fin n, |a i| := by
  filter_upwards [ae_rademacher_pm_one hlaw] with ω hω
  calc
    |∑ i : Fin n, ε i ω * a i| ≤ ∑ i : Fin n, |ε i ω * a i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin n, |a i| := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [abs_mul]
      rcases hω i with h1 | hm1
      · simp [h1]
      · simp [hm1]

private lemma integrable_weightedSum_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {ε : Fin n → Ω → ℝ}
    (hlaw : ∀ i : Fin n, HasLaw (ε i) TauCeti.Probability.rademacherMeasure P)
    (i j : Fin n) :
    Integrable (fun ω ↦ ε i ω * ε j ω) P := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ ε i ω * ε j ω) P :=
    ((hlaw i).aemeasurable.mul (hlaw j).aemeasurable).aestronglyMeasurable
  refine Integrable.of_bound hmeas 1 ?_
  filter_upwards [ae_rademacher_pm_one hlaw] with ω hω
  rw [Real.norm_eq_abs, abs_mul]
  rcases hω i with hi | hi <;> rcases hω j with hj | hj <;> simp [hi, hj]

/-- Second moment of a weighted sum of independent Rademacher random variables:
$\mathbb{E}[(\sum_{i=1}^n \varepsilon_i a_i)^2] = \sum_{i=1}^n a_i^2$. -/
theorem integral_rademacher_weighted_sum_sq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {ε : Fin n → Ω → ℝ} (hind : iIndepFun ε P)
    (hlaw : ∀ i : Fin n, HasLaw (ε i) TauCeti.Probability.rademacherMeasure P)
    (a : Fin n → ℝ) :
    ∫ ω, (∑ i : Fin n, ε i ω * a i) ^ 2 ∂P = ∑ i : Fin n, (a i) ^ 2 := by
  have hexpand : (fun ω ↦ (∑ i : Fin n, ε i ω * a i) ^ 2) =
      fun ω ↦ ∑ i : Fin n, ∑ j : Fin n, (a i * a j) * (ε i ω * ε j ω) := by
    ext ω
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hexpand, integral_finsetSum]
  · have hinner : ∀ i : Fin n,
        (∫ ω, ∑ j : Fin n, (a i * a j) * (ε i ω * ε j ω) ∂P) = (a i) ^ 2 := by
      intro i
      rw [integral_finsetSum]
      · have hterm : ∀ j : Fin n,
            (∫ ω, (a i * a j) * (ε i ω * ε j ω) ∂P) = if j = i then (a i) ^ 2 else 0 := by
          intro j
          rw [integral_const_mul]
          split_ifs with hji
          · subst hji
            have hsq : ∫ ω, ε j ω * ε j ω ∂P = 1 := by
              have hcomp : (fun ω ↦ ε j ω * ε j ω) = (fun x : ℝ ↦ x ^ 2) ∘ ε j := by
                ext ω; simp [sq]
              rw [hcomp, (hlaw j).integral_comp (by fun_prop),
                TauCeti.Probability.integral_pow_rademacherMeasure 2]
              norm_num
            rw [hsq]
            ring
          · have hij : i ≠ j := Ne.symm hji
            have hcross : ∫ ω, ε i ω * ε j ω ∂P = 0 := by
              rw [(hind.indepFun hij).integral_fun_mul_eq_mul_integral
                (hlaw i).aemeasurable.aestronglyMeasurable
                (hlaw j).aemeasurable.aestronglyMeasurable]
              have hi0 : P[ε i] = 0 := by
                rw [(hlaw i).integral_eq, TauCeti.Probability.integral_id_rademacherMeasure]
              rw [hi0, zero_mul]
            rw [hcross, mul_zero]
        simp_rw [hterm]
        simp
      · intro j _
        exact (integrable_weightedSum_mul hlaw i j).const_mul _
    simp_rw [hinner]
  · intro i _
    exact integrable_finsetSum Finset.univ fun j _ ↦
      (integrable_weightedSum_mul hlaw i j).const_mul _

/-- Characteristic-function identity for a weighted sum of independent Rademacher random
variables: $\mathbb{E}[\cos(t \sum_{i=1}^n \varepsilon_i a_i)] = \prod_{i=1}^n \cos(t a_i)$. -/
theorem integral_cos_mul_rademacher_weighted_sum
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {ε : Fin n → Ω → ℝ} (hind : iIndepFun ε P)
    (hlaw : ∀ i : Fin n, HasLaw (ε i) TauCeti.Probability.rademacherMeasure P)
    (a : Fin n → ℝ) (t : ℝ) :
    ∫ ω, Real.cos (t * ∑ i : Fin n, ε i ω * a i) ∂P = ∏ i : Fin n, Real.cos (t * a i) := by
  let f : Fin n → ℝ → ℂ := fun i x ↦ Complex.exp (((t * a i : ℝ) : ℂ) * (x : ℂ) * Complex.I)
  have hf_meas : ∀ i : Fin n, AEStronglyMeasurable (f i) (P.map (ε i)) := fun i ↦ by
    dsimp [f]
    exact Continuous.aestronglyMeasurable (by fun_prop)
  have hprod_eq : (fun ω ↦ ∏ i : Fin n, f i (ε i ω)) =
      fun ω ↦ Complex.exp (((t * ∑ i : Fin n, ε i ω * a i : ℝ) : ℂ) * Complex.I) := by
    ext ω
    dsimp [f]
    rw [← Complex.exp_sum]
    congr 1
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hre : (fun ω ↦ Real.cos (t * ∑ i : Fin n, ε i ω * a i)) =
      fun ω ↦ RCLike.re (∏ i : Fin n, f i (ε i ω)) := by
    ext ω
    rw [congrFun hprod_eq ω]
    exact (Complex.exp_ofReal_mul_I_re _).symm
  have hint_prod : Integrable (fun ω ↦ ∏ i : Fin n, f i (ε i ω)) P := by
    rw [hprod_eq]
    have hcont : Continuous (fun r : ℝ ↦ Complex.exp ((r : ℂ) * Complex.I)) := by fun_prop
    have hmeas : AEStronglyMeasurable
        (fun ω ↦ Complex.exp (((t * ∑ i : Fin n, ε i ω * a i : ℝ) : ℂ) * Complex.I)) P :=
      (hcont.measurable.comp_aemeasurable
        ((aemeasurable_weightedSum hlaw a).const_mul t)).aestronglyMeasurable
    refine Integrable.of_bound hmeas 1 (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Complex.norm_exp_ofReal_mul_I]
  have hfactor : ∀ i : Fin n, ∫ ω, f i (ε i ω) ∂P = ((Real.cos (t * a i) : ℝ) : ℂ) := by
    intro i
    have hcomp : (fun ω ↦ f i (ε i ω)) = f i ∘ ε i := rfl
    rw [hcomp, (hlaw i).integral_comp (Continuous.aestronglyMeasurable (by dsimp [f]; fun_prop))]
    have hcf : ∫ x : ℝ, f i x ∂TauCeti.Probability.rademacherMeasure =
        charFun TauCeti.Probability.rademacherMeasure (t * a i) := by
      rw [MeasureTheory.charFun_apply_real]
    rw [hcf, TauCeti.Probability.charFun_rademacherMeasure]
  rw [hre, integral_re hint_prod,
    hind.integral_fun_prod_comp (fun i ↦ (hlaw i).aemeasurable) hf_meas,
    Finset.prod_congr rfl fun i _ ↦ hfactor i, ← Complex.ofReal_prod]
  exact RCLike.ofReal_re _

end RademacherMoments

section SignSumInequality

private lemma integrable_weightedSum_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {ε : Fin n → Ω → ℝ}
    (hlaw : ∀ i : Fin n, HasLaw (ε i) TauCeti.Probability.rademacherMeasure P)
    (a : Fin n → ℝ) :
    Integrable (fun ω ↦ (∑ i : Fin n, ε i ω * a i) ^ 2) P := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ (∑ i : Fin n, ε i ω * a i) ^ 2) P :=
    ((aemeasurable_weightedSum hlaw a).pow_const 2).aestronglyMeasurable
  refine Integrable.of_bound hmeas ((∑ i : Fin n, |a i|) ^ 2) ?_
  filter_upwards [ae_abs_weightedSum_le hlaw a] with ω hω
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) hω 2

private lemma integrable_cos_mul_weightedSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {ε : Fin n → Ω → ℝ}
    (hlaw : ∀ i : Fin n, HasLaw (ε i) TauCeti.Probability.rademacherMeasure P)
    (a : Fin n → ℝ) (t : ℝ) :
    Integrable (fun ω ↦ Real.cos (t * ∑ i : Fin n, ε i ω * a i)) P := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ Real.cos (t * ∑ i : Fin n, ε i ω * a i)) P :=
    (Real.continuous_cos.measurable.comp_aemeasurable
      ((aemeasurable_weightedSum hlaw a).const_mul t)).aestronglyMeasurable
  exact Integrable.of_bound hmeas 1 (Filter.Eventually.of_forall fun ω ↦ by
    rw [Real.norm_eq_abs]
    exact Real.abs_cos_le_one _)

private lemma integrable_phiPotential_weightedSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {ε : Fin n → Ω → ℝ}
    (hlaw : ∀ i : Fin n, HasLaw (ε i) TauCeti.Probability.rademacherMeasure P)
    (a : Fin n → ℝ) :
    Integrable (fun ω ↦ phiPotential (∑ i : Fin n, ε i ω * a i)) P := by
  have hrewrite : (fun ω ↦ phiPotential (∑ i : Fin n, ε i ω * a i)) =
      fun ω ↦ ((∑ i : Fin n, ε i ω * a i) ^ 2 - 1) +
        (4 / Real.pi * Real.cos ((Real.pi / 2) * ∑ i : Fin n, ε i ω * a i) -
          1 / (3 * Real.pi) * (1 + Real.cos (Real.pi * ∑ i : Fin n, ε i ω * a i))) := by
    ext ω
    set u : ℝ := ∑ i : Fin n, ε i ω * a i
    have hcos_sq : (Real.cos (Real.pi * u / 2)) ^ 2 = (1 + Real.cos (Real.pi * u)) / 2 := by
      have h2 := Real.cos_two_mul (Real.pi * u / 2)
      rw [show 2 * (Real.pi * u / 2) = Real.pi * u by ring] at h2
      linarith
    rw [phiPotential_apply, hcos_sq, show Real.pi * u / 2 = (Real.pi / 2) * u by ring]
    ring
  rw [hrewrite]
  exact ((integrable_weightedSum_sq hlaw a).sub (integrable_const 1)).add
    (((integrable_cos_mul_weightedSum hlaw a (Real.pi / 2)).const_mul _).sub
      (((integrable_const 1).add (integrable_cos_mul_weightedSum hlaw a Real.pi)).const_mul _))

private lemma integrable_max_abs_weightedSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {ε : Fin n → Ω → ℝ}
    (hlaw : ∀ i : Fin n, HasLaw (ε i) TauCeti.Probability.rademacherMeasure P)
    (a : Fin n → ℝ) :
    Integrable (fun ω ↦ max (|∑ i : Fin n, ε i ω * a i| - 2) 0) P := by
  have hcont : Continuous (fun u : ℝ ↦ max (|u| - 2) 0) :=
    ((continuous_abs.sub continuous_const).max continuous_const)
  have hmeas : AEStronglyMeasurable (fun ω ↦ max (|∑ i : Fin n, ε i ω * a i| - 2) 0) P :=
    (hcont.measurable.comp_aemeasurable (aemeasurable_weightedSum hlaw a)).aestronglyMeasurable
  refine Integrable.of_bound hmeas ((∑ i : Fin n, |a i|) + 2) ?_
  filter_upwards [ae_abs_weightedSum_le hlaw a] with ω hω
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
  exact max_le (by linarith) (by positivity)

private lemma integral_phiPotential_weightedSum
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {ε : Fin n → Ω → ℝ} (hind : iIndepFun ε P)
    (hlaw : ∀ i : Fin n, HasLaw (ε i) TauCeti.Probability.rademacherMeasure P)
    {a : Fin n → ℝ} (ha_sq : ∑ i : Fin n, (a i) ^ 2 = 3) :
    ∫ ω, phiPotential (∑ i : Fin n, ε i ω * a i) ∂P =
      2 + (1 / (3 * Real.pi)) *
        (12 * ∏ i : Fin n, Real.cos (Real.pi * |a i| / 2) - 1 -
          ∏ i : Fin n, Real.cos (2 * (Real.pi * |a i| / 2))) := by
  let f₁ : Ω → ℝ := fun ω ↦ (∑ i : Fin n, ε i ω * a i) ^ 2 - 1
  let f₂ : Ω → ℝ := fun ω ↦ 4 / Real.pi * Real.cos ((Real.pi / 2) * ∑ i : Fin n, ε i ω * a i)
  let f₃ : Ω → ℝ := fun ω ↦
    1 / (3 * Real.pi) * (1 + Real.cos (Real.pi * ∑ i : Fin n, ε i ω * a i))
  have hf₁_int : Integrable f₁ P := (integrable_weightedSum_sq hlaw a).sub (integrable_const 1)
  have hf₂_int : Integrable f₂ P :=
    (integrable_cos_mul_weightedSum hlaw a (Real.pi / 2)).const_mul _
  have hf₃_int : Integrable f₃ P :=
    ((integrable_const 1).add (integrable_cos_mul_weightedSum hlaw a Real.pi)).const_mul _
  have hrewrite : (fun ω ↦ phiPotential (∑ i : Fin n, ε i ω * a i)) =
      fun ω ↦ f₁ ω + (f₂ ω - f₃ ω) := by
    ext ω
    dsimp [f₁, f₂, f₃]
    set u : ℝ := ∑ i : Fin n, ε i ω * a i
    have hcos_sq : (Real.cos (Real.pi * u / 2)) ^ 2 = (1 + Real.cos (Real.pi * u)) / 2 := by
      have h2 := Real.cos_two_mul (Real.pi * u / 2)
      rw [show 2 * (Real.pi * u / 2) = Real.pi * u by ring] at h2
      linarith
    rw [phiPotential_apply, hcos_sq, show Real.pi * u / 2 = (Real.pi / 2) * u by ring]
    ring
  have hf₁_val : ∫ ω, f₁ ω ∂P = 2 := by
    dsimp [f₁]
    rw [integral_sub (integrable_weightedSum_sq hlaw a) (integrable_const 1),
      integral_rademacher_weighted_sum_sq hind hlaw a, ha_sq]
    simp
    norm_num
  have hf₂_val : ∫ ω, f₂ ω ∂P = 4 / Real.pi * ∏ i : Fin n, Real.cos (Real.pi * |a i| / 2) := by
    dsimp [f₂]
    rw [integral_const_mul, integral_cos_mul_rademacher_weighted_sum hind hlaw a (Real.pi / 2)]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [show (Real.pi / 2) * a i = Real.pi * a i / 2 by ring]
    rcases le_total 0 (a i) with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, show Real.pi * -a i / 2 = -(Real.pi * a i / 2) by ring, Real.cos_neg]
  have hf₃_val : ∫ ω, f₃ ω ∂P =
      1 / (3 * Real.pi) * (1 + ∏ i : Fin n, Real.cos (2 * (Real.pi * |a i| / 2))) := by
    dsimp [f₃]
    rw [integral_const_mul,
      integral_add (integrable_const 1) (integrable_cos_mul_weightedSum hlaw a Real.pi),
      integral_cos_mul_rademacher_weighted_sum hind hlaw a Real.pi]
    simp only [integral_const, smul_eq_mul, probReal_univ, one_mul]
    congr 2
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [show 2 * (Real.pi * |a i| / 2) = Real.pi * |a i| by ring]
    rcases le_total 0 (a i) with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, mul_neg, Real.cos_neg]
  have h1 := integral_add hf₁_int (hf₂_int.sub hf₃_int)
  have h2 := integral_sub hf₂_int hf₃_int
  have hsplit : ∫ ω, f₁ ω + (f₂ ω - f₃ ω) ∂P =
      ∫ ω, f₁ ω ∂P + (∫ ω, f₂ ω ∂P - ∫ ω, f₃ ω ∂P) := by
    change ∫ ω, f₁ ω + (f₂ ω - f₃ ω) ∂P = ∫ ω, f₁ ω ∂P + ∫ ω, f₂ ω - f₃ ω ∂P at h1
    change ∫ ω, f₂ ω - f₃ ω ∂P = ∫ ω, f₂ ω ∂P - ∫ ω, f₃ ω ∂P at h2
    rw [h1, h2]
  rw [hrewrite, hsplit, hf₁_val, hf₂_val, hf₃_val]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]
  ring

private lemma theta_mem_Icc_and_sq_sum {n : ℕ} {a : Fin n → ℝ}
    (ha_abs : ∀ i, |a i| ≤ 1) (ha_sq : ∑ i, (a i) ^ 2 = 3) :
    (∀ i : Fin n, Real.pi * |a i| / 2 ∈ Set.Icc 0 (Real.pi / 2)) ∧
      ∑ i : Fin n, (Real.pi * |a i| / 2) ^ 2 = 3 * Real.pi ^ 2 / 4 := by
  refine ⟨fun i ↦ ?_, ?_⟩
  · constructor
    · positivity
    · have hpi : 0 ≤ Real.pi := Real.pi_pos.le
      nlinarith [ha_abs i]
  · calc
      ∑ i : Fin n, (Real.pi * |a i| / 2) ^ 2 =
          (Real.pi ^ 2 / 4) * ∑ i : Fin n, (a i) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [div_pow, mul_pow, sq_abs]
        ring
      _ = 3 * Real.pi ^ 2 / 4 := by rw [ha_sq]; ring

/-- **Rademacher Sign-Sum Inequality**: for independent Rademacher random variables
$\varepsilon_1, \dots, \varepsilon_n$ and real weights $a_i$ with $|a_i| \le 1$ and
$\sum_{i=1}^n a_i^2 = 3$, $\mathbb{E}[(|\sum_{i=1}^n \varepsilon_i a_i| - 2)_+] \le \frac{1}{4}$. -/
theorem rademacher_sign_sum_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {ε : Fin n → Ω → ℝ} (hind : iIndepFun ε P)
    (hlaw : ∀ i : Fin n, HasLaw (ε i) TauCeti.Probability.rademacherMeasure P)
    {a : Fin n → ℝ} (ha_abs : ∀ i, |a i| ≤ 1) (ha_sq : ∑ i, (a i) ^ 2 = 3) :
    ∫ ω, max (|∑ i : Fin n, ε i ω * a i| - 2) 0 ∂P ≤ 1 / 4 := by
  let θ : Fin n → ℝ := fun i ↦ Real.pi * |a i| / 2
  obtain ⟨hθ, hθ_sum⟩ := theta_mem_Icc_and_sq_sum ha_abs ha_sq
  have hcos := cosine_product_le θ hθ hθ_sum
  have hphi_le : ∫ ω, phiPotential (∑ i : Fin n, ε i ω * a i) ∂P ≤ 2 := by
    rw [integral_phiPotential_weightedSum hind hlaw ha_sq]
    have hcoeff : 0 ≤ 1 / (3 * Real.pi) := by positivity
    have hdiff : 12 * ∏ i : Fin n, Real.cos (θ i) - 1 -
        ∏ i : Fin n, Real.cos (2 * θ i) ≤ 0 := by linarith
    have hmul : (1 / (3 * Real.pi)) *
        (12 * ∏ i : Fin n, Real.cos (θ i) - 1 - ∏ i : Fin n, Real.cos (2 * θ i)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hcoeff hdiff
    linarith
  have hmono : 8 * ∫ ω, max (|∑ i : Fin n, ε i ω * a i| - 2) 0 ∂P ≤
      ∫ ω, phiPotential (∑ i : Fin n, ε i ω * a i) ∂P := by
    rw [← integral_const_mul]
    exact integral_mono ((integrable_max_abs_weightedSum hlaw a).const_mul 8)
      (integrable_phiPotential_weightedSum hlaw a) (fun ω ↦ phiPotential_ge _)
  linarith

private lemma abs_sum_three_pm_one {x₁ x₂ x₃ : ℝ}
    (hx₁ : x₁ = 1 ∨ x₁ = -1) (hx₂ : x₂ = 1 ∨ x₂ = -1) (hx₃ : x₃ = 1 ∨ x₃ = -1) :
    |x₁ + x₂ + x₃| = 1 ∨ |x₁ + x₂ + x₃| = 3 := by
  rcases hx₁ with rfl | rfl <;> rcases hx₂ with rfl | rfl <;> rcases hx₃ with rfl | rfl <;>
    norm_num

/-- **Rademacher Sign-Sum Equality Characterization**: for independent Rademacher random
variables $\varepsilon_1, \dots, \varepsilon_n$ and real weights $a_i$ with $|a_i| \le 1$ and
$\sum_{i=1}^n a_i^2 = 3$, equality $\mathbb{E}[(|\sum_{i=1}^n \varepsilon_i a_i| - 2)_+] =
\frac{1}{4}$ holds if and only if exactly three $a_i$ belong to $\{-1, 1\}$ and all remaining
$a_i$ vanish. -/
theorem rademacher_sign_sum_eq_iff
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {ε : Fin n → Ω → ℝ} (hind : iIndepFun ε P)
    (hlaw : ∀ i : Fin n, HasLaw (ε i) TauCeti.Probability.rademacherMeasure P)
    {a : Fin n → ℝ} (ha_abs : ∀ i, |a i| ≤ 1) (ha_sq : ∑ i, (a i) ^ 2 = 3) :
    ∫ ω, max (|∑ i : Fin n, ε i ω * a i| - 2) 0 ∂P = 1 / 4 ↔
      ∃ S : Finset (Fin n), S.card = 3 ∧
        (∀ i ∈ S, a i = 1 ∨ a i = -1) ∧ (∀ i ∉ S, a i = 0) := by
  let θ : Fin n → ℝ := fun i ↦ Real.pi * |a i| / 2
  obtain ⟨hθ, hθ_sum⟩ := theta_mem_Icc_and_sq_sum ha_abs ha_sq
  have hcos := cosine_product_le θ hθ hθ_sum
  have hcoeff : 0 < 1 / (3 * Real.pi) := by positivity
  constructor
  · intro heq
    have hmono : 8 * ∫ ω, max (|∑ i : Fin n, ε i ω * a i| - 2) 0 ∂P ≤
        ∫ ω, phiPotential (∑ i : Fin n, ε i ω * a i) ∂P := by
      rw [← integral_const_mul]
      exact integral_mono ((integrable_max_abs_weightedSum hlaw a).const_mul 8)
        (integrable_phiPotential_weightedSum hlaw a) (fun ω ↦ phiPotential_ge _)
    have hphi_ge : 2 ≤ ∫ ω, phiPotential (∑ i : Fin n, ε i ω * a i) ∂P := by linarith
    have hphi_le : ∫ ω, phiPotential (∑ i : Fin n, ε i ω * a i) ∂P ≤ 2 := by
      rw [integral_phiPotential_weightedSum hind hlaw ha_sq]
      have hdiff : 12 * ∏ i : Fin n, Real.cos (θ i) - 1 -
          ∏ i : Fin n, Real.cos (2 * θ i) ≤ 0 := by linarith
      have hmul : (1 / (3 * Real.pi)) *
          (12 * ∏ i : Fin n, Real.cos (θ i) - 1 - ∏ i : Fin n, Real.cos (2 * θ i)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hcoeff.le hdiff
      linarith
    have hphi_eq : ∫ ω, phiPotential (∑ i : Fin n, ε i ω * a i) ∂P = 2 :=
      le_antisymm hphi_le hphi_ge
    rw [integral_phiPotential_weightedSum hind hlaw ha_sq] at hphi_eq
    have hmul_zero : (1 / (3 * Real.pi)) *
        (12 * ∏ i : Fin n, Real.cos (θ i) - 1 - ∏ i : Fin n, Real.cos (2 * θ i)) = 0 := by
      linarith
    have hcos_eq : 12 * ∏ i : Fin n, Real.cos (θ i) = 1 + ∏ i : Fin n, Real.cos (2 * θ i) := by
      have hdiff_zero := (mul_eq_zero.mp hmul_zero).resolve_left hcoeff.ne'
      linarith
    obtain ⟨S, hScard, hSmem, hSnot⟩ := (cosine_product_eq_iff θ hθ hθ_sum).mp hcos_eq
    refine ⟨S, hScard, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · have hθi : Real.pi * |a i| / 2 = Real.pi / 2 := hSmem i hi
      have habs : |a i| = 1 := by
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        field_simp [hpi] at hθi
        linarith
      exact abs_eq (by norm_num) |>.mp habs
    · have hθi : Real.pi * |a i| / 2 = 0 := hSnot i hi
      have habs : |a i| = 0 := by
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        have : Real.pi * |a i| = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_left hpi
      exact abs_eq_zero.mp habs
  · rintro ⟨S, hScard, hSmem, hSnot⟩
    have hθ_mem : ∀ i ∈ S, θ i = Real.pi / 2 := fun i hi ↦ by
      dsimp [θ]
      rcases hSmem i hi with h1 | hm1
      · simp [h1]
      · simp [hm1]
    have hθ_not : ∀ i ∉ S, θ i = 0 := fun i hi ↦ by
      dsimp [θ]
      simp [hSnot i hi]
    have hcos_eq : 12 * ∏ i : Fin n, Real.cos (θ i) = 1 + ∏ i : Fin n, Real.cos (2 * θ i) :=
      (cosine_product_eq_iff θ hθ hθ_sum).mpr ⟨S, hScard, hθ_mem, hθ_not⟩
    have hphi_eq : ∫ ω, phiPotential (∑ i : Fin n, ε i ω * a i) ∂P = 2 := by
      rw [integral_phiPotential_weightedSum hind hlaw ha_sq]
      have hdiff : 12 * ∏ i : Fin n, Real.cos (θ i) - 1 -
          ∏ i : Fin n, Real.cos (2 * θ i) = 0 := by linarith
      dsimp [θ] at hdiff
      rw [hdiff, mul_zero, add_zero]
    rcases Finset.card_eq_three.mp hScard with ⟨i₁, i₂, i₃, h12, h13, h23, rfl⟩
    have hae_eq : (fun ω ↦ phiPotential (∑ i : Fin n, ε i ω * a i)) =ᵐ[P]
        fun ω ↦ 8 * max (|∑ i : Fin n, ε i ω * a i| - 2) 0 := by
      filter_upwards [ae_rademacher_pm_one hlaw] with ω hω
      have hsum_eq : ∑ i : Fin n, ε i ω * a i =
          ε i₁ ω * a i₁ + ε i₂ ω * a i₂ + ε i₃ ω * a i₃ := by
        rw [← Finset.sum_subset (Finset.subset_univ {i₁, i₂, i₃})
          (fun i _ hi ↦ by rw [hSnot i hi, mul_zero])]
        rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
          Finset.sum_singleton]
        ring
      have hpm : ∀ k ∈ ({i₁, i₂, i₃} : Finset (Fin n)),
          ε k ω * a k = 1 ∨ ε k ω * a k = -1 := fun k hk ↦ by
        rcases hω k with hε | hε <;> rcases hSmem k hk with ha | ha <;> simp [hε, ha]
      have habs_cases : |∑ i : Fin n, ε i ω * a i| = 1 ∨ |∑ i : Fin n, ε i ω * a i| = 3 := by
        rw [hsum_eq]
        exact abs_sum_three_pm_one (hpm i₁ (by simp)) (hpm i₂ (by simp)) (hpm i₃ (by simp))
      exact (phiPotential_eq_iff _).mpr (by rcases habs_cases with h | h <;> simp [h])
    have hint_eq : ∫ ω, phiPotential (∑ i : Fin n, ε i ω * a i) ∂P =
        8 * ∫ ω, max (|∑ i : Fin n, ε i ω * a i| - 2) 0 ∂P := by
      rw [integral_congr_ae hae_eq, integral_const_mul]
    linarith

end SignSumInequality

end Papers.arxiv_2610_40486
