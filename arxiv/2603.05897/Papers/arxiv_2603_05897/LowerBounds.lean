module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petr Zamolodtchikov, "A Minimax Theory of
   Nonparametric Regression Under Covariate Shift", arXiv:2603.05897v1,
   https://arxiv.org/abs/2603.05897. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2603_05897.DistributionFamilies

import PaperLib.InformationTheory.KullbackLeibler.BinaryJeffreys
import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import PaperLib.Statistics.HighDimensional.MinimaxRisk
import PaperLib.Statistics.HighDimensional.HypercubePacking
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# Minimax Lower Bounds for Covariate-Shift Nonparametric Regression

Formalization under standard Lean axioms of the two-sample Gaussian-noise minimax lower bounds
over the Hölder ball $\mathcal{H}(L, \beta)$ and bounded-index local-mass classes
$\underline{\mathcal{P}}(D, \theta, \gamma, s)$ (and fixed-index Pareto subclasses) from
Section 3.1 and Appendix A.4 of Petr Zamolodtchikov's preprint *A Minimax Theory of Nonparametric
Regression Under Covariate Shift* (`arXiv:2603.05897v1`).

## Main declarations

* `Papers.«arxiv-2603.05897».lowerRate`, `Papers.«arxiv-2603.05897».lowerRateMin`,
  `Papers.«arxiv-2603.05897».lowerRate_nonneg`, `Papers.«arxiv-2603.05897».lowerRate_pos`,
  `Papers.«arxiv-2603.05897».lowerRate_le_one`,
  `Papers.«arxiv-2603.05897».lowerRateMin_le_lowerRate`: minimax lower-bound rate functions.
* `Papers.«arxiv-2603.05897».klDiv_regressionLaw_gaussian`,
  `Papers.«arxiv-2603.05897».klDiv_twoSampleRegressionLaw_gaussian`: exact relative entropy
  formulas for single- and two-sample covariate-shift Gaussian regression models.
* `Papers.«arxiv-2603.05897».lower_bound_minimax_fixedIndices`: uniform minimax lower bound
  over source–target pairs with exact integrability indices $(\gamma, s)$ when
  $\gamma < s / (1 - s)$.
* `Papers.«arxiv-2603.05897».lower_bound_minimax`,
  `Papers.«arxiv-2603.05897».lower_bound_minimax_minForm`,
  `Papers.«arxiv-2603.05897».lower_bound_minimax_exists`,
  `Papers.«arxiv-2603.05897».lower_bound_minimax_real`: full minimax lower bounds over
  $\underline{\mathcal{P}}(D, \theta, \gamma, s)$ for all $(\gamma, s) \in (0, \infty) \times
  (0, 1)$, in extended-real `iInf`/`iSup` and real-valued Bochner-integral forms.

## Source correspondence

From `main.tex`: Section 3.1 (`\label{th.lower.bound}`) and
Appendix A.4 (`\label{app.lower.bound}`, `\label{th.lower.bound.app}`).

## Source notes

* `\label{th.lower.bound}` / `\label{th.lower.bound.app}`: requires $\theta \ge
  \mathrm{Leb}(B(0, 1))$ instead of $\max(\mathrm{Leb}(B(0, 1)), \mathrm{Leb}(B(0, 1))^{-1}) <
  \theta$. When $d \ge 13$, $\mathrm{Leb}(B(0, 1)) < 1 < \mathrm{Leb}(B(0, 1))^{-1}$, so
  $\mathcal{P}(D, \mathrm{Leb}(B(0, 1)))$ is empty, and Pareto witnesses with finite scale
  $\sigma$ require strict inequality $\max(\omega, \omega^{-1}) < \theta$.
* `\label{app.lower.bound}` (lines 1850–1852 and remark at line 490): the Pareto construction
  $\alpha_Q = s / (1 - s)$, $\alpha_P = \alpha_Q / \gamma - 1$ yields positive $\alpha_P$ only
  when $\gamma < s / (1 - s)$. Consequently, the fixed-index minimax theorem holds under
  $\gamma < s / (1 - s)$, while the full $\underline{\mathcal{P}}(D, \theta, \gamma, s)$ bound
  holds for all $(\gamma, s) \in (0, \infty) \times (0, 1)$ by choosing $\alpha_P = 1 / 2$,
  $\alpha_Q = 2\gamma + 1$ with scale $\sigma$ growing with $\max(n, m)$ when
  $s / (1 - s) \le \gamma$.
-/

public section

open Filter MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2603_05897

/-! ### 1. Minimax lower-bound rate functions -/

section LowerRate

/-- Log-free minimax lower-bound rate matching the acceleration exponent in the acceleration
regime and `(max (n ^ min γ rBeta) (m ^ min s rBeta))⁻¹` outside it (remaining positive even when
`n = 0` and `m ≥ 2`, or `m = 0` and `n ≥ 2`). -/
@[expose] noncomputable def lowerRate (d : ℕ) (β γ s : ℝ) (n m : ℕ) : ℝ :=
  let rBeta := smoothnessRate d β
  if isAccelRegime rBeta γ s n m then
    let a := (rBeta - s) / (γ - s)
    let b := (γ - rBeta) / (γ - s)
    (n : ℝ) ^ (-γ * a) * (m : ℝ) ^ (-s * b)
  else
    (max ((n : ℝ) ^ min γ rBeta) ((m : ℝ) ^ min s rBeta))⁻¹

/-- Definitional unfolding of `lowerRate`. -/
lemma lowerRate_def (d : ℕ) (β γ s : ℝ) (n m : ℕ) :
    lowerRate d β γ s n m =
      let rBeta := smoothnessRate d β
      if isAccelRegime rBeta γ s n m then
        let a := (rBeta - s) / (γ - s)
        let b := (γ - rBeta) / (γ - s)
        (n : ℝ) ^ (-γ * a) * (m : ℝ) ^ (-s * b)
      else
        (max ((n : ℝ) ^ min γ rBeta) ((m : ℝ) ^ min s rBeta))⁻¹ := rfl

/-- Equivalent `min (n ^ (-min γ rBeta)) (m ^ (-min s rBeta))` rate expression outside the
acceleration regime. -/
@[expose] noncomputable def lowerRateMin (d : ℕ) (β γ s : ℝ) (n m : ℕ) : ℝ :=
  let rBeta := smoothnessRate d β
  if isAccelRegime rBeta γ s n m then
    let a := (rBeta - s) / (γ - s)
    let b := (γ - rBeta) / (γ - s)
    (n : ℝ) ^ (-γ * a) * (m : ℝ) ^ (-s * b)
  else
    min ((n : ℝ) ^ (-min γ rBeta)) ((m : ℝ) ^ (-min s rBeta))

/-- Definitional unfolding of `lowerRateMin`. -/
lemma lowerRateMin_def (d : ℕ) (β γ s : ℝ) (n m : ℕ) :
    lowerRateMin d β γ s n m =
      let rBeta := smoothnessRate d β
      if isAccelRegime rBeta γ s n m then
        let a := (rBeta - s) / (γ - s)
        let b := (γ - rBeta) / (γ - s)
        (n : ℝ) ^ (-γ * a) * (m : ℝ) ^ (-s * b)
      else
        min ((n : ℝ) ^ (-min γ rBeta)) ((m : ℝ) ^ (-min s rBeta)) := rfl

/-- Nonnegativity of `lowerRate`. -/
lemma lowerRate_nonneg (d : ℕ) (β γ s : ℝ) (n m : ℕ) : 0 ≤ lowerRate d β γ s n m := by
  rw [lowerRate_def]; dsimp only; split_ifs
  · positivity
  · exact inv_nonneg.mpr (le_trans (Real.rpow_nonneg (Nat.cast_nonneg n) _) (le_max_left _ _))

/-- In the acceleration regime with `1 < max n m`, `0 < γ`, and `0 < s`, both `1 ≤ n` and
`1 ≤ m`. -/
lemma one_le_of_isAccelRegime {rBeta γ s : ℝ} {n m : ℕ} (hγ : 0 < γ) (hs : 0 < s)
    (hnm : 1 < max n m) (hacc : isAccelRegime rBeta γ s n m) : 1 ≤ n ∧ 1 ≤ m := by
  rcases hacc.2.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hm_pos : (0 : ℝ) < (n : ℝ) ^ (γ / s) :=
      lt_of_lt_of_le (by exact_mod_cast (by omega : 0 < m)) h2
    have hn1 : 1 ≤ n := by
      by_contra! hn0
      have h0 : n = 0 := by omega
      subst h0; rw [Nat.cast_zero, Real.zero_rpow (div_pos hγ hs).ne'] at hm_pos
      exact lt_irrefl 0 hm_pos
    exact ⟨hn1, by omega⟩
  · have hn2 : 2 ≤ n := by omega
    have hm_pos : (0 : ℝ) < (m : ℝ) :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < n)) _) h1
    have hm1 : 1 ≤ m := by
      by_contra! hm0; have h0 : m = 0 := by omega
      subst h0; simp at hm_pos
    exact ⟨by omega, hm1⟩

/-- Strict positivity of `lowerRate` for `1 < max n m`, `0 < γ`, and `0 < s`. -/
lemma lowerRate_pos {d : ℕ} {β γ s : ℝ} {n m : ℕ} (hγ : 0 < γ) (hs : 0 < s)
    (hnm : 1 < max n m) : 0 < lowerRate d β γ s n m := by
  rw [lowerRate_def]; dsimp only; split_ifs with hacc
  · obtain ⟨hn1, hm1⟩ := one_le_of_isAccelRegime hγ hs hnm hacc
    exact mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn1) _)
      (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hm1) _)
  · refine inv_pos.mpr ?_
    rcases le_max_iff.mp (show 2 ≤ max n m by omega) with hn2 | hm2
    · exact lt_of_lt_of_le (Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < n)) _)
        (le_max_left _ _)
    · exact lt_of_lt_of_le (Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < m)) _)
        (le_max_right _ _)

/-- Upper bound `lowerRate d β γ s n m ≤ 1` for `1 < max n m`, `0 < β`, `0 < γ`, and `0 < s`. -/
lemma lowerRate_le_one {d : ℕ} {β γ s : ℝ} {n m : ℕ} (hβ : 0 < β) (hγ : 0 < γ) (hs : 0 < s)
    (hnm : 1 < max n m) : lowerRate d β γ s n m ≤ 1 := by
  rw [lowerRate_def]; dsimp only; have hr : 0 < smoothnessRate d β := smoothnessRate_pos hβ
  split_ifs with hacc
  · obtain ⟨hn1, hm1⟩ := one_le_of_isAccelRegime hγ hs hnm hacc
    obtain ⟨ha0, -, hb0, -, -⟩ := accelWeight_mem_Ioo hacc.2.2.1
    exact (mul_le_mul (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn1) (by nlinarith))
      (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hm1) (by nlinarith))
      (by positivity) zero_le_one).trans_eq (mul_one _)
  · refine inv_le_one_of_one_le₀ ?_
    rcases le_max_iff.mp (show 2 ≤ max n m by omega) with hn2 | hm2
    · exact (Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (lt_min hγ hr).le).trans
        (le_max_left _ _)
    · exact (Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ m)) (lt_min hs hr).le).trans
        (le_max_right _ _)

/-- Agreement of `lowerRateMin` and `lowerRate` whenever `1 ≤ n` and `1 ≤ m`. -/
lemma lowerRateMin_eq_lowerRate {d : ℕ} {β γ s : ℝ} {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    lowerRateMin d β γ s n m = lowerRate d β γ s n m := by
  rw [lowerRateMin_def, lowerRate_def]; dsimp only; split_ifs with hacc
  · rfl
  · have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr hn; have hm0 : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
    rw [Real.rpow_neg hn0.le, Real.rpow_neg hm0.le]
    rcases le_total ((n : ℝ) ^ min γ (smoothnessRate d β))
        ((m : ℝ) ^ min s (smoothnessRate d β)) with hle | hle
    · rw [max_eq_right hle, min_eq_right (inv_anti₀ (Real.rpow_pos_of_pos hn0 _) hle)]
    · rw [max_eq_left hle, min_eq_left (inv_anti₀ (Real.rpow_pos_of_pos hm0 _) hle)]

/-- Pointwise dominance `lowerRateMin d β γ s n m ≤ lowerRate d β γ s n m` for `0 < β`, `0 < γ`,
`0 < s`. -/
lemma lowerRateMin_le_lowerRate {d : ℕ} {β γ s : ℝ} {n m : ℕ} (hβ : 0 < β) (hγ : 0 < γ)
    (hs : 0 < s) : lowerRateMin d β γ s n m ≤ lowerRate d β γ s n m := by
  have hr : 0 < smoothnessRate d β := smoothnessRate_pos hβ
  by_cases hn : n = 0
  · subst hn; have hmin_pos := lt_min hγ hr
    rw [lowerRateMin_def, lowerRate_def]; dsimp only; split_ifs
    · rfl
    · simp only [Nat.cast_zero, Real.zero_rpow (neg_ne_zero.mpr hmin_pos.ne')]
      rw [min_eq_left (Real.rpow_nonneg (Nat.cast_nonneg m) _)]
      exact inv_nonneg.mpr (le_max_of_le_right (Real.rpow_nonneg (Nat.cast_nonneg m) _))
  · by_cases hm : m = 0
    · subst hm; have hmin_pos := lt_min hs hr
      rw [lowerRateMin_def, lowerRate_def]; dsimp only; split_ifs
      · rfl
      · simp only [Nat.cast_zero, Real.zero_rpow (neg_ne_zero.mpr hmin_pos.ne')]
        rw [min_eq_right (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
        exact inv_nonneg.mpr (le_max_of_le_left (Real.rpow_nonneg (Nat.cast_nonneg n) _))
    · exact (lowerRateMin_eq_lowerRate (Nat.pos_of_ne_zero hn) (Nat.pos_of_ne_zero hm)).le

end LowerRate

/-! ### 2. Kullback–Leibler divergence of Gaussian regression models -/

section GaussianRegressionKL

private lemma regressionLaw_eq_compProd {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    [SFinite P] (v : ℝ≥0) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f) :
    regressionLaw P (gaussianReal 0 v) f =
      P ⊗ₘ Kernel.mk (fun x ↦ gaussianReal (f x) v)
        (measurable_gaussianReal.comp (hf.prodMk measurable_const)) := by
  let κ : Kernel (EuclideanSpace ℝ (Fin d)) ℝ :=
    Kernel.mk (fun x ↦ gaussianReal (f x) v)
      (measurable_gaussianReal.comp (hf.prodMk measurable_const))
  have _hκ : IsMarkovKernel κ := ⟨fun x ↦ instIsProbabilityMeasureGaussianReal (f x) v⟩
  have hobs : Measurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ (p.1, f p.1 + p.2)) :=
    measurable_fst.prodMk ((hf.comp measurable_fst).add measurable_snd)
  ext s hs
  rw [regressionLaw_def, Measure.map_apply hobs hs, Measure.compProd_apply hs,
    Measure.prod_apply (hobs hs)]
  refine lintegral_congr fun x ↦ ?_
  have hpre : Prod.mk x ⁻¹' ((fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ (p.1, f p.1 + p.2)) ⁻¹' s) =
      (f x + ·) ⁻¹' (Prod.mk x ⁻¹' s) := by ext y; rfl
  rw [hpre, ← Measure.map_apply (measurable_const_add (f x)) (measurable_prodMk_left hs),
    gaussianReal_map_const_add, zero_add]; rfl

/-- Relative entropy of single-observation regression laws under common Gaussian noise
`gaussianReal 0 v` (`v ≠ 0`). -/
theorem klDiv_regressionLaw_gaussian {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P] {v : ℝ≥0} (hv : v ≠ 0) {f₁ f₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) (hint : Integrable (fun x ↦ (f₁ x - f₂ x) ^ 2) P) :
    klDiv (regressionLaw P (gaussianReal 0 v) f₁) (regressionLaw P (gaussianReal 0 v) f₂) =
      ENNReal.ofReal ((∫ x, (f₁ x - f₂ x) ^ 2 ∂P) / (2 * v)) := by
  let κ₁ : Kernel (EuclideanSpace ℝ (Fin d)) ℝ :=
    Kernel.mk (fun x ↦ gaussianReal (f₁ x) v)
      (measurable_gaussianReal.comp (hf₁.prodMk measurable_const))
  let κ₂ : Kernel (EuclideanSpace ℝ (Fin d)) ℝ :=
    Kernel.mk (fun x ↦ gaussianReal (f₂ x) v)
      (measurable_gaussianReal.comp (hf₂.prodMk measurable_const))
  have _hκ₁ : IsMarkovKernel κ₁ := ⟨fun x ↦ instIsProbabilityMeasureGaussianReal (f₁ x) v⟩
  have _hκ₂ : IsMarkovKernel κ₂ := ⟨fun x ↦ instIsProbabilityMeasureGaussianReal (f₂ x) v⟩
  rw [regressionLaw_eq_compProd P v hf₁, regressionLaw_eq_compProd P v hf₂,
    TauCeti.klDiv_compProd_right]
  have hpt : (fun x ↦ klDiv (κ₁ x) (κ₂ x)) =
      fun x ↦ ENNReal.ofReal ((f₁ x - f₂ x) ^ 2 / (2 * v)) := by
    ext x; exact klDiv_gaussianReal_same_var (f₁ x) (f₂ x) hv
  rw [hpt, ← ofReal_integral_eq_lintegral_ofReal (hint.div_const _)
    (Eventually.of_forall fun _ ↦ by positivity), integral_div]

/-- Relative entropy of two-sample covariate-shift regression laws under common Gaussian noise
`gaussianReal 0 v` (`v ≠ 0`). -/
theorem klDiv_twoSampleRegressionLaw_gaussian {d n m : ℕ}
    (P Q : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {v : ℝ≥0} (hv : v ≠ 0) {f₁ f₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (hintP : Integrable (fun x ↦ (f₁ x - f₂ x) ^ 2) P)
    (hintQ : Integrable (fun x ↦ (f₁ x - f₂ x) ^ 2) Q) :
    klDiv (twoSampleRegressionLaw d n m P Q (gaussianReal 0 v) f₁)
        (twoSampleRegressionLaw d n m P Q (gaussianReal 0 v) f₂) =
      ENNReal.ofReal
        (((n : ℝ) * ∫ x, (f₁ x - f₂ x) ^ 2 ∂P + (m : ℝ) * ∫ x, (f₁ x - f₂ x) ^ 2 ∂Q) /
          (2 * v)) := by
  have _hP1 := isProbabilityMeasure_regressionLaw (P_X := P) (P_ε := gaussianReal 0 v) hf₁
  have _hP2 := isProbabilityMeasure_regressionLaw (P_X := P) (P_ε := gaussianReal 0 v) hf₂
  have _hQ1 := isProbabilityMeasure_regressionLaw (P_X := Q) (P_ε := gaussianReal 0 v) hf₁
  have _hQ2 := isProbabilityMeasure_regressionLaw (P_X := Q) (P_ε := gaussianReal 0 v) hf₂
  have _hSP1 : IsProbabilityMeasure (regressionSampleLaw d n P (gaussianReal 0 v) f₁) := by
    rw [regressionSampleLaw_def]; infer_instance
  have _hSP2 : IsProbabilityMeasure (regressionSampleLaw d n P (gaussianReal 0 v) f₂) := by
    rw [regressionSampleLaw_def]; infer_instance
  have _hSQ1 : IsProbabilityMeasure (regressionSampleLaw d m Q (gaussianReal 0 v) f₁) := by
    rw [regressionSampleLaw_def]; infer_instance
  have _hSQ2 : IsProbabilityMeasure (regressionSampleLaw d m Q (gaussianReal 0 v) f₂) := by
    rw [regressionSampleLaw_def]; infer_instance
  rw [twoSampleRegressionLaw_def, twoSampleRegressionLaw_def, TauCeti.klDiv_prod_prod,
    regressionSampleLaw_def, regressionSampleLaw_def, klDiv_pi_const,
    regressionSampleLaw_def, regressionSampleLaw_def, klDiv_pi_const, Fintype.card_fin,
    Fintype.card_fin, klDiv_regressionLaw_gaussian P hv hf₁ hf₂ hintP,
    klDiv_regressionLaw_gaussian Q hv hf₁ hf₂ hintQ, ← ENNReal.ofReal_natCast n,
    ← ENNReal.ofReal_natCast m, ← ENNReal.ofReal_mul (Nat.cast_nonneg n),
    ← ENNReal.ofReal_mul (Nat.cast_nonneg m),
    ← ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg n) (div_nonneg (integral_nonneg fun _ ↦
      sq_nonneg _) (by positivity))) (mul_nonneg (Nat.cast_nonneg m) (div_nonneg
      (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)))]
  congr 1; ring

end GaussianRegressionKL

/-! ### 3. $L^2(Q)$ Fano reduction and symmetric product Pareto Fano lemma -/

section ParetoFano

private lemma l2Sq_rpow_half_triangle {d : ℕ} (Q : Measure (EuclideanSpace ℝ (Fin d)))
    {g₁ g₂ g₃ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg₁ : Measurable g₁) (hg₂ : Measurable g₂) (hg₃ : Measurable g₃) :
    (∫⁻ x, ENNReal.ofReal ((g₁ x - g₃ x) ^ 2) ∂Q) ^ (1 / 2 : ℝ) ≤
      (∫⁻ x, ENNReal.ofReal ((g₁ x - g₂ x) ^ 2) ∂Q) ^ (1 / 2 : ℝ) +
        (∫⁻ x, ENNReal.ofReal ((g₂ x - g₃ x) ^ 2) ∂Q) ^ (1 / 2 : ℝ) := by
  have hnorm_sq : ∀ w : EuclideanSpace ℝ (Fin d) → ℝ, Measurable w →
      (∫⁻ x, ENNReal.ofReal ((w x) ^ 2) ∂Q) ^ (1 / 2 : ℝ) = eLpNorm w 2 Q := fun w hw ↦ by
    have h20 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
    have h2t : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal h20 h2t hw.aestronglyMeasurable,
      ENNReal.toReal_ofNat]
    refine congrArg (· ^ (1 / 2 : ℝ)) (lintegral_congr fun x ↦ ?_)
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
      Real.rpow_two, sq_abs]
  change (∫⁻ x, ENNReal.ofReal (((g₁ - g₃) x) ^ 2) ∂Q) ^ (1 / 2 : ℝ) ≤
    (∫⁻ x, ENNReal.ofReal (((g₁ - g₂) x) ^ 2) ∂Q) ^ (1 / 2 : ℝ) +
      (∫⁻ x, ENNReal.ofReal (((g₂ - g₃) x) ^ 2) ∂Q) ^ (1 / 2 : ℝ)
  rw [hnorm_sq _ (hg₁.sub hg₃), hnorm_sq _ (hg₁.sub hg₂), hnorm_sq _ (hg₂.sub hg₃),
    show g₁ - g₃ = (g₁ - g₂) + (g₂ - g₃) by ext x; simp]
  exact eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)

private lemma l2_fano_risk_ge {d n m M : ℕ}
    (P Q : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {v : ℝ≥0} {B : Finset (Fin M → Bool)} (hB : 2 ≤ B.card)
    (f : (Fin M → Bool) → EuclideanSpace ℝ (Fin d) → ℝ)
    (hf_meas : ∀ b ∈ B, Measurable (f b))
    {δ βkl : ℝ} (hδ : 0 ≤ δ) (hβkl : 0 ≤ βkl)
    (hsep : ∀ b ∈ B, ∀ b' ∈ B, b ≠ b' → 4 * δ ^ 2 ≤ ∫ x, (f b x - f b' x) ^ 2 ∂Q)
    (hintQ : ∀ b ∈ B, ∀ b' ∈ B, Integrable (fun x ↦ (f b x - f b' x) ^ 2) Q)
    (hkl : ∀ b ∈ B, ∀ b' ∈ B, b ≠ b' →
      klDiv (twoSampleRegressionLaw d n m P Q (gaussianReal 0 v) (f b))
        (twoSampleRegressionLaw d n m P Q (gaussianReal 0 v) (f b')) ≤ ENNReal.ofReal βkl)
    (est : ((Fin n → EuclideanSpace ℝ (Fin d) × ℝ) ×
        (Fin m → EuclideanSpace ℝ (Fin d) × ℝ)) → EuclideanSpace ℝ (Fin d) → ℝ)
    (hest : Measurable (Function.uncurry est)) :
    ∃ b ∈ B, ENNReal.ofReal (δ ^ 2 * (1 - (βkl + Real.log 2) / Real.log B.card)) ≤
      ∫⁻ ω, (∫⁻ x, ENNReal.ofReal ((est ω x - f b x) ^ 2) ∂Q)
        ∂(twoSampleRegressionLaw d n m P Q (gaussianReal 0 v) (f b)) := by
  let Ω := (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) × (Fin m → EuclideanSpace ℝ (Fin d) × ℝ)
  let ν : (Fin M → Bool) → Measure Ω :=
    fun b ↦ twoSampleRegressionLaw d n m P Q (gaussianReal 0 v) (f b)
  obtain ⟨b₀, hb₀⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
  have hν_prob : ∀ b ∈ B, IsProbabilityMeasure (ν b) := fun b hb ↦ by
    have _hp := isProbabilityMeasure_regressionLaw (P_X := P) (P_ε := gaussianReal 0 v)
      (hf_meas b hb)
    have _hq := isProbabilityMeasure_regressionLaw (P_X := Q) (P_ε := gaussianReal 0 v)
      (hf_meas b hb)
    dsimp [ν]; rw [twoSampleRegressionLaw_def, regressionSampleLaw_def, regressionSampleLaw_def]
    infer_instance
  let A : (Fin M → Bool) → Set Ω := fun b ↦
    {ω : Ω | ∫⁻ x, ENNReal.ofReal ((est ω x - f b x) ^ 2) ∂Q < ENNReal.ofReal (δ ^ 2)}
  have hA_meas : ∀ b ∈ B, MeasurableSet (A b) := fun b hb ↦
    measurableSet_lt (((hest.sub ((hf_meas b hb).comp measurable_snd)).pow_const
      2).ennreal_ofReal.lintegral_prod_right) measurable_const
  have hdisj : (B : Set (Fin M → Bool)).PairwiseDisjoint A := by
    intro b hb b' hb' hne; rw [Function.onFun, Set.disjoint_left]; intro ω hωb hωb'
    have hest_ω : Measurable (est ω) := hest.comp (measurable_const.prodMk measurable_id)
    have htri := l2Sq_rpow_half_triangle Q (hf_meas b hb) hest_ω (hf_meas b' hb')
    rw [show (∫⁻ x, ENNReal.ofReal ((f b x - est ω x) ^ 2) ∂Q) =
        ∫⁻ x, ENNReal.ofReal ((est ω x - f b x) ^ 2) ∂Q from
      lintegral_congr fun x ↦ by rw [sub_sq_comm]] at htri
    have hlt_half : ∀ g : EuclideanSpace ℝ (Fin d) → ℝ,
        (∫⁻ x, ENNReal.ofReal ((est ω x - g x) ^ 2) ∂Q) < ENNReal.ofReal (δ ^ 2) →
          (∫⁻ x, ENNReal.ofReal ((est ω x - g x) ^ 2) ∂Q) ^ (1 / 2 : ℝ) < ENNReal.ofReal δ :=
      fun g hlt ↦ by
        have hr := ENNReal.rpow_lt_rpow hlt (by norm_num : (0 : ℝ) < 1 / 2)
        rwa [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg δ) (by norm_num),
          ← Real.sqrt_eq_rpow, Real.sqrt_sq hδ] at hr
    have hsum_lt :
        (∫⁻ x, ENNReal.ofReal ((est ω x - f b x) ^ 2) ∂Q) ^ (1 / 2 : ℝ) +
          (∫⁻ x, ENNReal.ofReal ((est ω x - f b' x) ^ 2) ∂Q) ^ (1 / 2 : ℝ) <
            ENNReal.ofReal (2 * δ) := by
      calc _ < ENNReal.ofReal δ + ENNReal.ofReal δ :=
            ENNReal.add_lt_add (hlt_half (f b) hωb) (hlt_half (f b') hωb')
        _ = ENNReal.ofReal (2 * δ) := by rw [← ENNReal.ofReal_add hδ hδ, two_mul]
    have hsep_half :
        ENNReal.ofReal (2 * δ) ≤
          (∫⁻ x, ENNReal.ofReal ((f b x - f b' x) ^ 2) ∂Q) ^ (1 / 2 : ℝ) := by
      have hle := ENNReal.ofReal_le_ofReal (hsep b hb b' hb' hne)
      rw [ofReal_integral_eq_lintegral_ofReal (hintQ b hb b' hb')
        (Eventually.of_forall fun _ ↦ sq_nonneg _), show 4 * δ ^ 2 = (2 * δ) ^ 2 by ring] at hle
      have hr := ENNReal.rpow_le_rpow hle (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rwa [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg (2 * δ)) (by norm_num),
        ← Real.sqrt_eq_rpow, Real.sqrt_sq (by linarith)] at hr
    exact not_lt_of_ge (hsep_half.trans htri) hsum_lt
  have hkl_fin : ∀ b ∈ B, klDiv (ν b) (ν b₀) ≠ ⊤ := fun b hb ↦ by
    have _hp := hν_prob b₀ hb₀; by_cases hbb : b = b₀
    · subst hbb; rw [klDiv_self]; exact ENNReal.zero_ne_top
    · exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hkl b hb b₀ hb₀ hbb)
  have _hp0 := hν_prob b₀ hb₀
  have hfano := InformationTheory.one_sub_avg_klDiv_add_log_two_div_log_le
    hB hdisj hA_meas hν_prob (ν b₀) hkl_fin
  have hcard_pos : (0 : ℝ) < B.card := by exact_mod_cast (by omega : 0 < B.card)
  have hd_le : (∑ b ∈ B, (klDiv (ν b) (ν b₀)).toReal) / B.card ≤ βkl := by
    rw [div_le_iff₀ hcard_pos]
    calc ∑ b ∈ B, (klDiv (ν b) (ν b₀)).toReal
        ≤ ∑ _b ∈ B, βkl := Finset.sum_le_sum fun b hb ↦ by
          by_cases hbb : b = b₀
          · subst hbb; simp [hβkl]
          · have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hkl b hb b₀ hb₀ hbb)
            rwa [ENNReal.toReal_ofReal hβkl] at hto
      _ = βkl * B.card := by simp [mul_comm]
  have hlog_pos : 0 < Real.log B.card := Real.log_pos (by exact_mod_cast (by omega : 1 < B.card))
  have hmiss_avg :
      1 - (βkl + Real.log 2) / Real.log B.card ≤ (∑ b ∈ B, (ν b).real (A b)ᶜ) / B.card := by
    have hsum_compl : ∑ b ∈ B, (ν b).real (A b)ᶜ = B.card - ∑ b ∈ B, (ν b).real (A b) := by
      have hterm : ∀ b ∈ B, (ν b).real (A b)ᶜ = 1 - (ν b).real (A b) := fun b hb ↦ by
        have _hp := hν_prob b hb; rw [measureReal_compl (hA_meas b hb), probReal_univ]
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        mul_one]
    rw [show (∑ b ∈ B, (ν b).real (A b)ᶜ) / B.card = 1 - (∑ b ∈ B, (ν b).real (A b)) / B.card by
      rw [hsum_compl, sub_div, div_self hcard_pos.ne']]
    have hdiv : ((∑ b ∈ B, (klDiv (ν b) (ν b₀)).toReal) / B.card + Real.log 2) / Real.log B.card ≤
        (βkl + Real.log 2) / Real.log B.card := by gcongr
    linarith
  have hex_b : ∃ b ∈ B, 1 - (βkl + Real.log 2) / Real.log B.card ≤ (ν b).real (A b)ᶜ := by
    by_contra hno; push Not at hno
    have hlt := Finset.sum_lt_sum_of_nonempty ⟨b₀, hb₀⟩ hno
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm] at hlt
    linarith [(div_lt_iff₀ hcard_pos).mpr hlt]
  obtain ⟨b, hb, hmiss_b⟩ := hex_b; refine ⟨b, hb, ?_⟩
  rcases le_or_gt (1 - (βkl + Real.log 2) / Real.log B.card) 0 with hnonpos | hpos
  · rw [ENNReal.ofReal_eq_zero.mpr (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg δ) hnonpos)]
    exact zero_le
  · have _hp := hν_prob b hb
    have hmarkov : ENNReal.ofReal (δ ^ 2) * (ν b) (A b)ᶜ ≤
        ∫⁻ ω, (∫⁻ x, ENNReal.ofReal ((est ω x - f b x) ^ 2) ∂Q) ∂(ν b) := by
      rw [← setLIntegral_const]
      exact (setLIntegral_mono' (hA_meas b hb).compl fun ω hω ↦ not_lt.mp hω).trans
        (setLIntegral_le_lintegral _ _)
    refine le_trans ?_ hmarkov
    rw [ENNReal.ofReal_mul (sq_nonneg δ), ← ofReal_measureReal (measure_ne_top (ν b) (A b)ᶜ)]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal hmiss_b) _

private noncomputable def klConst (d : ℕ) (L αP αQ : ℝ) (v : ℝ≥0) : ℝ :=
  (16 * (L / 2) ^ 2 * (∫ u, (unitBallBump d u) ^ 2 ∂volume) / (Real.log 2 * (2 * v))) *
    max ((αP / 2) ^ d) ((αQ / 2) ^ d)

private lemma klConst_pos {d : ℕ} {L αP αQ : ℝ} {v : ℝ≥0}
    (hL : 0 < L) (hαP : 0 < αP) (hv : v ≠ 0) :
    0 < klConst d L αP αQ v := by
  have hbump := integral_unitBallBump_sq_pos d
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hv' : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  unfold klConst
  exact mul_pos (div_pos (by positivity) (by positivity))
    (lt_of_lt_of_le (pow_pos (by positivity) d) (le_max_left _ _))

private noncomputable def sepConst (d : ℕ) (L αQ : ℝ) : ℝ :=
  (1 / 64) * (αQ / 8) ^ d * (3 : ℝ) ^ (-((d : ℝ) * (αQ + 1))) * (L / 2) ^ 2 *
    ∫ u, (unitBallBump d u) ^ 2 ∂volume

private lemma sepConst_pos {d : ℕ} {L αQ : ℝ} (hL : 0 < L) (hαQ : 0 < αQ) :
    0 < sepConst d L αQ := by
  have hbump := integral_unitBallBump_sq_pos d
  unfold sepConst
  exact mul_pos (mul_pos (mul_pos (mul_pos (by positivity) (pow_pos (by positivity) d))
    (Real.rpow_pos_of_pos zero_lt_three _)) (by positivity)) hbump

private lemma symProdPareto_fano_risk_ge {d n m : ℕ} (hd : 0 < d)
    {L β αP αQ σ a h : ℝ} (hL : 0 < L) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hαP : 0 < αP) (hαQ : 0 < αQ) (hσ : 0 < σ) (ha : σ ≤ a) (hh0 : 0 < h) (hh1 : h ≤ 1)
    {v : ℝ≥0} (hv : v ≠ 0) (hM : 32 ≤ (Nat.floor (a / (2 * h))) ^ d)
    (hkl : klConst d L αP αQ v * σ ^ (-(d : ℝ)) * h ^ (2 * β + d) *
      max ((n : ℝ) * (a / σ) ^ (-((d : ℝ) * (αP + 1))))
        ((m : ℝ) * (a / σ) ^ (-((d : ℝ) * (αQ + 1)))) ≤ 1 / 4)
    (est : ((Fin n → EuclideanSpace ℝ (Fin d) × ℝ) ×
        (Fin m → EuclideanSpace ℝ (Fin d) × ℝ)) → EuclideanSpace ℝ (Fin d) → ℝ)
    (hest : Measurable (Function.uncurry est)) :
    ∃ f ∈ holderBall d L β,
      ENNReal.ofReal (sepConst d L αQ * (a / σ) ^ (-((d : ℝ) * αQ)) * h ^ (2 * β)) ≤
        ∫⁻ ω, (∫⁻ x, ENNReal.ofReal ((est ω x - f x) ^ 2) ∂(symProdParetoMeasure d αQ σ))
          ∂(twoSampleRegressionLaw d n m (symProdParetoMeasure d αP σ)
            (symProdParetoMeasure d αQ σ) (gaussianReal 0 v) f) := by
  let mGrid : ℕ := Nat.floor (a / (2 * h))
  let M : ℕ := mGrid ^ d
  have hM32 : 32 ≤ M := hM
  have hM8 : 8 ≤ M := le_trans (by norm_num) hM32
  have ha_pos : 0 < a := lt_of_lt_of_le hσ ha
  have hmGrid_ge2 : 2 ≤ mGrid := by
    by_contra! hm1
    have hpow_le : mGrid ^ d ≤ 1 := (Nat.pow_le_pow_left (by omega) d).trans_eq (one_pow d)
    omega
  have h4h_le : 4 * h ≤ 2 * a - a := by
    have hle : (2 : ℝ) ≤ a / (2 * h) :=
      (by exact_mod_cast hmGrid_ge2 : (2 : ℝ) ≤ mGrid).trans (Nat.floor_le (by positivity))
    linarith [(le_div_iff₀ (by positivity)).mp hle]
  have hM_card : (a / (4 * h)) ^ d ≤ (M : ℝ) := by
    simpa [M, mGrid, show (2 * a - a) = a by ring] using card_cubeGrid_ge d hh0 h4h_le
  obtain ⟨B, hB2, hBlog, hBham⟩ := exists_binary_varshamov_gilbert_ge_eight (M := M) hM8
  let z : Fin M → EuclideanSpace ℝ (Fin d) := cubeGridPoint (d := d) (m := mGrid) a h
  have hz_sep : ∀ j k : Fin M, j ≠ k → 2 * h ≤ dist (z j) (z k) :=
    fun j k hjk ↦ dist_cubeGridPoint_ge hh0.le hjk
  have hz_box : ∀ j : Fin M,
      Metric.closedBall (z j) h ⊆ {x | ∀ i, x i ∈ Set.Icc a (2 * a)} := fun j ↦
    closedBall_cubeGridPoint_subset hh0.le
      (by simpa [show 2 * a - a = a by ring] using
        natFloor_cubeGrid_mul_le hh0 (by linarith : 0 ≤ 2 * a - a)) j
  let f : (Fin M → Bool) → EuclideanSpace ℝ (Fin d) → ℝ := binaryBumpCombo L β h z
  have hf_ball : ∀ b, f b ∈ holderBall d L β := fun b ↦
    ⟨L / 2, L / 2, by positivity, by positivity, by linarith,
      fun x ↦ binaryBumpCombo_abs_le hL.le hh0 hh1 hβ0 hz_sep b x,
      fun x y ↦ binaryBumpCombo_holder_diff_le hL.le hβ0 hβ1 hh0 hz_sep b x y⟩
  have hf_meas : ∀ b, Measurable (f b) := fun b ↦ binaryBumpCombo_measurable L β h z b
  let P := symProdParetoMeasure d αP σ
  let Q := symProdParetoMeasure d αQ σ
  have _hP_prob : IsProbabilityMeasure P := isProbabilityMeasure_symProdParetoMeasure hαP hσ
  have _hQ_prob : IsProbabilityMeasure Q := isProbabilityMeasure_symProdParetoMeasure hαQ hσ
  have hf_int_meas : ∀ α0 : ℝ, 0 < α0 → ∀ b b' : Fin M → Bool,
      Integrable (fun x ↦ (f b x - f b' x) ^ 2) (symProdParetoMeasure d α0 σ) :=
    fun α0 hα0 b b' ↦ by
      have _hp := isProbabilityMeasure_symProdParetoMeasure (d := d) hα0 hσ
      refine Integrable.of_bound (((hf_meas b).sub (hf_meas b')).pow_const 2).aestronglyMeasurable
        ((2 * L) ^ 2) (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      have hdiff := abs_sub_le_two_mul_of_mem_holderBall' (hf_ball b) (hf_ball b') x x
      exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2
  have hf_zero_outside : ∀ b b' : Fin M → Bool, ∀ x : EuclideanSpace ℝ (Fin d),
      (¬ ∀ i, x i ∈ Set.Icc a (2 * a)) → (f b x - f b' x) ^ 2 = 0 := fun b b' x hx ↦ by
    have hnot : ∀ j : Fin M, x ∉ Metric.ball (z j) h := fun j hmem ↦
      hx (hz_box j (Metric.ball_subset_closedBall hmem))
    dsimp [f]
    rw [binaryBumpCombo_eq_zero_of_forall_notMem_ball hh0 b hnot,
      binaryBumpCombo_eq_zero_of_forall_notMem_ball hh0 b' hnot]
    ring
  have hpareto_cmp : ∀ α0 : ℝ, 0 < α0 → ∀ b b' : Fin M → Bool,
      ((α0 / (2 * σ)) ^ d * (1 + 2 * a / σ) ^ (-((d : ℝ) * (α0 + 1)))) *
          (∫ x, (f b x - f b' x) ^ 2 ∂volume) ≤
        ∫ x, (f b x - f b' x) ^ 2 ∂(symProdParetoMeasure d α0 σ) ∧
      ∫ x, (f b x - f b' x) ^ 2 ∂(symProdParetoMeasure d α0 σ) ≤
        ((α0 / (2 * σ)) ^ d * (1 + a / σ) ^ (-((d : ℝ) * (α0 + 1)))) *
          (∫ x, (f b x - f b' x) ^ 2 ∂volume) := by
    intro α0 hα0 b b'
    let dLo := (α0 / (2 * σ)) ^ d * (1 + 2 * a / σ) ^ (-((d : ℝ) * (α0 + 1)))
    let dHi := (α0 / (2 * σ)) ^ d * (1 + a / σ) ^ (-((d : ℝ) * (α0 + 1)))
    have hdLo_nn : 0 ≤ dLo := by positivity
    have hdHi_nn : 0 ≤ dHi := by positivity
    have _hp := isProbabilityMeasure_symProdParetoMeasure (d := d) hα0 hσ
    have hintP := hf_int_meas α0 hα0 b b'
    have hintV := integrable_binaryBumpCombo_sub_sq (L := L) (β := β) hh0 hz_sep b b'
    have hdens_meas : Measurable fun x : EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (symProdParetoDensity d α0 σ x) := by
      refine ENNReal.measurable_ofReal.comp (measurable_const.mul
        (Finset.measurable_prod Finset.univ fun i _ ↦ ?_))
      have hi : Measurable fun x : EuclideanSpace ℝ (Fin d) ↦ x i :=
        (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).measurable
      exact (measurable_const.add ((continuous_abs.measurable.comp hi).div_const σ)).pow_const _
    have hsq_meas : Measurable fun x ↦ ENNReal.ofReal ((f b x - f b' x) ^ 2) :=
      (((hf_meas b).sub (hf_meas b')).pow_const 2).ennreal_ofReal
    have hl_eq : ∫⁻ x, ENNReal.ofReal ((f b x - f b' x) ^ 2) ∂(symProdParetoMeasure d α0 σ) =
        ∫⁻ x, ENNReal.ofReal (symProdParetoDensity d α0 σ x) *
          ENNReal.ofReal ((f b x - f b' x) ^ 2) ∂volume := by
      rw [symProdParetoMeasure_def]
      exact lintegral_withDensity_eq_lintegral_mul volume hdens_meas hsq_meas
    have hl_lo : ENNReal.ofReal dLo * ∫⁻ x, ENNReal.ofReal ((f b x - f b' x) ^ 2) ∂volume ≤
        ∫⁻ x, ENNReal.ofReal ((f b x - f b' x) ^ 2) ∂(symProdParetoMeasure d α0 σ) := by
      rw [hl_eq, ← lintegral_const_mul _ hsq_meas]; refine lintegral_mono fun x ↦ ?_
      by_cases hx : ∀ i, x i ∈ Set.Icc a (2 * a)
      · exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_symProdParetoDensity_of_abs_le hα0 hσ
          (by positivity) fun i ↦ by
            rw [abs_of_nonneg (ha_pos.le.trans (hx i).1)]; exact (hx i).2)) _
      · rw [hf_zero_outside b b' x hx, ENNReal.ofReal_zero, mul_zero, mul_zero]
    have hl_hi : ∫⁻ x, ENNReal.ofReal ((f b x - f b' x) ^ 2) ∂(symProdParetoMeasure d α0 σ) ≤
        ENNReal.ofReal dHi * ∫⁻ x, ENNReal.ofReal ((f b x - f b' x) ^ 2) ∂volume := by
      rw [hl_eq, ← lintegral_const_mul _ hsq_meas]; refine lintegral_mono fun x ↦ ?_
      by_cases hx : ∀ i, x i ∈ Set.Icc a (2 * a)
      · exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (symProdParetoDensity_le_of_le_abs hα0 hσ
          ha_pos.le fun i ↦ by rw [abs_of_nonneg (ha_pos.le.trans (hx i).1)]; exact (hx i).1)) _
      · rw [hf_zero_outside b b' x hx, ENNReal.ofReal_zero, mul_zero, mul_zero]
    rw [← ofReal_integral_eq_lintegral_ofReal hintP (Eventually.of_forall fun _ ↦ sq_nonneg _),
      ← ofReal_integral_eq_lintegral_ofReal hintV (Eventually.of_forall fun _ ↦ sq_nonneg _)]
      at hl_lo hl_hi
    rw [← ENNReal.ofReal_mul hdLo_nn] at hl_lo; rw [← ENNReal.ofReal_mul hdHi_nn] at hl_hi
    exact ⟨(ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ sq_nonneg _)).mp hl_lo,
      (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hdHi_nn
        (integral_nonneg fun _ ↦ sq_nonneg _))).mp hl_hi⟩
  let IΦ : ℝ := ∫ u, (unitBallBump d u) ^ 2 ∂volume
  have hIΦ : 0 < IΦ := integral_unitBallBump_sq_pos d
  let sepVal : ℝ := sepConst d L αQ * (a / σ) ^ (-((d : ℝ) * αQ)) * h ^ (2 * β)
  let δ : ℝ := Real.sqrt (2 * sepVal)
  have hsepVal_pos : 0 < sepVal := mul_pos (mul_pos (sepConst_pos hL hαQ) (by positivity))
    (by positivity)
  have hδ_nn : 0 ≤ δ := Real.sqrt_nonneg _
  have h4δ : 4 * δ ^ 2 = 8 * sepVal := by dsimp [δ]; rw [Real.sq_sqrt (by positivity)]; ring
  have hsep_Q : ∀ b ∈ B, ∀ b' ∈ B, b ≠ b' → 4 * δ ^ 2 ≤ ∫ x, (f b x - f b' x) ^ 2 ∂Q := by
    intro b hb b' hb' hne
    have h1 := (hpareto_cmp αQ hαQ b b').1
    rw [integral_binaryBumpCombo_sub_sq hh0 hz_sep b b'] at h1
    have hham : (M : ℝ) / 8 ≤ (hammingDist b b' : ℝ) := hBham b hb b' hb' hne
    have h3 : (1 + 2 * a / σ) ^ (-((d : ℝ) * (αQ + 1))) ≥
        (3 : ℝ) ^ (-((d : ℝ) * (αQ + 1))) * (a / σ) ^ (-((d : ℝ) * (αQ + 1))) := by
      have hle : 1 + 2 * a / σ ≤ 3 * (a / σ) := by
        have : 1 ≤ a / σ := (one_le_div hσ).mpr ha; rw [mul_div_assoc]; linarith
      calc (3 : ℝ) ^ (-((d : ℝ) * (αQ + 1))) * (a / σ) ^ (-((d : ℝ) * (αQ + 1)))
          = (3 * (a / σ)) ^ (-((d : ℝ) * (αQ + 1))) :=
            (Real.mul_rpow zero_le_three (by positivity)).symm
        _ ≤ (1 + 2 * a / σ) ^ (-((d : ℝ) * (αQ + 1))) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hle (neg_nonpos.mpr (by positivity))
    have hpow_alg :
        (αQ / (2 * σ)) ^ d * ((3 : ℝ) ^ (-((d : ℝ) * (αQ + 1))) *
            (a / σ) ^ (-((d : ℝ) * (αQ + 1)))) * ((a / (4 * h)) ^ d / 8) *
            ((L / 2) ^ 2 * h ^ (2 * β + (d : ℝ)) * IΦ) = 8 * sepVal := by
      have h_split : (αQ / (2 * σ)) ^ d * (a / (4 * h)) ^ d =
          (αQ / 8) ^ d * (a / σ) ^ d * h ^ (-(d : ℝ)) := by
        rw [Real.rpow_neg hh0.le, Real.rpow_natCast, div_pow, div_pow, div_pow, div_pow,
          ← inv_pow, mul_pow, mul_pow, show (8 : ℝ) ^ d = (2 : ℝ) ^ d * (4 : ℝ) ^ d by
            rw [← mul_pow]; norm_num]
        field_simp [hσ.ne', hh0.ne']
        rw [one_div, show h ^ d * (h⁻¹) ^ d = 1 by rw [← mul_pow, mul_inv_cancel₀ hh0.ne', one_pow]]
      dsimp [sepVal, sepConst]
      calc _ = (1 / 8) * ((αQ / (2 * σ)) ^ d * (a / (4 * h)) ^ d) *
              (3 : ℝ) ^ (-((d : ℝ) * (αQ + 1))) * (a / σ) ^ (-((d : ℝ) * (αQ + 1))) *
              ((L / 2) ^ 2 * h ^ (2 * β + (d : ℝ)) * IΦ) := by ring
        _ = (1 / 8) * (αQ / 8) ^ d * (3 : ℝ) ^ (-((d : ℝ) * (αQ + 1))) * (L / 2) ^ 2 * IΦ *
              ((a / σ) ^ (-((d : ℝ) * (αQ + 1))) * (a / σ) ^ d) *
              (h ^ (-(d : ℝ)) * h ^ (2 * β + (d : ℝ))) := by rw [h_split]; ring
        _ = _ := by
            rw [← Real.rpow_natCast (a / σ) d, ← Real.rpow_add (by positivity),
              ← Real.rpow_add hh0, show -((d : ℝ) * (αQ + 1)) + d = -((d : ℝ) * αQ) by ring,
              show -(d : ℝ) + (2 * β + d) = 2 * β by ring]
            dsimp [IΦ]; ring
    calc 4 * δ ^ 2 = 8 * sepVal := h4δ
      _ = (αQ / (2 * σ)) ^ d * ((3 : ℝ) ^ (-((d : ℝ) * (αQ + 1))) *
              (a / σ) ^ (-((d : ℝ) * (αQ + 1)))) * ((a / (4 * h)) ^ d / 8) *
            ((L / 2) ^ 2 * h ^ (2 * β + (d : ℝ)) * IΦ) := hpow_alg.symm
      _ ≤ (αQ / (2 * σ)) ^ d * (1 + 2 * a / σ) ^ (-((d : ℝ) * (αQ + 1))) * ((M : ℝ) / 8) *
            ((L / 2) ^ 2 * h ^ (2 * β + (d : ℝ)) * IΦ) := by gcongr
      _ ≤ ((αQ / (2 * σ)) ^ d * (1 + 2 * a / σ) ^ (-((d : ℝ) * (αQ + 1)))) *
            ((hammingDist b b' : ℝ) * ((L / 2) ^ 2 * h ^ (2 * β + (d : ℝ)) * IΦ)) := by
          rw [mul_assoc ((αQ / (2 * σ)) ^ d * _)]; gcongr
      _ ≤ ∫ x, (f b x - f b' x) ^ 2 ∂Q := h1
  let dP := (αP / (2 * σ)) ^ d * (1 + a / σ) ^ (-((d : ℝ) * (αP + 1)))
  let dQ := (αQ / (2 * σ)) ^ d * (1 + a / σ) ^ (-((d : ℝ) * (αQ + 1)))
  let βkl : ℝ :=
    ((n : ℝ) * dP + (m : ℝ) * dQ) * (M : ℝ) * ((L / 2) ^ 2 * h ^ (2 * β + (d : ℝ)) * IΦ) /
      (2 * v)
  have hv' : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hβkl_nn : 0 ≤ βkl := by positivity
  have hkl_bd : ∀ b ∈ B, ∀ b' ∈ B, b ≠ b' →
      klDiv (twoSampleRegressionLaw d n m P Q (gaussianReal 0 v) (f b))
        (twoSampleRegressionLaw d n m P Q (gaussianReal 0 v) (f b')) ≤ ENNReal.ofReal βkl :=
    fun b _ b' _ _ ↦ by
      rw [klDiv_twoSampleRegressionLaw_gaussian P Q hv (hf_meas b) (hf_meas b')
        (hf_int_meas αP hαP b b') (hf_int_meas αQ hαQ b b')]
      refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ (by positivity))
      have hP1 := (hpareto_cmp αP hαP b b').2; have hQ1 := (hpareto_cmp αQ hαQ b b').2
      rw [integral_binaryBumpCombo_sub_sq hh0 hz_sep b b'] at hP1 hQ1
      have hV_le : (hammingDist b b' : ℝ) * ((L / 2) ^ 2 * h ^ (2 * β + (d : ℝ)) * IΦ) ≤
          (M : ℝ) * ((L / 2) ^ 2 * h ^ (2 * β + (d : ℝ)) * IΦ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast
          (hammingDist_le_card_fintype (x := b) (y := b')).trans_eq (Fintype.card_fin M))
          (by positivity)
      calc (n : ℝ) * ∫ x, (f b x - f b' x) ^ 2 ∂P + (m : ℝ) * ∫ x, (f b x - f b' x) ^ 2 ∂Q
          ≤ (n : ℝ) * (dP * ((M : ℝ) * ((L / 2) ^ 2 * h ^ (2 * β + (d : ℝ)) * IΦ))) +
              (m : ℝ) * (dQ * ((M : ℝ) * ((L / 2) ^ 2 * h ^ (2 * β + (d : ℝ)) * IΦ))) :=
            add_le_add (mul_le_mul_of_nonneg_left (hP1.trans (mul_le_mul_of_nonneg_left hV_le
              (by positivity))) (Nat.cast_nonneg n))
              (mul_le_mul_of_nonneg_left (hQ1.trans (mul_le_mul_of_nonneg_left hV_le
                (by positivity))) (Nat.cast_nonneg m))
        _ = _ := by ring
  obtain ⟨b, _, hb_risk⟩ := l2_fano_risk_ge P Q hB2 f (fun b _ ↦ hf_meas b) hδ_nn hβkl_nn
    hsep_Q (fun b _ b' _ ↦ hf_int_meas αQ hαQ b b') hkl_bd est hest
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) hM8)
  have hlogB_pos : 0 < Real.log B.card := Real.log_pos (by exact_mod_cast (by omega : 1 < B.card))
  have hlog2_div : Real.log 2 / Real.log B.card ≤ 1 / 4 := by
    calc Real.log 2 / Real.log B.card
        ≤ Real.log 2 / ((M : ℝ) / 8 * Real.log 2) :=
          div_le_div_of_nonneg_left hlog2.le (by positivity) hBlog
      _ = 8 / (M : ℝ) := by field_simp [hlog2.ne']
      _ ≤ 8 / 32 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast hM32)
      _ = 1 / 4 := by norm_num
  have hkl_div : βkl / Real.log B.card ≤ 1 / 4 := by
    have hd_le : ∀ α0 : ℝ, 0 < α0 →
        (α0 / (2 * σ)) ^ d * (1 + a / σ) ^ (-((d : ℝ) * (α0 + 1))) ≤
          (α0 / 2) ^ d * σ ^ (-(d : ℝ)) * (a / σ) ^ (-((d : ℝ) * (α0 + 1))) := fun α0 hα0 ↦ by
      have hr : (1 + a / σ) ^ (-((d : ℝ) * (α0 + 1))) ≤ (a / σ) ^ (-((d : ℝ) * (α0 + 1))) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (neg_nonpos.mpr (by positivity))
      have hsplit : (α0 / (2 * σ)) ^ d = (α0 / 2) ^ d * σ ^ (-(d : ℝ)) := by
        rw [Real.rpow_neg hσ.le, Real.rpow_natCast, div_pow, div_pow, mul_pow, ← inv_pow]; ring
      rw [hsplit, mul_assoc]
      exact (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hr (Real.rpow_nonneg hσ.le (-(d : ℝ))))
        (pow_nonneg (div_nonneg hα0.le zero_le_two) d)).trans_eq (mul_assoc _ _ _).symm
    have hsum_le : (n : ℝ) * dP + (m : ℝ) * dQ ≤
        2 * max ((αP / 2) ^ d) ((αQ / 2) ^ d) * σ ^ (-(d : ℝ)) *
          max ((n : ℝ) * (a / σ) ^ (-((d : ℝ) * (αP + 1))))
            ((m : ℝ) * (a / σ) ^ (-((d : ℝ) * (αQ + 1)))) := by
      have h1 : (n : ℝ) * dP ≤ max ((αP / 2) ^ d) ((αQ / 2) ^ d) * σ ^ (-(d : ℝ)) *
          max ((n : ℝ) * (a / σ) ^ (-((d : ℝ) * (αP + 1))))
            ((m : ℝ) * (a / σ) ^ (-((d : ℝ) * (αQ + 1)))) :=
        (mul_le_mul_of_nonneg_left (hd_le αP hαP) (Nat.cast_nonneg n)).trans_eq (by ring) |>.trans
          (mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
            (le_max_left _ _) (by positivity) (by positivity))
      have h2 : (m : ℝ) * dQ ≤ max ((αP / 2) ^ d) ((αQ / 2) ^ d) * σ ^ (-(d : ℝ)) *
          max ((n : ℝ) * (a / σ) ^ (-((d : ℝ) * (αP + 1))))
            ((m : ℝ) * (a / σ) ^ (-((d : ℝ) * (αQ + 1)))) :=
        (mul_le_mul_of_nonneg_left (hd_le αQ hαQ) (Nat.cast_nonneg m)).trans_eq (by ring) |>.trans
          (mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
            (le_max_right _ _) (by positivity) (by positivity))
      linarith
    calc βkl / Real.log B.card
        ≤ βkl / ((M : ℝ) / 8 * Real.log 2) :=
          div_le_div_of_nonneg_left hβkl_nn (by positivity) hBlog
      _ = (8 * (L / 2) ^ 2 * IΦ / (Real.log 2 * (2 * v))) * h ^ (2 * β + (d : ℝ)) *
            ((n : ℝ) * dP + (m : ℝ) * dQ) := by
          dsimp [βkl]; field_simp [hM_pos.ne', hlog2.ne', hv'.ne']
      _ ≤ klConst d L αP αQ v * σ ^ (-(d : ℝ)) * h ^ (2 * β + d) *
            max ((n : ℝ) * (a / σ) ^ (-((d : ℝ) * (αP + 1))))
              ((m : ℝ) * (a / σ) ^ (-((d : ℝ) * (αQ + 1)))) := by
          have := mul_le_mul_of_nonneg_left hsum_le (by positivity :
            0 ≤ (8 * (L / 2) ^ 2 * IΦ / (Real.log 2 * (2 * v))) * h ^ (2 * β + (d : ℝ)))
          exact this.trans_eq (by dsimp [klConst, IΦ]; ring)
      _ ≤ 1 / 4 := hkl
  have h14 : 1 / 2 ≤ 1 - (βkl + Real.log 2) / Real.log B.card := by rw [add_div]; linarith
  have hsep_le : sepVal ≤ δ ^ 2 * (1 - (βkl + Real.log 2) / Real.log B.card) := by
    have hδsq : δ ^ 2 = 2 * sepVal := by dsimp [δ]; exact Real.sq_sqrt (by positivity)
    calc sepVal = (2 * sepVal) * (1 / 2) := by ring
      _ ≤ (2 * sepVal) * (1 - (βkl + Real.log 2) / Real.log B.card) :=
          mul_le_mul_of_nonneg_left h14 (by positivity)
      _ = δ ^ 2 * (1 - (βkl + Real.log 2) / Real.log B.card) := by rw [← hδsq]
  exact ⟨f b, hf_ball b, (ENNReal.ofReal_le_ofReal hsep_le).trans hb_risk⟩

end ParetoFano

/-! ### 4. Regime-by-regime Pareto constructions -/

section RegimeConstructions

private lemma fixedIndices_pareto_step {d n m : ℕ} (hd : 1 ≤ d)
    {L β αP αQ γ s σ h : ℝ} (hL : 0 < L) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hαP : 0 < αP) (hαQ : 0 < αQ) (hσ : 0 < σ)
    (hαP_eq : αQ / (αP + 1) = γ) (hαQ_eq : αQ / (αQ + 1) = s)
    (hh0 : 0 < h) (hh1 : h ≤ 1) {v : ℝ≥0} (hv : v ≠ 0)
    (est : ((Fin n → EuclideanSpace ℝ (Fin d) × ℝ) ×
        (Fin m → EuclideanSpace ℝ (Fin d) × ℝ)) → EuclideanSpace ℝ (Fin d) → ℝ)
    (hest : Measurable (Function.uncurry est)) :
    let μ := max (1 : ℝ) (64 / σ)
    let Ctilde := 4 * klConst d L αP αQ v * σ ^ (-(d : ℝ))
    let Cmax := μ ^ ((d : ℝ) * αQ) * max 1 (max (Ctilde ^ γ) (Ctilde ^ s))
    ∃ f ∈ holderBall d L β,
      ENNReal.ofReal (sepConst d L αQ * Cmax⁻¹ *
          (max (1 : ℝ) (max (((n : ℝ) * h ^ (2 * β + d)) ^ γ)
            (((m : ℝ) * h ^ (2 * β + d)) ^ s)))⁻¹ * h ^ (2 * β)) ≤
        ∫⁻ ω, (∫⁻ x, ENNReal.ofReal ((est ω x - f x) ^ 2) ∂(symProdParetoMeasure d αQ σ))
          ∂(twoSampleRegressionLaw d n m (symProdParetoMeasure d αP σ)
            (symProdParetoMeasure d αQ σ) (gaussianReal 0 v) f) := by
  intro μ Ctilde Cmax
  have hμ1 : 1 ≤ μ := le_max_left _ _
  have hσμ64 : 64 ≤ σ * μ := by
    calc (64 : ℝ) = σ * (64 / σ) := by field_simp [hσ.ne']
      _ ≤ σ * μ := mul_le_mul_of_nonneg_left (le_max_right _ _) hσ.le
  have hCtilde_pos : 0 < Ctilde := by
    have hkl := klConst_pos (d := d) hL hαP hv (αQ := αQ)
    dsimp [Ctilde]; positivity
  let p : ℝ := (d : ℝ) * (αP + 1)
  let q : ℝ := (d : ℝ) * (αQ + 1)
  have hp_pos : 0 < p := mul_pos (Nat.cast_pos.mpr hd) (by linarith)
  have hq_pos : 0 < q := mul_pos (Nat.cast_pos.mpr hd) (by linarith)
  let tP : ℝ := (Ctilde * n * h ^ (2 * β + d)) ^ (1 / p)
  let tQ : ℝ := (Ctilde * m * h ^ (2 * β + d)) ^ (1 / q)
  let T : ℝ := max 1 (max tP tQ)
  let a : ℝ := σ * μ * T
  have hT1 : 1 ≤ T := le_max_left _ _
  have ha_ge_σ : σ ≤ a := by
    calc σ = σ * 1 * 1 := by ring
      _ ≤ σ * μ * T := mul_le_mul (mul_le_mul_of_nonneg_left hμ1 hσ.le) hT1 zero_le_one
          (mul_nonneg hσ.le (le_trans zero_le_one hμ1))
  have ha_ge_64h : 64 * h ≤ a := by
    calc 64 * h ≤ 64 := by linarith
      _ ≤ σ * μ := hσμ64
      _ ≤ σ * μ * T := le_mul_of_one_le_right (by positivity) hT1
  have hM : 32 ≤ (Nat.floor (a / (2 * h))) ^ d := by
    have hfl : 32 ≤ Nat.floor (a / (2 * h)) :=
      (Nat.le_floor_iff (div_nonneg (lt_of_lt_of_le hσ ha_ge_σ).le (by positivity))).mpr
        (by exact_mod_cast (le_div_iff₀ (by positivity)).mpr (by linarith))
    exact le_trans (by norm_num) (le_trans (Nat.pow_le_pow_right (by norm_num) hd)
      (Nat.pow_le_pow_left hfl d))
  have ha_div_eq : a / σ = μ * T := by dsimp [a]; field_simp [hσ.ne']
  have hkl : klConst d L αP αQ v * σ ^ (-(d : ℝ)) * h ^ (2 * β + d) *
      max ((n : ℝ) * (a / σ) ^ (-((d : ℝ) * (αP + 1))))
        ((m : ℝ) * (a / σ) ^ (-((d : ℝ) * (αQ + 1)))) ≤ 1 / 4 := by
    have ha_div_pos : 0 < a / σ := by rw [ha_div_eq]; positivity
    have hbd : ∀ {k : ℝ} {e : ℝ} (hk : 0 ≤ k) (he : 0 < e),
        (Ctilde * k * h ^ (2 * β + d)) ^ (1 / e) ≤ a / σ →
        klConst d L αP αQ v * σ ^ (-(d : ℝ)) * h ^ (2 * β + d) * (k * (a / σ) ^ (-e)) ≤ 1 / 4 :=
      fun {k e} hk he hle ↦ by
        have hpow : Ctilde * k * h ^ (2 * β + d) ≤ (a / σ) ^ e := by
          calc Ctilde * k * h ^ (2 * β + d)
              = ((Ctilde * k * h ^ (2 * β + d)) ^ (1 / e)) ^ e := by
                rw [← Real.rpow_mul (by positivity), one_div, inv_mul_cancel₀ he.ne',
                  Real.rpow_one]
            _ ≤ (a / σ) ^ e := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hle he.le
        have hmul := mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg ha_div_pos.le (-e))
        rw [← Real.rpow_add ha_div_pos, add_neg_cancel, Real.rpow_zero] at hmul
        dsimp [Ctilde] at hmul ⊢; linarith
    have htP_le : tP ≤ a / σ := by
      rw [ha_div_eq]; exact le_mul_of_one_le_left (by positivity) hμ1 |>.trans'
        ((le_max_left _ _).trans (le_max_right _ _))
    have htQ_le : tQ ≤ a / σ := by
      rw [ha_div_eq]; exact le_mul_of_one_le_left (by positivity) hμ1 |>.trans'
        ((le_max_right _ _).trans (le_max_right _ _))
    have hkl_pos := klConst_pos (d := d) hL hαP hv (αQ := αQ)
    rw [mul_max_of_nonneg _ _ (by positivity)]
    exact max_le (hbd (Nat.cast_nonneg n) hp_pos htP_le) (hbd (Nat.cast_nonneg m) hq_pos htQ_le)
  obtain ⟨f, hf_ball, hf_risk⟩ := symProdPareto_fano_risk_ge hd hL hβ0 hβ1 hαP hαQ hσ
    ha_ge_σ hh0 hh1 hv hM hkl est hest
  refine ⟨f, hf_ball, le_trans (ENNReal.ofReal_le_ofReal ?_) hf_risk⟩
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1p_exp : (1 / p) * ((d : ℝ) * αQ) = γ := by dsimp [p]; rw [← hαP_eq]; field_simp [hd_ne]
  have h1q_exp : (1 / q) * ((d : ℝ) * αQ) = s := by dsimp [q]; rw [← hαQ_eq]; field_simp [hd_ne]
  let W : ℝ := max (1 : ℝ) (max (((n : ℝ) * h ^ (2 * β + d)) ^ γ)
    (((m : ℝ) * h ^ (2 * β + d)) ^ s))
  have hT_pow : T ^ ((d : ℝ) * αQ) ≤ max 1 (max (Ctilde ^ γ) (Ctilde ^ s)) * W := by
    have htP_pow : tP ^ ((d : ℝ) * αQ) = Ctilde ^ γ * ((n : ℝ) * h ^ (2 * β + d)) ^ γ := by
      dsimp [tP]; rw [← Real.rpow_mul (by positivity), h1p_exp, mul_assoc,
        Real.mul_rpow hCtilde_pos.le (by positivity)]
    have htQ_pow : tQ ^ ((d : ℝ) * αQ) = Ctilde ^ s * ((m : ℝ) * h ^ (2 * β + d)) ^ s := by
      dsimp [tQ]; rw [← Real.rpow_mul (by positivity), h1q_exp, mul_assoc,
        Real.mul_rpow hCtilde_pos.le (by positivity)]
    have hT_max : T = 1 ∨ T = tP ∨ T = tQ := by
      dsimp [T]
      rcases max_cases (1 : ℝ) (max tP tQ) with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact Or.inl h1
      · rcases max_cases tP tQ with ⟨h2, _⟩ | ⟨h2, _⟩
        · exact Or.inr (Or.inl (h1.trans h2))
        · exact Or.inr (Or.inr (h1.trans h2))
    rcases hT_max with h1 | h1 | h1
    · rw [h1, Real.one_rpow]
      exact le_trans (by norm_num) (mul_le_mul (le_max_left _ _) (le_max_left _ _)
        zero_le_one (by positivity))
    · rw [h1, htP_pow]
      exact mul_le_mul ((le_max_left _ _).trans (le_max_right _ _))
        ((le_max_left _ _).trans (le_max_right _ _)) (by positivity) (by positivity)
    · rw [h1, htQ_pow]
      exact mul_le_mul ((le_max_right _ _).trans (le_max_right _ _))
        ((le_max_right _ _).trans (le_max_right _ _)) (by positivity) (by positivity)
  have ha_pow : (a / σ) ^ ((d : ℝ) * αQ) ≤ Cmax * W := by
    rw [ha_div_eq, Real.mul_rpow (by positivity) (by positivity)]
    exact (mul_le_mul_of_nonneg_left hT_pow (by positivity)).trans_eq (by dsimp [Cmax]; ring)
  have hinv_le : Cmax⁻¹ * W⁻¹ ≤ (a / σ) ^ (-((d : ℝ) * αQ)) := by
    have hW_pos : 0 < W := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hCmax_pos : 0 < Cmax := by dsimp [Cmax]; positivity
    rw [Real.rpow_neg (by rw [ha_div_eq]; positivity), ← mul_inv]
    exact inv_anti₀ (by positivity) ha_pow
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv_le
    (sepConst_pos (d := d) hL hαQ).le) (by positivity)).trans_eq' (by ring)

private lemma fixedIndices_witness {d : ℕ} (hd : 1 ≤ d)
    {L D θ β γ s : ℝ} (hL : 0 < L) (hD : 0 < D)
    (hθ : max (volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1))
        (volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ < θ)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hγ : 0 < γ) (hs0 : 0 < s) (hs1 : s < 1)
    (hγs : γ < s / (1 - s)) {v : ℝ≥0} (hv : v ≠ 0) :
    ∃ (C₀ : ℝ) (P Q : Measure (EuclideanSpace ℝ (Fin d))),
      0 < C₀ ∧ InLocalMassClass D θ P ∧ InLocalMassClass D θ Q ∧
      integrabilityIndex P Q = ENNReal.ofReal γ ∧
      integrabilityIndex Q Q = ENNReal.ofReal s ∧
      ∀ n m : ℕ, 1 < max n m →
        ∀ est : ((Fin n → EuclideanSpace ℝ (Fin d) × ℝ) ×
            (Fin m → EuclideanSpace ℝ (Fin d) × ℝ)) → EuclideanSpace ℝ (Fin d) → ℝ,
          Measurable (Function.uncurry est) →
          ∃ f ∈ holderBall d L β,
            ENNReal.ofReal (C₀ * lowerRate d β γ s n m) ≤
              ∫⁻ ω, (∫⁻ x, ENNReal.ofReal ((est ω x - f x) ^ 2) ∂Q)
                ∂(twoSampleRegressionLaw d n m P Q (gaussianReal 0 v) f) := by
  let αQ : ℝ := s / (1 - s)
  let αP : ℝ := αQ / γ - 1
  have h1s : 0 < 1 - s := sub_pos.mpr hs1
  have hαQ : 0 < αQ := div_pos hs0 h1s
  have hαP : 0 < αP := sub_pos.mpr ((one_lt_div hγ).mpr hγs)
  have hαP_eq : αQ / (αP + 1) = γ := by dsimp [αP]; field_simp [hγ.ne', hαQ.ne']; ring
  have hαQ_eq : αQ / (αQ + 1) = s := by dsimp [αQ]; field_simp [h1s.ne']; ring
  obtain ⟨σ, hσ, hP_loc, hQ_loc, _⟩ :=
    exists_symProdPareto_inLocalMassClass_and_boundedIndicesClass hd hD hθ hαP hαQ
  let P := symProdParetoMeasure d αP σ
  let Q := symProdParetoMeasure d αQ σ
  have hidx_PQ : integrabilityIndex P Q = ENNReal.ofReal γ := by
    rw [← hαP_eq]; exact integrabilityIndex_symProdParetoMeasure hd hαP hαQ hσ hσ
  have hidx_QQ : integrabilityIndex Q Q = ENNReal.ofReal s := by
    rw [← hαQ_eq]; exact integrabilityIndex_symProdParetoMeasure hd hαQ hαQ hσ hσ
  let μ := max (1 : ℝ) (64 / σ)
  let Ctilde := 4 * klConst d L αP αQ v * σ ^ (-(d : ℝ))
  let Cmax := μ ^ ((d : ℝ) * αQ) * max 1 (max (Ctilde ^ γ) (Ctilde ^ s))
  let Cbase := sepConst d L αQ * Cmax⁻¹
  have hCtilde_pos : 0 < Ctilde := by
    have := klConst_pos (d := d) hL hαP hv (αQ := αQ); dsimp [Ctilde]; positivity
  have hCmax_pos : 0 < Cmax := by dsimp [Cmax]; positivity
  have hCbase_pos : 0 < Cbase := mul_pos (sepConst_pos hL hαQ) (inv_pos.mpr hCmax_pos)
  refine ⟨Cbase, P, Q, hCbase_pos, hP_loc, hQ_loc, hidx_PQ, hidx_QQ, fun n m hnm est hest ↦ ?_⟩
  let rBeta := smoothnessRate d β
  have hrBeta : 0 < rBeta := smoothnessRate_pos hβ0
  have h2βd : 0 < 2 * β + (d : ℝ) := by positivity
  have hstep : ∀ {h : ℝ}, 0 < h → h ≤ 1 →
      lowerRate d β γ s n m ≤
        (max (1 : ℝ) (max (((n : ℝ) * h ^ (2 * β + d)) ^ γ)
          (((m : ℝ) * h ^ (2 * β + d)) ^ s)))⁻¹ * h ^ (2 * β) →
      ∃ f ∈ holderBall d L β,
        ENNReal.ofReal (Cbase * lowerRate d β γ s n m) ≤
          ∫⁻ ω, (∫⁻ x, ENNReal.ofReal ((est ω x - f x) ^ 2) ∂Q)
            ∂(twoSampleRegressionLaw d n m P Q (gaussianReal 0 v) f) := by
    intro h hh0 hh1 hrate_le
    obtain ⟨f, hf_ball, hf_risk⟩ := fixedIndices_pareto_step hd hL hβ0 hβ1 hαP hαQ hσ
      hαP_eq hαQ_eq hh0 hh1 hv est hest
    refine ⟨f, hf_ball, le_trans (ENNReal.ofReal_le_ofReal ?_) hf_risk⟩
    exact (mul_le_mul_of_nonneg_left hrate_le hCbase_pos.le).trans_eq (by dsimp [Cbase]; ring)
  have hcase2 : rBeta ≤ γ → rBeta ≤ s →
      (∃ f ∈ holderBall d L β,
        ENNReal.ofReal (Cbase * lowerRate d β γ s n m) ≤
          ∫⁻ ω, (∫⁻ x, ENNReal.ofReal ((est ω x - f x) ^ 2) ∂Q)
            ∂(twoSampleRegressionLaw d n m P Q (gaussianReal 0 v) f)) := by
    intro hγ_ge hs_ge
    let Mnm : ℝ := max (n : ℝ) (m : ℝ)
    have hMnm2 : 2 ≤ Mnm := by
      rcases le_max_iff.mp (show 2 ≤ max n m by omega) with hn2 | hm2
      · exact (by exact_mod_cast hn2 : (2 : ℝ) ≤ n).trans (le_max_left _ _)
      · exact (by exact_mod_cast hm2 : (2 : ℝ) ≤ m).trans (le_max_right _ _)
    let h : ℝ := Mnm ^ (-(1 / (2 * β + d)))
    have hh0 : 0 < h := Real.rpow_pos_of_pos (by linarith) _
    have hh1 : h ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith)
      (neg_nonpos.mpr (by positivity))
    refine hstep hh0 hh1 ?_
    have hhd : h ^ (2 * β + d) = Mnm⁻¹ := by
      dsimp [h]; rw [← Real.rpow_mul (by linarith),
        show -(1 / (2 * β + d)) * (2 * β + d) = -1 by field_simp [h2βd.ne'], Real.rpow_neg_one]
    have hn_le1 : (n : ℝ) * h ^ (2 * β + d) ≤ 1 := by
      rw [hhd]; exact (div_le_one (by linarith)).mpr (le_max_left _ _)
    have hm_le1 : (m : ℝ) * h ^ (2 * β + d) ≤ 1 := by
      rw [hhd]; exact (div_le_one (by linarith)).mpr (le_max_right _ _)
    have hmax1 : max (1 : ℝ) (max (((n : ℝ) * h ^ (2 * β + d)) ^ γ)
        (((m : ℝ) * h ^ (2 * β + d)) ^ s)) = 1 :=
      max_eq_left (max_le (Real.rpow_le_one (by positivity) hn_le1 hγ.le)
        (Real.rpow_le_one (by positivity) hm_le1 hs0.le))
    rw [hmax1, inv_one, one_mul]
    have hnot : ¬ isAccelRegime rBeta γ s n m := fun hacc ↦ by
      linarith [mul_nonneg (sub_nonneg.mpr hγ_ge) (sub_nonneg.mpr hs_ge), hacc.2.2.1]
    rw [lowerRate_def]; dsimp only
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), min_eq_right hγ_ge, min_eq_right hs_ge]
    have hh2β : h ^ (2 * β) = Mnm ^ (-rBeta) := by
      dsimp [h, rBeta]; rw [smoothnessRate_def, ← Real.rpow_mul (by linarith)]; congr 1; ring
    rw [hh2β, Real.rpow_neg (by linarith)]
    have hmax_eq : max ((n : ℝ) ^ rBeta) ((m : ℝ) ^ rBeta) = Mnm ^ rBeta := by
      rcases le_total (n : ℝ) (m : ℝ) with hle | hle
      · rw [max_eq_right (Real.rpow_le_rpow (Nat.cast_nonneg n) hle hrBeta.le),
          show Mnm = (m : ℝ) from max_eq_right hle]
      · rw [max_eq_left (Real.rpow_le_rpow (Nat.cast_nonneg m) hle hrBeta.le),
          show Mnm = (n : ℝ) from max_eq_left hle]
    rw [hmax_eq]
  have hordered : ∀ {n₁ m₁ : ℕ} {γ₁ s₁ : ℝ}, 0 < γ₁ → 0 < s₁ → 1 < max n₁ m₁ →
      γ₁ < rBeta → rBeta < s₁ →
      ∃ h : ℝ, 0 < h ∧ h ≤ 1 ∧
        lowerRate d β γ₁ s₁ n₁ m₁ ≤
          (max (1 : ℝ) (max (((n₁ : ℝ) * h ^ (2 * β + d)) ^ γ₁)
            (((m₁ : ℝ) * h ^ (2 * β + d)) ^ s₁)))⁻¹ * h ^ (2 * β) := by
    intro n₁ m₁ γ₁ s₁ hγ₁ hs₁ hnm₁ hγ₁_lt hr_s₁
    rcases le_or_gt n₁ m₁ with hnm_le | hmn_lt
    · have hm2 : 2 ≤ m₁ := by omega
      let h : ℝ := (m₁ : ℝ) ^ (-(1 / (2 * β + d)))
      have hh0 : 0 < h := Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < m₁)) _
      have hh1 : h ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
        (by exact_mod_cast (by omega : 1 ≤ m₁)) (neg_nonpos.mpr (by positivity))
      refine ⟨h, hh0, hh1, ?_⟩
      have hm_pos : (0 : ℝ) < m₁ := by exact_mod_cast (by omega : 0 < m₁)
      have hhd : h ^ (2 * β + d) = (m₁ : ℝ)⁻¹ := by
        dsimp [h]; rw [← Real.rpow_mul hm_pos.le,
          show -(1 / (2 * β + d)) * (2 * β + d) = -1 by field_simp [h2βd.ne'], Real.rpow_neg_one]
      have hn_le1 : (n₁ : ℝ) * h ^ (2 * β + d) ≤ 1 := by
        rw [hhd]; exact (div_le_one hm_pos).mpr (by exact_mod_cast hnm_le)
      have hm_le1 : (m₁ : ℝ) * h ^ (2 * β + d) ≤ 1 := by rw [hhd, mul_inv_cancel₀ hm_pos.ne']
      have hmax1 : max (1 : ℝ) (max (((n₁ : ℝ) * h ^ (2 * β + d)) ^ γ₁)
          (((m₁ : ℝ) * h ^ (2 * β + d)) ^ s₁)) = 1 :=
        max_eq_left (max_le (Real.rpow_le_one (by positivity) hn_le1 hγ₁.le)
          (Real.rpow_le_one (by positivity) hm_le1 hs₁.le))
      rw [hmax1, inv_one, one_mul]
      have hh2β : h ^ (2 * β) = (m₁ : ℝ) ^ (-rBeta) := by
        dsimp [h, rBeta]; rw [smoothnessRate_def, ← Real.rpow_mul hm_pos.le]; congr 1; ring
      rw [hh2β, lowerRate_def]; dsimp only
      split_ifs with hacc
      · have hmn_eq : m₁ = n₁ := by
          rcases hacc.2.2.2 with ⟨_, hm_bd⟩ | ⟨_, hm_bd⟩
          · have hn_ge1 : (1 : ℝ) ≤ n₁ := by
              by_contra! hn0
              have h0 : n₁ = 0 := Nat.lt_one_iff.mp (by exact_mod_cast hn0)
              subst h0; rw [Nat.cast_zero, Real.zero_rpow (div_pos hγ₁ hs₁).ne'] at hm_bd; linarith
            have hn_pow : (n₁ : ℝ) ^ (γ₁ / s₁) ≤ (n₁ : ℝ) :=
              (Real.rpow_le_rpow_of_exponent_le hn_ge1
                ((div_lt_one hs₁).mpr (hγ₁_lt.trans hr_s₁)).le).trans_eq (Real.rpow_one _)
            exact Nat.le_antisymm (by exact_mod_cast (hm_bd.trans hn_pow : (m₁ : ℝ) ≤ n₁)) hnm_le
          · omega
        subst hmn_eq
        have hne : γ₁ - s₁ ≠ 0 := sub_ne_zero.mpr (hγ₁_lt.trans hr_s₁).ne
        rw [← Real.rpow_add hm_pos, show -γ₁ * ((rBeta - s₁) / (γ₁ - s₁)) +
          -s₁ * ((γ₁ - rBeta) / (γ₁ - s₁)) = -rBeta by field_simp [hne]; ring]
      · rw [min_eq_left hγ₁_lt.le, min_eq_right hr_s₁.le, Real.rpow_neg hm_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hm_pos _) (le_max_right _ _)
    · rcases le_or_gt ((m₁ : ℝ) ^ s₁) ((n₁ : ℝ) ^ γ₁) with hms_le | hms_gt
      · have hn2 : 2 ≤ n₁ := by omega
        refine ⟨1, zero_lt_one, le_rfl, ?_⟩
        rw [Real.one_rpow, Real.one_rpow, mul_one, mul_one, mul_one]
        have hn_ge1 : (1 : ℝ) ≤ n₁ := by exact_mod_cast (by omega : 1 ≤ n₁)
        have hn_pos : (0 : ℝ) < n₁ := by linarith
        have hmax_nγ : max (1 : ℝ) (max ((n₁ : ℝ) ^ γ₁) ((m₁ : ℝ) ^ s₁)) = (n₁ : ℝ) ^ γ₁ := by
          rw [max_eq_left hms_le, max_eq_right (Real.one_le_rpow hn_ge1 hγ₁.le)]
        rw [hmax_nγ, ← Real.rpow_neg hn_pos.le, lowerRate_def]; dsimp only
        split_ifs with hacc
        · have hms_eq : (m₁ : ℝ) ^ s₁ = (n₁ : ℝ) ^ γ₁ := by
            rcases hacc.2.2.2 with ⟨h1, _⟩ | ⟨h1, _⟩
            · omega
            · have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hn_pos.le _) h1 hs₁.le
              rw [← Real.rpow_mul hn_pos.le, div_mul_cancel₀ _ hs₁.ne'] at hpow
              exact le_antisymm hms_le hpow
          have hm_pos : (0 : ℝ) < m₁ := by
            by_contra! hm0
            have h0 : m₁ = 0 := by exact_mod_cast le_antisymm hm0 (Nat.cast_nonneg m₁)
            subst h0; rw [Nat.cast_zero, Real.zero_rpow hs₁.ne'] at hms_eq
            linarith [Real.rpow_pos_of_pos hn_pos γ₁]
          have hm_eq_rpow : (m₁ : ℝ) = (n₁ : ℝ) ^ (γ₁ / s₁) := by
            calc (m₁ : ℝ) = ((m₁ : ℝ) ^ s₁) ^ (1 / s₁) := by
                  rw [← Real.rpow_mul hm_pos.le, mul_one_div_cancel hs₁.ne', Real.rpow_one]
              _ = ((n₁ : ℝ) ^ γ₁) ^ (1 / s₁) := by rw [hms_eq]
              _ = (n₁ : ℝ) ^ (γ₁ / s₁) := by rw [← Real.rpow_mul hn_pos.le, mul_one_div]
          have hne : γ₁ - s₁ ≠ 0 := sub_ne_zero.mpr (hγ₁_lt.trans hr_s₁).ne
          rw [hm_eq_rpow, ← Real.rpow_mul hn_pos.le, ← Real.rpow_add hn_pos,
            show -γ₁ * ((rBeta - s₁) / (γ₁ - s₁)) +
              (γ₁ / s₁) * (-s₁ * ((γ₁ - rBeta) / (γ₁ - s₁))) = -γ₁ by
                field_simp [hne, hs₁.ne']; ring]
        · rw [min_eq_left hγ₁_lt.le, min_eq_right hr_s₁.le, Real.rpow_neg hn_pos.le]
          exact inv_anti₀ (Real.rpow_pos_of_pos hn_pos _) (le_max_left _ _)
      · have hm2 : 2 ≤ m₁ := by
          by_contra! hm1
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : m₁ ≤ 1) with rfl | rfl
          · rw [Nat.cast_zero, Real.zero_rpow hs₁.ne'] at hms_gt
            linarith [Real.rpow_nonneg (Nat.cast_nonneg n₁) γ₁]
          · rw [Nat.cast_one, Real.one_rpow] at hms_gt
            have hn2 : (2 : ℝ) ≤ n₁ := by exact_mod_cast (by omega : 2 ≤ n₁)
            linarith [Real.one_le_rpow (by linarith : (1 : ℝ) ≤ n₁) hγ₁.le]
        have hm_pos : (0 : ℝ) < m₁ := by exact_mod_cast (by omega : 0 < m₁)
        have hn_pos : (0 : ℝ) < n₁ := by exact_mod_cast (by omega : 0 < n₁)
        have hsγ : 0 < s₁ - γ₁ := sub_pos.mpr (hγ₁_lt.trans hr_s₁)
        let w : ℝ := (n₁ : ℝ) ^ γ₁ / (m₁ : ℝ) ^ s₁
        have hw_pos : 0 < w := div_pos (Real.rpow_pos_of_pos hn_pos _)
          (Real.rpow_pos_of_pos hm_pos _)
        let h : ℝ := w ^ (1 / ((s₁ - γ₁) * (2 * β + d)))
        have hh0 : 0 < h := Real.rpow_pos_of_pos hw_pos _
        have hh1 : h ≤ 1 := Real.rpow_le_one hw_pos.le
          ((div_lt_one (Real.rpow_pos_of_pos hm_pos _)).mpr hms_gt).le (by positivity)
        refine ⟨h, hh0, hh1, ?_⟩
        have hhd : h ^ (2 * β + d) = w ^ (1 / (s₁ - γ₁)) := by
          dsimp [h]; rw [← Real.rpow_mul hw_pos.le]; congr 1; field_simp [hsγ.ne', h2βd.ne']
        have hh2β : h ^ (2 * β) = w ^ (rBeta / (s₁ - γ₁)) := by
          dsimp [h, rBeta]
          rw [smoothnessRate_def, ← Real.rpow_mul hw_pos.le,
            show (1 / ((s₁ - γ₁) * (2 * β + d))) * (2 * β) =
              (2 * β / (2 * β + d)) / (s₁ - γ₁) by field_simp [hsγ.ne', h2βd.ne']]
        have hm_ge1 : 1 ≤ (m₁ : ℝ) * h ^ (2 * β + d) := by
          rw [hhd]
          have hbase : 1 ≤ (m₁ : ℝ) ^ (s₁ - γ₁) * w := by
            have hsplit : (m₁ : ℝ) ^ (s₁ - γ₁) * w = ((n₁ : ℝ) / (m₁ : ℝ)) ^ γ₁ := by
              dsimp [w]; rw [Real.rpow_sub hm_pos, Real.div_rpow hn_pos.le hm_pos.le]
              field_simp [(Real.rpow_pos_of_pos hm_pos s₁).ne',
                (Real.rpow_pos_of_pos hm_pos γ₁).ne']
            rw [hsplit]
            exact Real.one_le_rpow ((one_le_div hm_pos).mpr (by exact_mod_cast hmn_lt.le)) hγ₁.le
          have hpow := Real.one_rpow (1 / (s₁ - γ₁)) ▸
            Real.rpow_le_rpow zero_le_one hbase (one_div_pos.mpr hsγ).le
          rwa [Real.mul_rpow (Real.rpow_nonneg hm_pos.le _) hw_pos.le,
            ← Real.rpow_mul hm_pos.le, mul_one_div_cancel hsγ.ne', Real.rpow_one] at hpow
        have hn_pow_eq : ((n₁ : ℝ) * h ^ (2 * β + d)) ^ γ₁ =
            (n₁ : ℝ) ^ γ₁ * w ^ (γ₁ / (s₁ - γ₁)) := by
          rw [hhd, Real.mul_rpow hn_pos.le (Real.rpow_nonneg hw_pos.le _),
            ← Real.rpow_mul hw_pos.le, one_div_mul_eq_div]
        have hm_pow_eq : ((m₁ : ℝ) * h ^ (2 * β + d)) ^ s₁ =
            (n₁ : ℝ) ^ γ₁ * w ^ (γ₁ / (s₁ - γ₁)) := by
          rw [hhd, Real.mul_rpow hm_pos.le (Real.rpow_nonneg hw_pos.le _),
            ← Real.rpow_mul hw_pos.le, one_div_mul_eq_div,
            show s₁ / (s₁ - γ₁) = 1 + γ₁ / (s₁ - γ₁) by field_simp [hsγ.ne']; ring,
            Real.rpow_add hw_pos, Real.rpow_one, ← mul_assoc,
            show (m₁ : ℝ) ^ s₁ * w = (n₁ : ℝ) ^ γ₁ by
              dsimp [w]; field_simp [(Real.rpow_pos_of_pos hm_pos s₁).ne']]
        have hcommon_ge1 : 1 ≤ (n₁ : ℝ) ^ γ₁ * w ^ (γ₁ / (s₁ - γ₁)) := by
          rw [← hm_pow_eq]; exact Real.one_le_rpow hm_ge1 hs₁.le
        have hmax_eq : max (1 : ℝ) (max (((n₁ : ℝ) * h ^ (2 * β + d)) ^ γ₁)
            (((m₁ : ℝ) * h ^ (2 * β + d)) ^ s₁)) = (n₁ : ℝ) ^ γ₁ * w ^ (γ₁ / (s₁ - γ₁)) := by
          rw [hn_pow_eq, hm_pow_eq, max_self, max_eq_right hcommon_ge1]
        have hacc : isAccelRegime rBeta γ₁ s₁ n₁ m₁ := by
          refine ⟨hγ₁, hs₁, mul_neg_of_neg_of_pos (sub_neg.mpr hγ₁_lt) (sub_pos.mpr hr_s₁),
            Or.inr ⟨?_, hmn_lt.le⟩⟩
          have h1 : ((n₁ : ℝ) ^ γ₁) ^ (1 / s₁) ≤ ((m₁ : ℝ) ^ s₁) ^ (1 / s₁) :=
            Real.rpow_le_rpow (Real.rpow_nonneg hn_pos.le _) hms_gt.le (one_div_pos.mpr hs₁).le
          rwa [← Real.rpow_mul hn_pos.le, mul_one_div, ← Real.rpow_mul hm_pos.le,
            mul_one_div_cancel hs₁.ne', Real.rpow_one] at h1
        rw [hmax_eq, mul_inv, ← Real.rpow_neg hn_pos.le, ← Real.rpow_neg hw_pos.le, hh2β,
          show (n₁ : ℝ) ^ (-γ₁) * w ^ (-(γ₁ / (s₁ - γ₁))) * w ^ (rBeta / (s₁ - γ₁)) =
            (n₁ : ℝ) ^ (-γ₁) * (w ^ (-(γ₁ / (s₁ - γ₁))) * w ^ (rBeta / (s₁ - γ₁))) by ring,
          ← Real.rpow_add hw_pos,
          show -(γ₁ / (s₁ - γ₁)) + rBeta / (s₁ - γ₁) = (rBeta - γ₁) / (s₁ - γ₁) by ring]
        have hw_split : w ^ ((rBeta - γ₁) / (s₁ - γ₁)) =
            (n₁ : ℝ) ^ (γ₁ * ((rBeta - γ₁) / (s₁ - γ₁))) *
              (m₁ : ℝ) ^ (-s₁ * ((rBeta - γ₁) / (s₁ - γ₁))) := by
          dsimp [w]
          rw [Real.div_rpow (Real.rpow_nonneg hn_pos.le _) (Real.rpow_nonneg hm_pos.le _),
            div_eq_mul_inv, ← Real.rpow_mul hn_pos.le, ← Real.rpow_mul hm_pos.le,
            ← Real.rpow_neg hm_pos.le]
          ring_nf
        have hne : γ₁ - s₁ ≠ 0 := sub_ne_zero.mpr (hγ₁_lt.trans hr_s₁).ne
        rw [hw_split, ← mul_assoc, ← Real.rpow_add hn_pos, lowerRate_def]; dsimp only
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hacc h),
          show -γ₁ + γ₁ * ((rBeta - γ₁) / (s₁ - γ₁)) = -γ₁ * ((rBeta - s₁) / (γ₁ - s₁)) by
            field_simp [hne, hsγ.ne']; ring,
          show -s₁ * ((rBeta - γ₁) / (s₁ - γ₁)) = -s₁ * ((γ₁ - rBeta) / (γ₁ - s₁)) by
            field_simp [hne, hsγ.ne']; ring]
  have hlower_comm : ∀ {γ₁ s₁ : ℝ} {n₁ m₁ : ℕ}, 0 < γ₁ → 0 < s₁ →
      lowerRate d β γ₁ s₁ n₁ m₁ = lowerRate d β s₁ γ₁ m₁ n₁ := by
    intro γ₁ s₁ n₁ m₁ hγ₁ hs₁
    have hpow_iff : ∀ {a b : ℝ}, 0 < a → 0 < b → ∀ (x y : ℝ), 0 ≤ x → 0 ≤ y →
        (x ≤ y ^ (a / b) ↔ x ^ (b / a) ≤ y) := fun {a b} ha hb x y hx hy ↦ by
      constructor <;> intro hle
      · have hp := Real.rpow_le_rpow hx hle (div_pos hb ha).le
        rwa [← Real.rpow_mul hy, show (a / b) * (b / a) = 1 by field_simp [hb.ne', ha.ne'],
          Real.rpow_one] at hp
      · have hp := Real.rpow_le_rpow (Real.rpow_nonneg hx _) hle (div_pos ha hb).le
        rwa [← Real.rpow_mul hx, show (b / a) * (a / b) = 1 by field_simp [hb.ne', ha.ne'],
          Real.rpow_one] at hp
    have hacc_iff : isAccelRegime rBeta γ₁ s₁ n₁ m₁ ↔ isAccelRegime rBeta s₁ γ₁ m₁ n₁ := by
      simp only [isAccelRegime_def]
      constructor
      · rintro ⟨hg, hs, hmul, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
        · exact ⟨hs, hg, by linarith, Or.inr ⟨(hpow_iff hγ₁ hs₁ _ _ (Nat.cast_nonneg m₁)
            (Nat.cast_nonneg n₁)).mp h2, h1⟩⟩
        · exact ⟨hs, hg, by linarith, Or.inl ⟨h2, (hpow_iff hs₁ hγ₁ _ _ (Nat.cast_nonneg n₁)
            (Nat.cast_nonneg m₁)).mpr h1⟩⟩
      · rintro ⟨hs, hg, hmul, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
        · exact ⟨hg, hs, by linarith, Or.inr ⟨(hpow_iff hs₁ hγ₁ _ _ (Nat.cast_nonneg n₁)
            (Nat.cast_nonneg m₁)).mp h2, h1⟩⟩
        · exact ⟨hg, hs, by linarith, Or.inl ⟨h2, (hpow_iff hγ₁ hs₁ _ _ (Nat.cast_nonneg m₁)
            (Nat.cast_nonneg n₁)).mpr h1⟩⟩
    rw [lowerRate_def, lowerRate_def]; dsimp only
    by_cases hacc : isAccelRegime rBeta γ₁ s₁ n₁ m₁
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hacc h),
        ite_eq_left_iff.mpr (fun h ↦ absurd (hacc_iff.mp hacc) h)]
      have hne : γ₁ - s₁ ≠ 0 := by
        intro h0; have hlt := hacc.2.2.1; rw [show γ₁ = s₁ from sub_eq_zero.mp h0, ← sq] at hlt
        linarith [sq_nonneg (s₁ - rBeta)]
      have hne' : s₁ - γ₁ ≠ 0 := by intro h0; exact hne (by linarith)
      rw [show (rBeta - s₁) / (γ₁ - s₁) = (s₁ - rBeta) / (s₁ - γ₁) by field_simp [hne, hne']; ring,
        show (γ₁ - rBeta) / (γ₁ - s₁) = (rBeta - γ₁) / (s₁ - γ₁) by field_simp [hne, hne']; ring,
        mul_comm]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hacc),
        ite_eq_right_iff.mpr (fun h ↦ absurd (hacc_iff.mpr h) hacc), max_comm]
  rcases le_or_gt γ rBeta with hγr | hγr <;> rcases le_or_gt s rBeta with hsr | hsr
  · refine hstep zero_lt_one le_rfl ?_
    rw [Real.one_rpow, Real.one_rpow, mul_one, mul_one, mul_one]
    have hnot : ¬ isAccelRegime rBeta γ s n m := fun hacc ↦ by
      linarith [mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hγr) (sub_nonpos.mpr hsr),
        hacc.2.2.1]
    rw [lowerRate_def]; dsimp only
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), min_eq_left hγr, min_eq_left hsr]
    have hge1 : 1 ≤ max ((n : ℝ) ^ γ) ((m : ℝ) ^ s) := by
      rcases le_max_iff.mp (show 2 ≤ max n m by omega) with hn2 | hm2
      · exact (Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) hγ.le).trans
          (le_max_left _ _)
      · exact (Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ m)) hs0.le).trans
          (le_max_right _ _)
    rw [max_eq_right hge1]
  · rcases eq_or_lt_of_le hγr with hγ_eq | hγ_lt
    · exact hcase2 hγ_eq.ge hsr.le
    · obtain ⟨h, hh0, hh1, hle⟩ := hordered hγ hs0 hnm hγ_lt hsr
      exact hstep hh0 hh1 hle
  · rcases eq_or_lt_of_le hsr with hs_eq | hs_lt
    · exact hcase2 hγr.le hs_eq.ge
    · obtain ⟨h, hh0, hh1, hle⟩ :=
        hordered (n₁ := m) (m₁ := n) hs0 hγ (by rwa [max_comm]) hs_lt hγr
      refine hstep hh0 hh1 ?_
      rw [hlower_comm hγ hs0]; simpa [max_comm] using hle
  · exact hcase2 hγr.le hsr.le

private lemma highGamma_witness {d : ℕ} (hd : 1 ≤ d)
    {L D θ β γ s : ℝ} (hL : 0 < L) (hD : 0 < D)
    (hθ : max (volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1))
        (volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ < θ)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hγ : 0 < γ) (hs0 : 0 < s) (hs1 : s < 1)
    (hγs : s / (1 - s) ≤ γ) {v : ℝ≥0} (hv : v ≠ 0) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ n m : ℕ, 1 < max n m →
        ∀ est : ((Fin n → EuclideanSpace ℝ (Fin d) × ℝ) ×
            (Fin m → EuclideanSpace ℝ (Fin d) × ℝ)) → EuclideanSpace ℝ (Fin d) → ℝ,
          Measurable (Function.uncurry est) →
          ∃ PQ ∈ boundedIndicesClass d D θ γ s, ∃ f ∈ holderBall d L β,
            ENNReal.ofReal (C₀ * lowerRate d β γ s n m) ≤
              ∫⁻ ω, (∫⁻ x, ENNReal.ofReal ((est ω x - f x) ^ 2) ∂PQ.2)
                ∂(twoSampleRegressionLaw d n m PQ.1 PQ.2 (gaussianReal 0 v) f) := by
  let αP : ℝ := 1 / 2; let αQ : ℝ := 2 * γ + 1
  have hαP : 0 < αP := by norm_num
  have hαQ : 0 < αQ := by dsimp [αQ]; positivity
  let ω := volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hω_pos : 0 < ω := ENNReal.toReal_pos
    (Metric.measure_closedBall_pos volume 0 zero_lt_one).ne' measure_closedBall_lt_top.ne
  let M₀ : ℝ := max ω ω⁻¹; have hM₀_pos : 0 < M₀ := lt_of_lt_of_le hω_pos (le_max_left _ _)
  let M_rat : ℝ := θ / M₀; have hM_gt : 1 < M_rat := (one_lt_div hM₀_pos).mpr hθ
  let E : ℝ := (d : ℝ) * (αQ + 1)
  have hE_pos : 0 < E := mul_pos (Nat.cast_pos.mpr hd) (by positivity)
  let δ_sc : ℝ := M_rat ^ (1 / E) - 1
  have hδ_pos : 0 < δ_sc := sub_pos.mpr (Real.one_lt_rpow hM_gt (one_div_pos.mpr hE_pos))
  have hD_pow_pos : 0 < D ^ (1 / (d : ℝ)) := Real.rpow_pos_of_pos hD _
  let σ₀ : ℝ := max (αQ / (2 * D ^ (1 / (d : ℝ)))) (1 / δ_sc)
  have hσ₀_pos : 0 < σ₀ := lt_of_lt_of_le (div_pos hαQ (by positivity)) (le_max_left _ _)
  let C_sig : ℝ := (4 * klConst d L αP αQ v) ^ (1 / (d : ℝ))
  have hkl_pos := klConst_pos (d := d) hL hαP hv (αQ := αQ)
  have hCsig_pos : 0 < C_sig := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨sepConst d L αQ, sepConst_pos hL hαQ, fun n m hnm est hest ↦ ?_⟩
  let σ : ℝ := max (max σ₀ 66) (C_sig * (max n m : ℝ) ^ (1 / (d : ℝ)))
  have hσ_ge_σ₀ : σ₀ ≤ σ := (le_max_left _ _).trans (le_max_left _ _)
  have hσ_ge_66 : 66 ≤ σ := (le_max_right _ _).trans (le_max_left _ _)
  have hσ_pos : 0 < σ := lt_of_lt_of_le hσ₀_pos hσ_ge_σ₀
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hloc_of : ∀ α : ℝ, 0 < α → α ≤ αQ →
      InLocalMassClass D θ (symProdParetoMeasure d α σ) := fun α hα hα_le ↦ by
    have hD_bd : (α / (2 * σ)) ^ d ≤ D := by
      have h1 : αQ / (2 * D ^ (1 / (d : ℝ))) ≤ σ := (le_max_left _ _).trans hσ_ge_σ₀
      have h2σ : 2 * (αQ / (2 * D ^ (1 / (d : ℝ)))) ≤ 2 * σ := by linarith
      have hbase : α / (2 * σ) ≤ D ^ (1 / (d : ℝ)) :=
        (div_le_div_of_nonneg_right hα_le (by positivity)).trans
          ((div_le_div_of_nonneg_left hαQ.le (by positivity) h2σ).trans_eq
            (by field_simp [hαQ.ne', hD_pow_pos.ne']))
      calc (α / (2 * σ)) ^ d ≤ (D ^ (1 / (d : ℝ))) ^ d := pow_le_pow_left₀ (by positivity) hbase d
        _ = D := by rw [← Real.rpow_natCast, ← Real.rpow_mul hD.le, one_div_mul_cancel hd_ne,
            Real.rpow_one]
    have hθ_bd : M₀ * (1 + σ⁻¹) ^ ((d : ℝ) * (α + 1)) ≤ θ := by
      have hσ_ge2 : 1 / δ_sc ≤ σ := (le_max_right _ _).trans hσ_ge_σ₀
      have h1_inv : 1 + σ⁻¹ ≤ 1 + δ_sc := by
        linarith [(inv_le_comm₀ hσ_pos hδ_pos).mpr ((one_div δ_sc).symm ▸ hσ_ge2)]
      have hpow1 := Real.rpow_le_rpow_of_exponent_le (by linarith [inv_pos.mpr hσ_pos] :
        (1 : ℝ) ≤ 1 + σ⁻¹) (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg d) :
        (d : ℝ) * (α + 1) ≤ E)
      have h1δ : (1 + δ_sc) ^ E = M_rat := by
        dsimp [δ_sc]; rw [add_sub_cancel, ← Real.rpow_mul (by positivity),
          one_div_mul_cancel hE_pos.ne', Real.rpow_one]
      calc M₀ * (1 + σ⁻¹) ^ ((d : ℝ) * (α + 1)) ≤ M₀ * ((1 + δ_sc) ^ E) :=
            mul_le_mul_of_nonneg_left
              (hpow1.trans (Real.rpow_le_rpow (by positivity) h1_inv hE_pos.le)) hM₀_pos.le
        _ = θ := by rw [h1δ]; dsimp [M_rat]; field_simp [hM₀_pos.ne']
    exact inLocalMassClass_symProdParetoMeasure hd hα hσ_pos hD_bd hθ_bd
  let P := symProdParetoMeasure d αP σ; let Q := symProdParetoMeasure d αQ σ
  have hPQ_mem : (P, Q) ∈ boundedIndicesClass d D θ γ s := by
    refine ⟨hloc_of αP hαP (by dsimp [αP, αQ]; linarith), hloc_of αQ hαQ le_rfl, ?_, ?_⟩
    · rw [integrabilityIndex_symProdParetoMeasure hd hαP hαQ hσ_pos hσ_pos]
      exact ENNReal.ofReal_le_ofReal (by
        dsimp [αP, αQ]; exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 1 / 2 + 1)).mpr (by linarith))
    · rw [integrabilityIndex_symProdParetoMeasure hd hαQ hαQ hσ_pos hσ_pos]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1s : 0 < 1 - s := sub_pos.mpr hs1
      have hs_bd : s ≤ γ / (1 + γ) :=
        (le_div_iff₀ (by positivity)).mpr (by linarith [(div_le_iff₀ h1s).mp hγs])
      have hq_bd : γ / (1 + γ) ≤ αQ / (αQ + 1) := by
        dsimp [αQ]; rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      exact hs_bd.trans hq_bd
  have hM : 32 ≤ (Nat.floor (σ / (2 * 1))) ^ d := by
    have hfl : 32 ≤ Nat.floor (σ / (2 * 1)) :=
      (Nat.le_floor_iff (by positivity)).mpr (by norm_num; linarith)
    exact le_trans (by norm_num) (le_trans (Nat.pow_le_pow_right (by norm_num) hd)
      (Nat.pow_le_pow_left hfl d))
  have hkl : klConst d L αP αQ v * σ ^ (-(d : ℝ)) * (1 : ℝ) ^ (2 * β + d) *
      max ((n : ℝ) * (σ / σ) ^ (-((d : ℝ) * (αP + 1))))
        ((m : ℝ) * (σ / σ) ^ (-((d : ℝ) * (αQ + 1)))) ≤ 1 / 4 := by
    simp only [Real.one_rpow, div_self hσ_pos.ne', mul_one]
    have hmax_nm : max (n : ℝ) (m : ℝ) = ((max n m : ℕ) : ℝ) := by exact_mod_cast Nat.cast_max n m
    have hpow_nm : 4 * klConst d L αP αQ v * ((max n m : ℕ) : ℝ) ≤ σ ^ (d : ℝ) := by
      have hp := Real.rpow_le_rpow (by positivity) (le_max_right (max σ₀ 66)
        (C_sig * (max n m : ℝ) ^ (1 / (d : ℝ)))) (Nat.cast_nonneg d)
      rw [Real.mul_rpow hCsig_pos.le (by positivity), ← Real.rpow_mul (by positivity),
        one_div_mul_cancel hd_ne, Real.rpow_one] at hp
      dsimp [C_sig] at hp
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hd_ne, Real.rpow_one] at hp
      change 4 * klConst d L αP αQ v * max (n : ℝ) (m : ℝ) ≤ σ ^ (d : ℝ) at hp
      rwa [hmax_nm] at hp
    have hmul := mul_le_mul_of_nonneg_right hpow_nm (Real.rpow_nonneg hσ_pos.le (-(d : ℝ)))
    rw [← Real.rpow_add hσ_pos, add_neg_cancel, Real.rpow_zero] at hmul
    rw [hmax_nm]; linarith
  obtain ⟨f, hf_ball, hf_risk⟩ := symProdPareto_fano_risk_ge hd hL hβ0 hβ1 hαP hαQ hσ_pos le_rfl
    zero_lt_one le_rfl hv hM hkl est hest
  rw [div_self hσ_pos.ne', Real.one_rpow, Real.one_rpow, mul_one, mul_one] at hf_risk
  have hC_le : sepConst d L αQ * lowerRate d β γ s n m ≤ sepConst d L αQ :=
    (mul_le_mul_of_nonneg_left (lowerRate_le_one hβ0 hγ hs0 hnm)
      (sepConst_pos hL hαQ).le).trans_eq (mul_one _)
  exact ⟨(P, Q), hPQ_mem, f, hf_ball, (ENNReal.ofReal_le_ofReal hC_le).trans hf_risk⟩

end RegimeConstructions

/-! ### 5. Main minimax lower bound theorems -/

section MinimaxTheorems

/-- Uniform minimax lower bound over source–target pairs with exact integrability indices
$(\gamma, s)$ when $\gamma < s / (1 - s)$. -/
theorem lower_bound_minimax_fixedIndices {d : ℕ} (hd : 1 ≤ d)
    {L D θ β γ s : ℝ} (hL : 0 < L) (hD : 0 < D)
    (hθ : max (volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1))
        (volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ < θ)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hγ : 0 < γ) (hs0 : 0 < s) (hs1 : s < 1)
    (hγs : γ < s / (1 - s)) {v : ℝ≥0} (hv : v ≠ 0) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ n m : ℕ, 1 < max n m →
        ENNReal.ofReal (C₀ * lowerRate d β γ s n m) ≤
          ⨅ (est : ((Fin n → EuclideanSpace ℝ (Fin d) × ℝ) ×
              (Fin m → EuclideanSpace ℝ (Fin d) × ℝ)) →
              EuclideanSpace ℝ (Fin d) → ℝ)
            (_ : Measurable (Function.uncurry est)),
            ⨆ (PQ : Measure (EuclideanSpace ℝ (Fin d)) × Measure (EuclideanSpace ℝ (Fin d)))
              (_ : InLocalMassClass D θ PQ.1 ∧ InLocalMassClass D θ PQ.2 ∧
                integrabilityIndex PQ.1 PQ.2 = ENNReal.ofReal γ ∧
                integrabilityIndex PQ.2 PQ.2 = ENNReal.ofReal s)
              (f : EuclideanSpace ℝ (Fin d) → ℝ) (_ : f ∈ holderBall d L β),
              ∫⁻ ω, (∫⁻ x, ENNReal.ofReal ((est ω x - f x) ^ 2) ∂PQ.2)
                ∂(twoSampleRegressionLaw d n m PQ.1 PQ.2 (gaussianReal 0 v) f) := by
  obtain ⟨C₀, P, Q, hC₀, hP, hQ, hPQ, hQQ, hwit⟩ :=
    fixedIndices_witness hd hL hD hθ hβ0 hβ1 hγ hs0 hs1 hγs hv
  refine ⟨C₀, hC₀, fun n m hnm ↦ le_iInf₂ fun est hest ↦ ?_⟩
  obtain ⟨f, hf_ball, hf_risk⟩ := hwit n m hnm est hest
  exact hf_risk.trans (le_iSup₂_of_le (P, Q) ⟨hP, hQ, hPQ, hQQ⟩
    (le_iSup₂_of_le f hf_ball le_rfl))

private lemma lower_bound_minimax_witness {d : ℕ} (hd : 1 ≤ d)
    {L D θ β γ s : ℝ} (hL : 0 < L) (hD : 0 < D)
    (hθ : max (volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1))
        (volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ < θ)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hγ : 0 < γ) (hs0 : 0 < s) (hs1 : s < 1)
    {v : ℝ≥0} (hv : v ≠ 0) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ n m : ℕ, 1 < max n m →
        ∀ est : ((Fin n → EuclideanSpace ℝ (Fin d) × ℝ) ×
            (Fin m → EuclideanSpace ℝ (Fin d) × ℝ)) → EuclideanSpace ℝ (Fin d) → ℝ,
          Measurable (Function.uncurry est) →
          ∃ PQ ∈ boundedIndicesClass d D θ γ s, ∃ f ∈ holderBall d L β,
            ENNReal.ofReal (C₀ * lowerRate d β γ s n m) ≤
              ∫⁻ ω, (∫⁻ x, ENNReal.ofReal ((est ω x - f x) ^ 2) ∂PQ.2)
                ∂(twoSampleRegressionLaw d n m PQ.1 PQ.2 (gaussianReal 0 v) f) := by
  by_cases hγs : γ < s / (1 - s)
  · obtain ⟨C₀, P, Q, hC₀, hP, hQ, hPQ, hQQ, hwit⟩ :=
      fixedIndices_witness hd hL hD hθ hβ0 hβ1 hγ hs0 hs1 hγs hv
    refine ⟨C₀, hC₀, fun n m hnm est hest ↦ ?_⟩
    obtain ⟨f, hf_ball, hf_risk⟩ := hwit n m hnm est hest
    exact ⟨(P, Q), ⟨hP, hQ, hPQ.ge, hQQ.ge⟩, f, hf_ball, hf_risk⟩
  · exact highGamma_witness hd hL hD hθ hβ0 hβ1 hγ hs0 hs1 (not_lt.mp hγs) hv

/-- Full minimax lower bound over the Hölder ball $\mathcal{H}(L, \beta)$ and bounded-index
local-mass class $\underline{\mathcal{P}}(D, \theta, \gamma, s)$ for all
$(\gamma, s) \in (0, \infty) \times (0, 1)$, in extended-real `iInf`/`iSup` form. -/
theorem lower_bound_minimax {d : ℕ} (hd : 1 ≤ d)
    {L D θ β γ s : ℝ} (hL : 0 < L) (hD : 0 < D)
    (hθ : max (volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1))
        (volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ < θ)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hγ : 0 < γ) (hs0 : 0 < s) (hs1 : s < 1)
    {v : ℝ≥0} (hv : v ≠ 0) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ n m : ℕ, 1 < max n m →
        ENNReal.ofReal (C₀ * lowerRate d β γ s n m) ≤
          ⨅ (est : ((Fin n → EuclideanSpace ℝ (Fin d) × ℝ) ×
              (Fin m → EuclideanSpace ℝ (Fin d) × ℝ)) →
              EuclideanSpace ℝ (Fin d) → ℝ)
            (_ : Measurable (Function.uncurry est)),
            ⨆ (PQ : Measure (EuclideanSpace ℝ (Fin d)) × Measure (EuclideanSpace ℝ (Fin d)))
              (_ : PQ ∈ boundedIndicesClass d D θ γ s)
              (f : EuclideanSpace ℝ (Fin d) → ℝ) (_ : f ∈ holderBall d L β),
              ∫⁻ ω, (∫⁻ x, ENNReal.ofReal ((est ω x - f x) ^ 2) ∂PQ.2)
                ∂(twoSampleRegressionLaw d n m PQ.1 PQ.2 (gaussianReal 0 v) f) := by
  obtain ⟨C₀, hC₀, hwit⟩ := lower_bound_minimax_witness hd hL hD hθ hβ0 hβ1 hγ hs0 hs1 hv
  refine ⟨C₀, hC₀, fun n m hnm ↦ le_iInf₂ fun est hest ↦ ?_⟩
  obtain ⟨PQ, hPQ, f, hf_ball, hf_risk⟩ := hwit n m hnm est hest
  exact hf_risk.trans (le_iSup₂_of_le PQ hPQ (le_iSup₂_of_le f hf_ball le_rfl))

/-- Minimax lower bound matching the `min (n ^ (-min γ rBeta)) (m ^ (-min s rBeta))` rate form
for all $(\gamma, s) \in (0, \infty) \times (0, 1)$. -/
theorem lower_bound_minimax_minForm {d : ℕ} (hd : 1 ≤ d)
    {L D θ β γ s : ℝ} (hL : 0 < L) (hD : 0 < D)
    (hθ : max (volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1))
        (volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ < θ)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hγ : 0 < γ) (hs0 : 0 < s) (hs1 : s < 1)
    {v : ℝ≥0} (hv : v ≠ 0) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ n m : ℕ, 1 < max n m →
        ENNReal.ofReal (C₀ * lowerRateMin d β γ s n m) ≤
          ⨅ (est : ((Fin n → EuclideanSpace ℝ (Fin d) × ℝ) ×
              (Fin m → EuclideanSpace ℝ (Fin d) × ℝ)) →
              EuclideanSpace ℝ (Fin d) → ℝ)
            (_ : Measurable (Function.uncurry est)),
            ⨆ (PQ : Measure (EuclideanSpace ℝ (Fin d)) × Measure (EuclideanSpace ℝ (Fin d)))
              (_ : PQ ∈ boundedIndicesClass d D θ γ s)
              (f : EuclideanSpace ℝ (Fin d) → ℝ) (_ : f ∈ holderBall d L β),
              ∫⁻ ω, (∫⁻ x, ENNReal.ofReal ((est ω x - f x) ^ 2) ∂PQ.2)
                ∂(twoSampleRegressionLaw d n m PQ.1 PQ.2 (gaussianReal 0 v) f) := by
  obtain ⟨C₀, hC₀, hmain⟩ := lower_bound_minimax hd hL hD hθ hβ0 hβ1 hγ hs0 hs1 hv
  refine ⟨C₀, hC₀, fun n m hnm ↦ le_trans (ENNReal.ofReal_le_ofReal ?_) (hmain n m hnm)⟩
  exact mul_le_mul_of_nonneg_left (lowerRateMin_le_lowerRate hβ0 hγ hs0) hC₀.le

/-- Real-valued Bochner-integral witness form of the minimax lower bound for jointly measurable
estimators with finite integrated squared error. -/
theorem lower_bound_minimax_exists {d : ℕ} (hd : 1 ≤ d)
    {L D θ β γ s : ℝ} (hL : 0 < L) (hD : 0 < D)
    (hθ : max (volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1))
        (volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ < θ)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hγ : 0 < γ) (hs0 : 0 < s) (hs1 : s < 1)
    {v : ℝ≥0} (hv : v ≠ 0) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ n m : ℕ, 1 < max n m →
        ∀ est : ((Fin n → EuclideanSpace ℝ (Fin d) × ℝ) ×
            (Fin m → EuclideanSpace ℝ (Fin d) × ℝ)) → EuclideanSpace ℝ (Fin d) → ℝ,
          Measurable (Function.uncurry est) →
          (∀ PQ ∈ boundedIndicesClass d D θ γ s, ∀ f ∈ holderBall d L β,
            (∀ᵐ ω ∂(twoSampleRegressionLaw d n m PQ.1 PQ.2 (gaussianReal 0 v) f),
              Integrable (fun x ↦ (est ω x - f x) ^ 2) PQ.2) ∧
            Integrable (fun ω ↦ ∫ x, (est ω x - f x) ^ 2 ∂PQ.2)
              (twoSampleRegressionLaw d n m PQ.1 PQ.2 (gaussianReal 0 v) f)) →
          ∃ PQ ∈ boundedIndicesClass d D θ γ s, ∃ f ∈ holderBall d L β,
            C₀ * lowerRate d β γ s n m ≤
              ∫ ω, (∫ x, (est ω x - f x) ^ 2 ∂PQ.2)
                ∂(twoSampleRegressionLaw d n m PQ.1 PQ.2 (gaussianReal 0 v) f) := by
  obtain ⟨C₀, hC₀, hwit⟩ := lower_bound_minimax_witness hd hL hD hθ hβ0 hβ1 hγ hs0 hs1 hv
  refine ⟨C₀, hC₀, fun n m hnm est hest hint ↦ ?_⟩
  obtain ⟨PQ, hPQ, f, hf_ball, hf_risk⟩ := hwit n m hnm est hest
  obtain ⟨hinner, houter⟩ := hint PQ hPQ f hf_ball
  refine ⟨PQ, hPQ, f, hf_ball, ?_⟩
  have hlin_eq :
      ∫⁻ ω, (∫⁻ x, ENNReal.ofReal ((est ω x - f x) ^ 2) ∂PQ.2)
          ∂(twoSampleRegressionLaw d n m PQ.1 PQ.2 (gaussianReal 0 v) f) =
        ENNReal.ofReal (∫ ω, (∫ x, (est ω x - f x) ^ 2 ∂PQ.2)
          ∂(twoSampleRegressionLaw d n m PQ.1 PQ.2 (gaussianReal 0 v) f)) := by
    rw [lintegral_congr_ae (hinner.mono fun ω hω ↦
      (ofReal_integral_eq_lintegral_ofReal hω (Eventually.of_forall fun _ ↦ sq_nonneg _)).symm)]
    exact (ofReal_integral_eq_lintegral_ofReal houter
      (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)).symm
  rw [hlin_eq] at hf_risk
  exact (ENNReal.ofReal_le_ofReal_iff
    (integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)).mp hf_risk

/-- Real-valued supremum form of the minimax lower bound under integrability and boundedness of
the estimator's worst-case risk over `boundedIndicesClass` and `holderBall`. -/
theorem lower_bound_minimax_real {d : ℕ} (hd : 1 ≤ d)
    {L D θ β γ s : ℝ} (hL : 0 < L) (hD : 0 < D)
    (hθ : max (volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1))
        (volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ < θ)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hγ : 0 < γ) (hs0 : 0 < s) (hs1 : s < 1)
    {v : ℝ≥0} (hv : v ≠ 0) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ n m : ℕ, 1 < max n m →
        ∀ est : ((Fin n → EuclideanSpace ℝ (Fin d) × ℝ) ×
            (Fin m → EuclideanSpace ℝ (Fin d) × ℝ)) → EuclideanSpace ℝ (Fin d) → ℝ,
          Measurable (Function.uncurry est) →
          (∀ PQ ∈ boundedIndicesClass d D θ γ s, ∀ f ∈ holderBall d L β,
            (∀ᵐ ω ∂(twoSampleRegressionLaw d n m PQ.1 PQ.2 (gaussianReal 0 v) f),
              Integrable (fun x ↦ (est ω x - f x) ^ 2) PQ.2) ∧
            Integrable (fun ω ↦ ∫ x, (est ω x - f x) ^ 2 ∂PQ.2)
              (twoSampleRegressionLaw d n m PQ.1 PQ.2 (gaussianReal 0 v) f)) →
          BddAbove (Set.range fun PQ : boundedIndicesClass d D θ γ s ↦
            ⨆ f : holderBall d L β,
              ∫ ω, (∫ x, (est ω x - f.1 x) ^ 2 ∂PQ.1.2)
                ∂(twoSampleRegressionLaw d n m PQ.1.1 PQ.1.2 (gaussianReal 0 v) f.1)) →
          (∀ PQ : boundedIndicesClass d D θ γ s, BddAbove (Set.range fun f : holderBall d L β ↦
            ∫ ω, (∫ x, (est ω x - f.1 x) ^ 2 ∂PQ.1.2)
              ∂(twoSampleRegressionLaw d n m PQ.1.1 PQ.1.2 (gaussianReal 0 v) f.1))) →
          C₀ * lowerRate d β γ s n m ≤
            ⨆ (PQ : boundedIndicesClass d D θ γ s), ⨆ (f : holderBall d L β),
              ∫ ω, (∫ x, (est ω x - f.1 x) ^ 2 ∂PQ.1.2)
                ∂(twoSampleRegressionLaw d n m PQ.1.1 PQ.1.2 (gaussianReal 0 v) f.1) := by
  obtain ⟨C₀, hC₀, hex⟩ := lower_bound_minimax_exists hd hL hD hθ hβ0 hβ1 hγ hs0 hs1 hv
  refine ⟨C₀, hC₀, fun n m hnm est hest hint hbdd_outer hbdd_inner ↦ ?_⟩
  obtain ⟨PQ, hPQ, f, hf_ball, hf_le⟩ := hex n m hnm est hest hint
  exact hf_le.trans ((le_ciSup (hbdd_inner ⟨PQ, hPQ⟩) ⟨f, hf_ball⟩).trans
    (le_ciSup hbdd_outer ⟨PQ, hPQ⟩))

end MinimaxTheorems

end Papers.arxiv_2603_05897
