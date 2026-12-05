module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexander Barvinok, "Computing Gaussian and exponential integrals in R^n", arXiv:2606.23556
(v3), https://arxiv.org/abs/2606.23556. Original paper copyright (c) 2026 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2606.23556/README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Laplace.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.Pi

/-!
# Core Definitions, Norms, Coordinate Supports, and Product Measures

This module sets up the canonical measures, Euclidean and `ℓ¹` norms, Lipschitz predicates,
minimal coordinate-dependence supports, coordinate-splitting equivalences, and exponential
integrability lemmas shared across the formalization of Alexander Barvinok,
*Computing Gaussian and exponential integrals in $\mathbb{R}^n$* (`arXiv:2606.23556v3`).

## Main declarations

* `Papers.«arxiv-2606.23556».stdGaussianPi`,
  `Papers.«arxiv-2606.23556».stdGaussianPi_eq_withDensity`: standard Gaussian product measure on
  `Fin n → ℝ` and its Lebesgue density `(2π)^(-n/2) exp(-‖x‖₂²/2)`.
* `Papers.«arxiv-2606.23556».stdExponentialPi`,
  `Papers.«arxiv-2606.23556».stdExponentialPi_eq_withDensity`: symmetric exponential product
  measure on `Fin n → ℝ` (`Measure.pi` of `TauCeti.Probability.laplaceMeasure 0 1`) and its
  Lebesgue density `2^(-n) exp(-‖x‖₁)`.
* `Papers.«arxiv-2606.23556».l2Norm`, `Papers.«arxiv-2606.23556».l1Norm`: Euclidean `ℓ²` and
  taxicab `ℓ¹` norms on `Fin n → ℝ`.
* `Papers.«arxiv-2606.23556».IsL2Lipschitz`, `Papers.«arxiv-2606.23556».IsL1Lipschitz`:
  `L`-Lipschitz predicates in `ℓ²` and `ℓ¹` for complex-valued functions on `Fin n → ℝ`.
* `Papers.«arxiv-2606.23556».coordSupport`, `Papers.«arxiv-2606.23556».DependsOnAtMost`,
  `Papers.«arxiv-2606.23556».SharesCoord`: canonical minimal coordinate-dependence support
  `J_ϕ` and dependency-graph predicates.
* `Papers.«arxiv-2606.23556».splitCoord`, `Papers.«arxiv-2606.23556».restrictOnCoord`,
  `Papers.«arxiv-2606.23556».integral_pi_splitCoord`,
  `Papers.«arxiv-2606.23556».integral_pi_eq_of_coordSupport_subset`: Fubini coordinate splitting
  and subspace-embedding integral preservation.
* `Papers.«arxiv-2606.23556».integrable_exp_of_isL2Lipschitz`,
  `Papers.«arxiv-2606.23556».integrable_exp_of_isL1Lipschitz`: exponential integrability of
  Lipschitz functions under `stdGaussianPi` and `stdExponentialPi`.

## Source correspondence

Corresponds to Section 1.1 (lines 34–91, 131–136) of `lipschitz.tex`
(`arXiv:2606.23556v3`).

## Formalization notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2606_23556

/-! ### Standard Gaussian and symmetric exponential product measures -/

/-- The standard Gaussian probability measure on `Fin n → ℝ`, with joint Lebesgue density
`(2π)^(-n/2) exp(-‖x‖₂² / 2)`. -/
noncomputable def stdGaussianPi (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n ↦ gaussianReal 0 1

theorem stdGaussianPi_def (n : ℕ) :
    stdGaussianPi n = Measure.pi fun _ : Fin n ↦ gaussianReal 0 1 := rfl

instance instIsProbabilityMeasureStdGaussianPi (n : ℕ) :
    IsProbabilityMeasure (stdGaussianPi n) := by
  rw [stdGaussianPi_def]
  infer_instance

/-- Closed-form Lebesgue density representation of `stdGaussianPi n`. -/
theorem stdGaussianPi_eq_withDensity (n : ℕ) :
    stdGaussianPi n =
      (Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ)).withDensity
        fun x ↦ ENNReal.ofReal ((2 * π) ^ (-(n : ℝ) / 2) * Real.exp (-(∑ i, x i ^ 2) / 2)) := by
  rw [stdGaussianPi_def, TauCeti.Probability.pi_gaussianReal_eq_withDensity (Fin n)]
  refine withDensity_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [TauCeti.Probability.prod_gaussianPDFReal_zero_one (Fin n) x, Fintype.card_fin]

/-- The standard symmetric exponential probability measure on `Fin n → ℝ`, defined as the finite
product of standard Laplace laws `TauCeti.Probability.laplaceMeasure 0 1` with joint density
`2^(-n) exp(-∑ j, |x j|)`. -/
noncomputable def stdExponentialPi (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n ↦ TauCeti.Probability.laplaceMeasure 0 1

theorem stdExponentialPi_def (n : ℕ) :
    stdExponentialPi n = Measure.pi fun _ : Fin n ↦ TauCeti.Probability.laplaceMeasure 0 1 := rfl

instance instIsProbabilityMeasureStdExponentialPi (n : ℕ) :
    IsProbabilityMeasure (stdExponentialPi n) := by
  have : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure zero_lt_one 0
  rw [stdExponentialPi_def]
  infer_instance

/-- Closed-form Lebesgue density representation of `stdExponentialPi n`. -/
theorem stdExponentialPi_eq_withDensity (n : ℕ) :
    stdExponentialPi n =
      (Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ)).withDensity
        fun x ↦ ENNReal.ofReal ((1 / 2 : ℝ) ^ n * Real.exp (-∑ j : Fin n, |x j|)) := by
  have hprob : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure zero_lt_one 0
  have h1 : TauCeti.Probability.laplaceMeasure 0 1 =
      (volume : Measure ℝ).withDensity (TauCeti.Probability.laplacePDF 0 1) :=
    TauCeti.Probability.laplaceMeasure_eq_withDensity 0 1
  have hprob_dens : IsProbabilityMeasure
      ((volume : Measure ℝ).withDensity (TauCeti.Probability.laplacePDF 0 1)) := by
    rw [← h1]; exact hprob
  have hfam : (fun _ : Fin n ↦ TauCeti.Probability.laplaceMeasure 0 1) =
      fun _ : Fin n ↦ (volume : Measure ℝ).withDensity (TauCeti.Probability.laplacePDF 0 1) :=
    funext fun _ ↦ h1
  rw [stdExponentialPi_def, hfam,
    TauCeti.pi_withDensity (fun _ : Fin n ↦ (volume : Measure ℝ))
      (fun _ ↦ TauCeti.Probability.measurable_laplacePDF 0 1)]
  refine withDensity_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  simp_rw [TauCeti.Probability.laplacePDF_eq_ofReal]
  have hprod : ∏ j : Fin n, ENNReal.ofReal (TauCeti.Probability.laplacePDFReal 0 1 (x j)) =
      ENNReal.ofReal (∏ j : Fin n, TauCeti.Probability.laplacePDFReal 0 1 (x j)) :=
    (ENNReal.ofReal_prod_of_nonneg fun j _ ↦
      TauCeti.Probability.laplacePDFReal_nonneg 0 1 (x j)).symm
  rw [hprod]
  congr 1
  have hterm : ∀ j : Fin n, TauCeti.Probability.laplacePDFReal 0 1 (x j) =
      (1 / 2 : ℝ) * Real.exp (-|x j|) := fun j ↦ by
    rw [TauCeti.Probability.laplacePDFReal_of_pos zero_lt_one]
    norm_num
  rw [Finset.prod_congr rfl (fun j _ ↦ hterm j), Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ← Real.exp_sum, Finset.sum_neg_distrib]

/-! ### `ℓ²` and `ℓ¹` norms and Lipschitz predicates -/

/-- The standard Euclidean `ℓ²` norm on `Fin n → ℝ`: `‖x‖₂ = (∑ j, x j ^ 2)^(1/2)`. -/
noncomputable def l2Norm {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  √(∑ j : Fin n, x j ^ 2)

theorem l2Norm_def {n : ℕ} (x : Fin n → ℝ) : l2Norm x = √(∑ j : Fin n, x j ^ 2) := rfl

@[simp]
theorem l2Norm_zero (n : ℕ) : l2Norm (0 : Fin n → ℝ) = 0 := by
  simp [l2Norm]

theorem l2Norm_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ l2Norm x :=
  Real.sqrt_nonneg _

@[simp]
theorem l2Norm_neg {n : ℕ} (x : Fin n → ℝ) : l2Norm (-x) = l2Norm x := by
  simp [l2Norm]

@[simp]
theorem l2Norm_smul {n : ℕ} (c : ℝ) (x : Fin n → ℝ) : l2Norm (c • x) = |c| * l2Norm x := by
  rw [l2Norm, l2Norm]
  have hsum : ∑ j : Fin n, (c • x) j ^ 2 = c ^ 2 * ∑ j : Fin n, x j ^ 2 := by
    simp_rw [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
  rw [hsum, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

theorem l2Norm_eq_euclideanNorm {n : ℕ} (x : Fin n → ℝ) :
    l2Norm x = ‖WithLp.toLp 2 x‖ := by
  rw [l2Norm, EuclideanSpace.norm_eq]
  simp [Real.norm_eq_abs]

@[fun_prop]
theorem continuous_l2Norm (n : ℕ) : Continuous (l2Norm (n := n)) := by
  unfold l2Norm
  fun_prop

/-- The standard `ℓ¹` norm on `Fin n → ℝ`: `‖x‖₁ = ∑ j, |x j|`. -/
def l1Norm {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ∑ j : Fin n, |x j|

theorem l1Norm_def {n : ℕ} (x : Fin n → ℝ) : l1Norm x = ∑ j : Fin n, |x j| := rfl

@[simp]
theorem l1Norm_zero (n : ℕ) : l1Norm (0 : Fin n → ℝ) = 0 := by
  simp [l1Norm]

theorem l1Norm_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ l1Norm x :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

@[simp]
theorem l1Norm_neg {n : ℕ} (x : Fin n → ℝ) : l1Norm (-x) = l1Norm x := by
  simp [l1Norm]

@[simp]
theorem l1Norm_smul {n : ℕ} (c : ℝ) (x : Fin n → ℝ) : l1Norm (c • x) = |c| * l1Norm x := by
  simp_rw [l1Norm, Pi.smul_apply, smul_eq_mul, abs_mul, Finset.mul_sum]

@[fun_prop]
theorem continuous_l1Norm (n : ℕ) : Continuous (l1Norm (n := n)) := by
  unfold l1Norm
  fun_prop

theorem l2Norm_le_l1Norm {n : ℕ} (x : Fin n → ℝ) : l2Norm x ≤ l1Norm x := by
  rw [l2Norm, l1Norm]
  refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, ?_⟩
  calc ∑ j : Fin n, x j ^ 2
      = ∑ j : Fin n, |x j| ^ 2 := by simp_rw [sq_abs]
    _ ≤ (∑ j : Fin n, |x j|) ^ 2 :=
        Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ abs_nonneg _

theorem l1Norm_le_sqrt_mul_l2Norm {n : ℕ} (x : Fin n → ℝ) :
    l1Norm x ≤ √(n : ℝ) * l2Norm x := by
  rw [l1Norm, l2Norm]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
    (fun _ ↦ (1 : ℝ)) (fun j ↦ |x j|)
  simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, one_mul, sq_abs] at hcs
  calc ∑ j : Fin n, |x j|
      = √((∑ j : Fin n, |x j|) ^ 2) :=
        (Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).symm
    _ ≤ √((n : ℝ) * ∑ j : Fin n, x j ^ 2) := Real.sqrt_le_sqrt hcs
    _ = √(n : ℝ) * √(∑ j : Fin n, x j ^ 2) := Real.sqrt_mul (Nat.cast_nonneg n) _

/-- A function `ϕ : (Fin n → ℝ) → ℂ` is `L`-Lipschitz in the `ℓ²` norm if
`‖ϕ x - ϕ y‖ ≤ L * l2Norm (x - y)` for all `x, y`. -/
def IsL2Lipschitz {n : ℕ} (L : ℝ) (ϕ : (Fin n → ℝ) → ℂ) : Prop :=
  ∀ x y : Fin n → ℝ, ‖ϕ x - ϕ y‖ ≤ L * l2Norm (x - y)

theorem isL2Lipschitz_iff {n : ℕ} (L : ℝ) (ϕ : (Fin n → ℝ) → ℂ) :
    IsL2Lipschitz L ϕ ↔ ∀ x y : Fin n → ℝ, ‖ϕ x - ϕ y‖ ≤ L * l2Norm (x - y) := Iff.rfl

theorem IsL2Lipschitz.continuous {n : ℕ} {L : ℝ} {ϕ : (Fin n → ℝ) → ℂ}
    (hϕ : IsL2Lipschitz L ϕ) : Continuous ϕ := by
  rw [Metric.continuous_iff]
  intro x ε hε
  have hL1 : 0 < max L 1 := by positivity
  refine ⟨ε / (max L 1 * ((n : ℝ) + 1)), by positivity, fun y hy ↦ ?_⟩
  rw [dist_comm] at hy
  rw [Complex.dist_eq]
  have hl1 : l1Norm (x - y) ≤ (n : ℝ) * dist x y := by
    rw [l1Norm]
    calc ∑ j : Fin n, |x j - y j|
        ≤ ∑ _j : Fin n, dist x y := Finset.sum_le_sum fun j _ ↦
          (Real.dist_eq (x j) (y j)).symm.trans_le (dist_le_pi_dist x y j)
      _ = (n : ℝ) * dist x y := by simp
  have hn_le : (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
  calc ‖ϕ y - ϕ x‖ = ‖ϕ x - ϕ y‖ := norm_sub_rev _ _
    _ ≤ L * l2Norm (x - y) := hϕ x y
    _ ≤ max L 1 * l1Norm (x - y) :=
        mul_le_mul (le_max_left L 1) (l2Norm_le_l1Norm (x - y)) (l2Norm_nonneg _) hL1.le
    _ ≤ max L 1 * (((n : ℝ) + 1) * dist x y) := by
        gcongr
        exact hl1.trans (mul_le_mul_of_nonneg_right hn_le dist_nonneg)
    _ = (max L 1 * ((n : ℝ) + 1)) * dist x y := by ring
    _ < (max L 1 * ((n : ℝ) + 1)) * (ε / (max L 1 * ((n : ℝ) + 1))) := by gcongr
    _ = ε := mul_div_cancel₀ _ (by positivity)

theorem IsL2Lipschitz.re {n : ℕ} {L : ℝ} {ϕ : (Fin n → ℝ) → ℂ} (hϕ : IsL2Lipschitz L ϕ) :
    IsL2Lipschitz L (fun x ↦ ((ϕ x).re : ℂ)) := fun x y ↦ by
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm (ϕ x - ϕ y)).trans (hϕ x y)

theorem IsL2Lipschitz.im {n : ℕ} {L : ℝ} {ϕ : (Fin n → ℝ) → ℂ} (hϕ : IsL2Lipschitz L ϕ) :
    IsL2Lipschitz L (fun x ↦ ((ϕ x).im : ℂ)) := fun x y ↦ by
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact (Complex.abs_im_le_norm (ϕ x - ϕ y)).trans (hϕ x y)

theorem IsL2Lipschitz.const_mul {n : ℕ} {L : ℝ} {ϕ : (Fin n → ℝ) → ℂ}
    (hϕ : IsL2Lipschitz L ϕ) (c : ℂ) :
    IsL2Lipschitz (‖c‖ * L) (fun x ↦ c * ϕ x) := fun x y ↦ by
  rw [← mul_sub, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hϕ x y) (norm_nonneg c)

theorem IsL2Lipschitz.neg {n : ℕ} {L : ℝ} {ϕ : (Fin n → ℝ) → ℂ} (hϕ : IsL2Lipschitz L ϕ) :
    IsL2Lipschitz L (fun x ↦ -ϕ x) := fun x y ↦ by
  simpa only [neg_sub_neg, norm_sub_rev] using hϕ x y

theorem IsL2Lipschitz.add {n : ℕ} {L₁ L₂ : ℝ} {ϕ₁ ϕ₂ : (Fin n → ℝ) → ℂ}
    (h₁ : IsL2Lipschitz L₁ ϕ₁) (h₂ : IsL2Lipschitz L₂ ϕ₂) :
    IsL2Lipschitz (L₁ + L₂) (fun x ↦ ϕ₁ x + ϕ₂ x) := fun x y ↦ by
  calc ‖(ϕ₁ x + ϕ₂ x) - (ϕ₁ y + ϕ₂ y)‖
      = ‖(ϕ₁ x - ϕ₁ y) + (ϕ₂ x - ϕ₂ y)‖ := by ring_nf
    _ ≤ ‖ϕ₁ x - ϕ₁ y‖ + ‖ϕ₂ x - ϕ₂ y‖ := norm_add_le _ _
    _ ≤ L₁ * l2Norm (x - y) + L₂ * l2Norm (x - y) := add_le_add (h₁ x y) (h₂ x y)
    _ = (L₁ + L₂) * l2Norm (x - y) := by ring

theorem IsL2Lipschitz.mono {n : ℕ} {L₁ L₂ : ℝ} {ϕ : (Fin n → ℝ) → ℂ}
    (hϕ : IsL2Lipschitz L₁ ϕ) (hL : L₁ ≤ L₂) : IsL2Lipschitz L₂ ϕ := fun x y ↦
  (hϕ x y).trans (mul_le_mul_of_nonneg_right hL (l2Norm_nonneg _))

/-- Bridge from `IsL2Lipschitz` on real-valued functions to Mathlib's `LipschitzWith` on
`EuclideanSpace ℝ (Fin n)`. -/
theorem lipschitzWith_euclidean_of_isL2Lipschitz {n : ℕ} {L : ℝ} (hL : 0 ≤ L)
    {f : (Fin n → ℝ) → ℝ} (hf : IsL2Lipschitz L (fun x ↦ (f x : ℂ))) :
    LipschitzWith (⟨L, hL⟩ : ℝ≥0) (fun x : EuclideanSpace ℝ (Fin n) ↦ f x.ofLp) := by
  let K : ℝ≥0 := ⟨L, hL⟩
  change LipschitzWith K (fun x : EuclideanSpace ℝ (Fin n) ↦ f x.ofLp)
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [Real.dist_eq, dist_eq_norm, show ‖x - y‖ = l2Norm (x.ofLp - y.ofLp) from
    (l2Norm_eq_euclideanNorm (x.ofLp - y.ofLp)).symm]
  have h := hf x.ofLp y.ofLp
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h
  exact h

/-- A function `ϕ : (Fin n → ℝ) → ℂ` is `L`-Lipschitz in the `ℓ¹` norm if
`‖ϕ x - ϕ y‖ ≤ L * l1Norm (x - y)` for all `x, y`. -/
def IsL1Lipschitz {n : ℕ} (L : ℝ) (ϕ : (Fin n → ℝ) → ℂ) : Prop :=
  ∀ x y : Fin n → ℝ, ‖ϕ x - ϕ y‖ ≤ L * l1Norm (x - y)

theorem isL1Lipschitz_iff {n : ℕ} (L : ℝ) (ϕ : (Fin n → ℝ) → ℂ) :
    IsL1Lipschitz L ϕ ↔ ∀ x y : Fin n → ℝ, ‖ϕ x - ϕ y‖ ≤ L * l1Norm (x - y) := Iff.rfl

theorem IsL1Lipschitz.continuous {n : ℕ} {L : ℝ} {ϕ : (Fin n → ℝ) → ℂ}
    (hϕ : IsL1Lipschitz L ϕ) : Continuous ϕ := by
  have hL2 : IsL2Lipschitz (max L 0 * √(n : ℝ)) ϕ := fun x y ↦
    (hϕ x y).trans ((mul_le_mul_of_nonneg_right (le_max_left L 0) (l1Norm_nonneg _)).trans
      (by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (l1Norm_le_sqrt_mul_l2Norm _) (le_max_right L 0)))
  exact hL2.continuous

theorem IsL1Lipschitz.re {n : ℕ} {L : ℝ} {ϕ : (Fin n → ℝ) → ℂ} (hϕ : IsL1Lipschitz L ϕ) :
    IsL1Lipschitz L (fun x ↦ ((ϕ x).re : ℂ)) := fun x y ↦ by
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm (ϕ x - ϕ y)).trans (hϕ x y)

theorem IsL1Lipschitz.im {n : ℕ} {L : ℝ} {ϕ : (Fin n → ℝ) → ℂ} (hϕ : IsL1Lipschitz L ϕ) :
    IsL1Lipschitz L (fun x ↦ ((ϕ x).im : ℂ)) := fun x y ↦ by
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact (Complex.abs_im_le_norm (ϕ x - ϕ y)).trans (hϕ x y)

theorem IsL1Lipschitz.const_mul {n : ℕ} {L : ℝ} {ϕ : (Fin n → ℝ) → ℂ}
    (hϕ : IsL1Lipschitz L ϕ) (c : ℂ) :
    IsL1Lipschitz (‖c‖ * L) (fun x ↦ c * ϕ x) := fun x y ↦ by
  rw [← mul_sub, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hϕ x y) (norm_nonneg c)

theorem IsL1Lipschitz.neg {n : ℕ} {L : ℝ} {ϕ : (Fin n → ℝ) → ℂ} (hϕ : IsL1Lipschitz L ϕ) :
    IsL1Lipschitz L (fun x ↦ -ϕ x) := fun x y ↦ by
  simpa only [neg_sub_neg, norm_sub_rev] using hϕ x y

theorem IsL1Lipschitz.add {n : ℕ} {L₁ L₂ : ℝ} {ϕ₁ ϕ₂ : (Fin n → ℝ) → ℂ}
    (h₁ : IsL1Lipschitz L₁ ϕ₁) (h₂ : IsL1Lipschitz L₂ ϕ₂) :
    IsL1Lipschitz (L₁ + L₂) (fun x ↦ ϕ₁ x + ϕ₂ x) := fun x y ↦ by
  calc ‖(ϕ₁ x + ϕ₂ x) - (ϕ₁ y + ϕ₂ y)‖
      = ‖(ϕ₁ x - ϕ₁ y) + (ϕ₂ x - ϕ₂ y)‖ := by ring_nf
    _ ≤ ‖ϕ₁ x - ϕ₁ y‖ + ‖ϕ₂ x - ϕ₂ y‖ := norm_add_le _ _
    _ ≤ L₁ * l1Norm (x - y) + L₂ * l1Norm (x - y) := add_le_add (h₁ x y) (h₂ x y)
    _ = (L₁ + L₂) * l1Norm (x - y) := by ring

theorem IsL1Lipschitz.mono {n : ℕ} {L₁ L₂ : ℝ} {ϕ : (Fin n → ℝ) → ℂ}
    (hϕ : IsL1Lipschitz L₁ ϕ) (hL : L₁ ≤ L₂) : IsL1Lipschitz L₂ ϕ := fun x y ↦
  (hϕ x y).trans (mul_le_mul_of_nonneg_right hL (l1Norm_nonneg _))

/-! ### Minimal coordinate-dependence set `J_ϕ` and dependency predicates -/

/-- The canonical minimal set `J_ϕ ⊆ Fin n` of coordinates on which `ϕ : (Fin n → ℝ) → β`
depends: `j ∈ coordSupport ϕ` iff changing coordinate `j` alone can change `ϕ`. -/
noncomputable def coordSupport {n : ℕ} {β : Type*} (ϕ : (Fin n → ℝ) → β) : Finset (Fin n) :=
  @Finset.filter (Fin n)
    (fun j ↦ ∃ x y : Fin n → ℝ, (∀ k ≠ j, x k = y k) ∧ ϕ x ≠ ϕ y)
    (Classical.decPred _) Finset.univ

theorem mem_coordSupport_iff {n : ℕ} {β : Type*} (ϕ : (Fin n → ℝ) → β) (j : Fin n) :
    j ∈ coordSupport ϕ ↔ ∃ x y : Fin n → ℝ, (∀ k ≠ j, x k = y k) ∧ ϕ x ≠ ϕ y := by
  simp [coordSupport]

/-- If `x` and `y` agree on all coordinates in `coordSupport ϕ`, then `ϕ x = ϕ y`. -/
theorem eq_of_eqOn_coordSupport {n : ℕ} {β : Type*} (ϕ : (Fin n → ℝ) → β)
    {x y : Fin n → ℝ} (hxy : ∀ j ∈ coordSupport ϕ, x j = y j) : ϕ x = ϕ y := by
  classical
  suffices h : ∀ (S : Finset (Fin n)) (z : Fin n → ℝ),
      (∀ j, j ∉ S → z j = y j) → (∀ j ∈ coordSupport ϕ, z j = y j) → ϕ z = ϕ y from
    h Finset.univ x (fun j hj ↦ (hj (Finset.mem_univ j)).elim) hxy
  intro S
  induction S using Finset.induction with
  | empty =>
      intro z hz _
      have : z = y := funext fun j ↦ hz j (Finset.notMem_empty j)
      rw [this]
  | insert a S ha ih =>
      intro z hz hsupp
      let z' : Fin n → ℝ := Function.update z a (y a)
      have hz'_eq : ϕ z = ϕ z' := by
        by_contra hne
        have ha_mem : a ∈ coordSupport ϕ :=
          (mem_coordSupport_iff ϕ a).mpr
            ⟨z, z', fun k hk ↦ (Function.update_of_ne hk (y a) z).symm, hne⟩
        have hza : z a = y a := hsupp a ha_mem
        have : z = z' := funext fun k ↦ by
          by_cases hk : k = a
          · subst hk; simp [z', hza]
          · simp [z', hk]
        exact hne (congrArg ϕ this)
      rw [hz'_eq]
      refine ih z' (fun j hj ↦ ?_) (fun j hj ↦ ?_)
      · by_cases hja : j = a
        · subst hja; simp [z']
        · simp only [z', Function.update_of_ne hja]
          exact hz j (fun hmem ↦ (Finset.mem_insert.mp hmem).elim hja hj)
      · by_cases hja : j = a
        · subst hja; simp [z']
        · simp only [z', Function.update_of_ne hja]
          exact hsupp j hj

/-- Minimality of `coordSupport ϕ`: if `ϕ` is invariant under changing coordinates outside `S`,
then `coordSupport ϕ ⊆ S`. -/
theorem coordSupport_subset_of_dependsOn {n : ℕ} {β : Type*} (ϕ : (Fin n → ℝ) → β)
    (S : Finset (Fin n)) (hS : ∀ x y : Fin n → ℝ, (∀ j ∈ S, x j = y j) → ϕ x = ϕ y) :
    coordSupport ϕ ⊆ S := by
  intro j hj
  by_contra hjS
  obtain ⟨x, y, hxy, hne⟩ := (mem_coordSupport_iff ϕ j).mp hj
  exact hne (hS x y fun k hk ↦ hxy k fun hkj ↦ hjS (hkj ▸ hk))

theorem coordSupport_comp_subset {n : ℕ} {β γ : Type*} (g : β → γ) (ϕ : (Fin n → ℝ) → β) :
    coordSupport (fun x ↦ g (ϕ x)) ⊆ coordSupport ϕ := by
  refine coordSupport_subset_of_dependsOn _ (coordSupport ϕ) fun x y hxy ↦ ?_
  rw [eq_of_eqOn_coordSupport ϕ hxy]

theorem coordSupport_const_mul_subset {n : ℕ} (c : ℂ) (ϕ : (Fin n → ℝ) → ℂ) :
    coordSupport (fun x ↦ c * ϕ x) ⊆ coordSupport ϕ :=
  coordSupport_comp_subset (c * ·) ϕ

theorem coordSupport_neg_eq {n : ℕ} {β : Type*} [InvolutiveNeg β] (ϕ : (Fin n → ℝ) → β) :
    coordSupport (fun x ↦ -ϕ x) = coordSupport ϕ := by
  ext j
  simp [mem_coordSupport_iff]

theorem coordSupport_add_subset {n : ℕ} {β : Type*} [Add β] (ϕ ψ : (Fin n → ℝ) → β) :
    coordSupport (fun x ↦ ϕ x + ψ x) ⊆ coordSupport ϕ ∪ coordSupport ψ := by
  refine coordSupport_subset_of_dependsOn _ (coordSupport ϕ ∪ coordSupport ψ) fun x y hxy ↦ ?_
  rw [eq_of_eqOn_coordSupport ϕ (fun j hj ↦ hxy j (Finset.mem_union_left _ hj)),
    eq_of_eqOn_coordSupport ψ (fun j hj ↦ hxy j (Finset.mem_union_right _ hj))]

theorem coordSupport_sum_subset {n : ℕ} {ι : Type*} (s : Finset ι)
    (ϕ : ι → (Fin n → ℝ) → ℂ) :
    coordSupport (fun x ↦ ∑ i ∈ s, ϕ i x) ⊆ s.biUnion (fun i ↦ coordSupport (ϕ i)) := by
  refine coordSupport_subset_of_dependsOn _ _ fun x y hxy ↦ Finset.sum_congr rfl fun i hi ↦ ?_
  exact eq_of_eqOn_coordSupport (ϕ i) fun j hj ↦
    hxy j (Finset.mem_biUnion.mpr ⟨i, hi, hj⟩)

/-- For an `L`-Lipschitz function in `ℓ²`, `‖ϕ x - ϕ y‖` is bounded by `L` times the `ℓ²` norm
restricted to `coordSupport ϕ`. -/
theorem norm_sub_le_of_isL2Lipschitz_coordSupport {n : ℕ} {L : ℝ} (hL : 0 ≤ L)
    {ϕ : (Fin n → ℝ) → ℂ} (hϕ : IsL2Lipschitz L ϕ) (x y : Fin n → ℝ) :
    ‖ϕ x - ϕ y‖ ≤ L * √(∑ j ∈ coordSupport ϕ, (x j - y j) ^ 2) := by
  classical
  let y' : Fin n → ℝ := fun j ↦ if j ∈ coordSupport ϕ then y j else x j
  have hy' : ϕ y = ϕ y' := eq_of_eqOn_coordSupport ϕ fun j hj ↦ by simp [y', hj]
  rw [hy']
  refine (hϕ x y').trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hL)
  have hterm : ∀ j : Fin n, (x - y') j ^ 2 =
      if j ∈ coordSupport ϕ then (x j - y j) ^ 2 else 0 := fun j ↦ by
    by_cases hj : j ∈ coordSupport ϕ <;> simp [y', hj]
  simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter]
  exact le_rfl

/-- For an `L`-Lipschitz function in `ℓ¹`, `‖ϕ x - ϕ y‖` is bounded by `L` times the `ℓ¹` norm
restricted to `coordSupport ϕ`. -/
theorem norm_sub_le_of_isL1Lipschitz_coordSupport {n : ℕ} {L : ℝ} (hL : 0 ≤ L)
    {ϕ : (Fin n → ℝ) → ℂ} (hϕ : IsL1Lipschitz L ϕ) (x y : Fin n → ℝ) :
    ‖ϕ x - ϕ y‖ ≤ L * ∑ j ∈ coordSupport ϕ, |x j - y j| := by
  classical
  let y' : Fin n → ℝ := fun j ↦ if j ∈ coordSupport ϕ then y j else x j
  have hy' : ϕ y = ϕ y' := eq_of_eqOn_coordSupport ϕ fun j hj ↦ by simp [y', hj]
  rw [hy']
  refine (hϕ x y').trans (mul_le_mul_of_nonneg_left ?_ hL)
  dsimp only [l1Norm]
  have hterm : ∀ j : Fin n, |(x - y') j| =
      if j ∈ coordSupport ϕ then |x j - y j| else 0 := fun j ↦ by
    by_cases hj : j ∈ coordSupport ϕ <;> simp [y', hj]
  simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter]
  exact le_rfl

/-- `ϕ` depends on at most `r` coordinates if `(coordSupport ϕ).card ≤ r`. -/
def DependsOnAtMost {n : ℕ} {β : Type*} (ϕ : (Fin n → ℝ) → β) (r : ℕ) : Prop :=
  (coordSupport ϕ).card ≤ r

@[simp]
theorem dependsOnAtMost_iff {n : ℕ} {β : Type*} (ϕ : (Fin n → ℝ) → β) (r : ℕ) :
    DependsOnAtMost ϕ r ↔ (coordSupport ϕ).card ≤ r := Iff.rfl

/-- Two functions `ϕ` and `ψ` share a coordinate if `coordSupport ϕ` and `coordSupport ψ` are
not disjoint. -/
def SharesCoord {n : ℕ} {β₁ β₂ : Type*} (ϕ : (Fin n → ℝ) → β₁) (ψ : (Fin n → ℝ) → β₂) : Prop :=
  ¬ Disjoint (coordSupport ϕ) (coordSupport ψ)

@[simp]
theorem sharesCoord_iff {n : ℕ} {β₁ β₂ : Type*}
    (ϕ : (Fin n → ℝ) → β₁) (ψ : (Fin n → ℝ) → β₂) :
    SharesCoord ϕ ψ ↔ ¬ Disjoint (coordSupport ϕ) (coordSupport ψ) := Iff.rfl

theorem SharesCoord.symm {n : ℕ} {β₁ β₂ : Type*}
    {ϕ : (Fin n → ℝ) → β₁} {ψ : (Fin n → ℝ) → β₂} (h : SharesCoord ϕ ψ) :
    SharesCoord ψ ϕ :=
  fun hdisj ↦ h hdisj.symm

/-! ### Coordinate splitting and subspace-embedding Fubini identities -/

/-- Homeomorphism splitting `Fin n → ℝ` into coordinates in `J` (`{j : Fin n // j ∈ J}`) and
complementary coordinates (`{j : Fin n // j ∉ J}`). -/
def splitCoord {n : ℕ} (J : Finset (Fin n)) :
    (Fin n → ℝ) ≃ₜ ({j : Fin n // j ∈ J} → ℝ) × ({j : Fin n // j ∉ J} → ℝ) where
  toFun x := (fun j ↦ x j.1, fun j ↦ x j.1)
  invFun p j := if hj : j ∈ J then p.1 ⟨j, hj⟩ else p.2 ⟨j, hj⟩
  left_inv x := by
    ext j
    dsimp only
    split_ifs <;> rfl
  right_inv p := by
    ext j
    · simp [j.2]
    · simp [j.2]
  continuous_toFun := by fun_prop
  continuous_invFun := by
    rw [continuous_pi_iff]
    intro j
    by_cases hj : j ∈ J
    · let j' : {j : Fin n // j ∈ J} := ⟨j, hj⟩
      have hsub : (fun p : ({j : Fin n // j ∈ J} → ℝ) × ({j : Fin n // j ∉ J} → ℝ) ↦
          if h : j ∈ J then p.1 ⟨j, h⟩ else p.2 ⟨j, h⟩) = fun p ↦ p.1 j' :=
        funext fun p ↦ by simp [j', hj]
      rw [hsub]
      exact (continuous_apply j').comp continuous_fst
    · let j' : {j : Fin n // j ∉ J} := ⟨j, hj⟩
      have hsub : (fun p : ({j : Fin n // j ∈ J} → ℝ) × ({j : Fin n // j ∉ J} → ℝ) ↦
          if h : j ∈ J then p.1 ⟨j, h⟩ else p.2 ⟨j, h⟩) = fun p ↦ p.2 j' :=
        funext fun p ↦ by simp [j', hj]
      rw [hsub]
      exact (continuous_apply j').comp continuous_snd

@[simp]
theorem splitCoord_fst {n : ℕ} (J : Finset (Fin n)) (x : Fin n → ℝ)
    (j : {j : Fin n // j ∈ J}) :
    (splitCoord J x).1 j = x j.1 := rfl

@[simp]
theorem splitCoord_snd {n : ℕ} (J : Finset (Fin n)) (x : Fin n → ℝ)
    (j : {j : Fin n // j ∉ J}) :
    (splitCoord J x).2 j = x j.1 := rfl

@[simp]
theorem splitCoord_symm_of_mem {n : ℕ} (J : Finset (Fin n))
    (p : ({j : Fin n // j ∈ J} → ℝ) × ({j : Fin n // j ∉ J} → ℝ))
    {j : Fin n} (hj : j ∈ J) :
    (splitCoord J).symm p j = p.1 ⟨j, hj⟩ := by
  simp [splitCoord, hj]

@[simp]
theorem splitCoord_symm_of_notMem {n : ℕ} (J : Finset (Fin n))
    (p : ({j : Fin n // j ∈ J} → ℝ) × ({j : Fin n // j ∉ J} → ℝ))
    {j : Fin n} (hj : j ∉ J) :
    (splitCoord J).symm p j = p.2 ⟨j, hj⟩ := by
  simp [splitCoord, hj]

/-- Restriction of `ϕ : (Fin n → ℝ) → β` obtained by fixing the `J`-coordinates to `xJ` and
varying the complementary coordinates. -/
def restrictOnCoord {n : ℕ} {β : Type*} (J : Finset (Fin n))
    (ϕ : (Fin n → ℝ) → β) (xJ : {j : Fin n // j ∈ J} → ℝ)
    (xJc : {j : Fin n // j ∉ J} → ℝ) : β :=
  ϕ ((splitCoord J).symm (xJ, xJc))

theorem restrictOnCoord_def {n : ℕ} {β : Type*} (J : Finset (Fin n))
    (ϕ : (Fin n → ℝ) → β) (xJ : {j : Fin n // j ∈ J} → ℝ)
    (xJc : {j : Fin n // j ∉ J} → ℝ) :
    restrictOnCoord J ϕ xJ xJc = ϕ ((splitCoord J).symm (xJ, xJc)) := rfl

/-- `splitCoord J` is measure-preserving between `Measure.pi (fun _ : Fin n ↦ ν)` and the binary
product `(Measure.pi fun _ : {j // j ∈ J} ↦ ν).prod (Measure.pi fun _ : {j // j ∉ J} ↦ ν)`. -/
theorem measurePreserving_splitCoord {n : ℕ} (J : Finset (Fin n)) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] :
    MeasurePreserving (splitCoord J)
      (Measure.pi fun _ : Fin n ↦ ν)
      ((Measure.pi fun _ : {j : Fin n // j ∈ J} ↦ ν).prod
        (Measure.pi fun _ : {j : Fin n // j ∉ J} ↦ ν)) := by
  let p : Fin n → Prop := fun j ↦ j ∈ J
  have hmp := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin n ↦ ν) p
  have hft : Subtype.fintype p = Finset.Subtype.fintype J := Subsingleton.elim _ _
  have hfun : (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n ↦ ℝ) p : (Fin n → ℝ) →
      ({j : Fin n // j ∈ J} → ℝ) × ({j : Fin n // j ∉ J} → ℝ)) = splitCoord J := by
    ext x j <;> rfl
  rw [← hfun]
  convert hmp using 3

/-- Fubini theorem for `Measure.pi` over `Fin n` split into `J` and `Jᶜ` (integrating `Jᶜ` first,
then `J`). -/
theorem integral_pi_splitCoord {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : Finset (Fin n)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {f : (Fin n → ℝ) → E} (hf : Integrable f (Measure.pi fun _ : Fin n ↦ ν)) :
    ∫ x, f x ∂(Measure.pi fun _ : Fin n ↦ ν) =
      ∫ xJ : {j : Fin n // j ∈ J} → ℝ,
        (∫ xJc : {j : Fin n // j ∉ J} → ℝ,
          f ((splitCoord J).symm (xJ, xJc)) ∂(Measure.pi fun _ ↦ ν))
        ∂(Measure.pi fun _ ↦ ν) := by
  have hmp := (measurePreserving_splitCoord J ν).symm (splitCoord J).toMeasurableEquiv
  have hint : Integrable
      (fun p : ({j : Fin n // j ∈ J} → ℝ) × ({j : Fin n // j ∉ J} → ℝ) ↦
        f ((splitCoord J).symm p))
      ((Measure.pi fun _ : {j : Fin n // j ∈ J} ↦ ν).prod
        (Measure.pi fun _ : {j : Fin n // j ∉ J} ↦ ν)) :=
    hmp.integrable_comp_of_integrable hf
  calc ∫ x, f x ∂(Measure.pi fun _ : Fin n ↦ ν)
      = ∫ p, f ((splitCoord J).symm p)
          ∂((Measure.pi fun _ : {j : Fin n // j ∈ J} ↦ ν).prod
            (Measure.pi fun _ : {j : Fin n // j ∉ J} ↦ ν)) :=
        (hmp.integral_comp' f).symm
    _ = ∫ xJ : {j : Fin n // j ∈ J} → ℝ,
          (∫ xJc : {j : Fin n // j ∉ J} → ℝ,
            f ((splitCoord J).symm (xJ, xJc)) ∂(Measure.pi fun _ ↦ ν))
          ∂(Measure.pi fun _ ↦ ν) :=
        integral_prod _ hint

/-- Swapped Fubini theorem for `Measure.pi` over `Fin n` split into `J` and `Jᶜ` (integrating `J`
first, then `Jᶜ`). -/
theorem integral_pi_splitCoord_symm {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : Finset (Fin n)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {f : (Fin n → ℝ) → E} (hf : Integrable f (Measure.pi fun _ : Fin n ↦ ν)) :
    ∫ x, f x ∂(Measure.pi fun _ : Fin n ↦ ν) =
      ∫ xJc : {j : Fin n // j ∉ J} → ℝ,
        (∫ xJ : {j : Fin n // j ∈ J} → ℝ,
          f ((splitCoord J).symm (xJ, xJc)) ∂(Measure.pi fun _ ↦ ν))
        ∂(Measure.pi fun _ ↦ ν) := by
  have hmp := (measurePreserving_splitCoord J ν).symm (splitCoord J).toMeasurableEquiv
  have hint : Integrable
      (fun p : ({j : Fin n // j ∈ J} → ℝ) × ({j : Fin n // j ∉ J} → ℝ) ↦
        f ((splitCoord J).symm p))
      ((Measure.pi fun _ : {j : Fin n // j ∈ J} ↦ ν).prod
        (Measure.pi fun _ : {j : Fin n // j ∉ J} ↦ ν)) :=
    hmp.integrable_comp_of_integrable hf
  calc ∫ x, f x ∂(Measure.pi fun _ : Fin n ↦ ν)
      = ∫ p, f ((splitCoord J).symm p)
          ∂((Measure.pi fun _ : {j : Fin n // j ∈ J} ↦ ν).prod
            (Measure.pi fun _ : {j : Fin n // j ∉ J} ↦ ν)) :=
        (hmp.integral_comp' f).symm
    _ = ∫ xJc : {j : Fin n // j ∉ J} → ℝ,
          (∫ xJ : {j : Fin n // j ∈ J} → ℝ,
            f ((splitCoord J).symm (xJ, xJc)) ∂(Measure.pi fun _ ↦ ν))
          ∂(Measure.pi fun _ ↦ ν) :=
        integral_prod_symm _ hint

/-- Extend a vector `u : Fin r → ℝ` to `Fin n → ℝ` along an embedding
`e : {j : Fin n // j ∈ J} ↪ Fin r` (padding outside `J` with `0`). -/
def liftFromEmbedding {n r : ℕ} (J : Finset (Fin n))
    (e : {j : Fin n // j ∈ J} ↪ Fin r) (u : Fin r → ℝ) : Fin n → ℝ :=
  fun j ↦ if hj : j ∈ J then u (e ⟨j, hj⟩) else 0

theorem liftFromEmbedding_of_mem {n r : ℕ} (J : Finset (Fin n))
    (e : {j : Fin n // j ∈ J} ↪ Fin r) (u : Fin r → ℝ) {j : Fin n} (hj : j ∈ J) :
    liftFromEmbedding J e u j = u (e ⟨j, hj⟩) := by
  simp [liftFromEmbedding, hj]

theorem isL1Lipschitz_liftFromEmbedding {n r : ℕ} (J : Finset (Fin n))
    (e : {j : Fin n // j ∈ J} ↪ Fin r) {L : ℝ} (hL : 0 ≤ L)
    {ϕ : (Fin n → ℝ) → ℂ} (hϕ : IsL1Lipschitz L ϕ) :
    IsL1Lipschitz L (fun u : Fin r → ℝ ↦ ϕ (liftFromEmbedding J e u)) := by
  intro u v
  refine (hϕ _ _).trans (mul_le_mul_of_nonneg_left ?_ hL)
  have hsum_n : l1Norm (liftFromEmbedding J e u - liftFromEmbedding J e v) =
      ∑ j : {j : Fin n // j ∈ J}, |u (e j) - v (e j)| := by
    rw [l1Norm, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n ↦ j ∈ J)]
    have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j ∉ J),
        |(liftFromEmbedding J e u - liftFromEmbedding J e v) j| = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        simp [liftFromEmbedding, (Finset.mem_filter.mp hj).2]
    rw [hzero, add_zero, Finset.filter_univ_mem J, ← Finset.sum_coe_sort J]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [liftFromEmbedding, j.2]
  rw [hsum_n, ← Finset.sum_image (f := fun k : Fin r ↦ |u k - v k|)
    (fun a _ b _ hab ↦ e.injective hab)]
  exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ abs_nonneg _

private lemma integral_prod_fst {A B E : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μA : Measure A) (μB : Measure B) [IsProbabilityMeasure μA] [IsProbabilityMeasure μB]
    (g : A → E) :
    ∫ p : A × B, g p.1 ∂(μA.prod μB) = ∫ a : A, g a ∂μA := by
  have hmp : MeasurePreserving Prod.fst (μA.prod μB) μA := measurePreserving_fst
  by_cases hg : AEStronglyMeasurable g μA
  · have him := integral_map hmp.measurable.aemeasurable (hmp.map_eq.symm ▸ hg)
    rw [hmp.map_eq] at him
    exact him.symm
  · have hgm : ¬ AEStronglyMeasurable (fun p : A × B ↦ g p.1) (μA.prod μB) := by
      intro h
      have hswap := h.comp_measurePreserving Measure.measurePreserving_swap
      obtain ⟨b₀, hb₀⟩ := (Measure.ae_ae_of_ae_prod hswap.ae_eq_mk).exists
      exact hg ⟨_, hswap.stronglyMeasurable_mk.comp_measurable measurable_prodMk_left, hb₀⟩
    rw [integral_non_aestronglyMeasurable hgm, integral_non_aestronglyMeasurable hg]

private lemma integral_prod_snd {A B E : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μA : Measure A) (μB : Measure B) [IsProbabilityMeasure μA] [IsProbabilityMeasure μB]
    (g : B → E) :
    ∫ p : A × B, g p.2 ∂(μA.prod μB) = ∫ b : B, g b ∂μB := by
  have hmp : MeasurePreserving Prod.snd (μA.prod μB) μB := measurePreserving_snd
  by_cases hg : AEStronglyMeasurable g μB
  · have him := integral_map hmp.measurable.aemeasurable (hmp.map_eq.symm ▸ hg)
    rw [hmp.map_eq] at him
    exact him.symm
  · have hgm : ¬ AEStronglyMeasurable (fun p : A × B ↦ g p.2) (μA.prod μB) := by
      intro h
      obtain ⟨a₀, ha₀⟩ := (Measure.ae_ae_of_ae_prod h.ae_eq_mk).exists
      exact hg ⟨_, h.stronglyMeasurable_mk.comp_measurable measurable_prodMk_left, ha₀⟩
    rw [integral_non_aestronglyMeasurable hgm, integral_non_aestronglyMeasurable hg]

/-- If `coordSupport f ⊆ J` and `e : {j : Fin n // j ∈ J} ↪ Fin r`, integrating `f` against
`Measure.pi` on `Fin n` equals integrating `u ↦ f (liftFromEmbedding J e u)` against `Measure.pi`
on `Fin r`. -/
theorem integral_pi_eq_of_coordSupport_subset {n r : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (J : Finset (Fin n)) (e : {j : Fin n // j ∈ J} ↪ Fin r) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (f : (Fin n → ℝ) → E) (hsupp : coordSupport f ⊆ J) :
    ∫ x, f x ∂(Measure.pi fun _ : Fin n ↦ ν) =
      ∫ u, f (liftFromEmbedding J e u) ∂(Measure.pi fun _ : Fin r ↦ ν) := by
  classical
  let μn : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ ν
  let μr : Measure (Fin r → ℝ) := Measure.pi fun _ : Fin r ↦ ν
  let μJ : Measure ({j : Fin n // j ∈ J} → ℝ) := Measure.pi fun _ : {j : Fin n // j ∈ J} ↦ ν
  let μJc : Measure ({j : Fin n // j ∉ J} → ℝ) := Measure.pi fun _ : {j : Fin n // j ∉ J} ↦ ν
  let K : Finset (Fin r) := Finset.univ.image e
  let μK : Measure ({k : Fin r // k ∈ K} → ℝ) := Measure.pi fun _ : {k : Fin r // k ∈ K} ↦ ν
  let μKc : Measure ({k : Fin r // k ∉ K} → ℝ) := Measure.pi fun _ : {k : Fin r // k ∉ K} ↦ ν
  have hK_iff : ∀ k : Fin r, k ∈ K ↔ ∃ j : {j : Fin n // j ∈ J}, e j = k := fun k ↦ by simp [K]
  let eEquiv : {j : Fin n // j ∈ J} ≃ {k : Fin r // k ∈ K} :=
    { toFun := fun j ↦ ⟨e j, (hK_iff (e j)).mpr ⟨j, rfl⟩⟩
      invFun := fun k ↦ Classical.choose ((hK_iff k.1).mp k.2)
      left_inv := fun j ↦
        e.injective (Classical.choose_spec (show ∃ j' : {j // j ∈ J}, e j' = e j from ⟨j, rfl⟩))
      right_inv := fun k ↦ Subtype.ext (Classical.choose_spec ((hK_iff k.1).mp k.2)) }
  let g : ({j : Fin n // j ∈ J} → ℝ) → E := fun y ↦ f ((splitCoord J).symm (y, 0))
  have hmpJ := (measurePreserving_splitCoord J ν).symm (splitCoord J).toMeasurableEquiv
  have hmpK := (measurePreserving_splitCoord K ν).symm (splitCoord K).toMeasurableEquiv
  let eqJK : ({j : Fin n // j ∈ J} → ℝ) ≃ᵐ ({k : Fin r // k ∈ K} → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) eEquiv
  have hmpJK : MeasurePreserving eqJK μJ μK :=
    measurePreserving_piCongrLeft (fun _ : {k : Fin r // k ∈ K} ↦ ν) eEquiv
  have hLHS1 : ∫ x, f x ∂μn = ∫ p : ({j : Fin n // j ∈ J} → ℝ) × ({j : Fin n // j ∉ J} → ℝ),
      g p.1 ∂(μJ.prod μJc) := by
    rw [← hmpJ.integral_comp' f]
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    exact eq_of_eqOn_coordSupport f fun j hj ↦ by simp [splitCoord_symm_of_mem J _ (hsupp hj)]
  have hLHS2 : ∫ p : ({j : Fin n // j ∈ J} → ℝ) × ({j : Fin n // j ∉ J} → ℝ),
      g p.1 ∂(μJ.prod μJc) = ∫ y, g y ∂μJ :=
    integral_prod_fst μJ μJc g
  have hRHS1 : ∫ u, f (liftFromEmbedding J e u) ∂μr =
      ∫ q : ({k : Fin r // k ∈ K} → ℝ) × ({k : Fin r // k ∉ K} → ℝ),
        g (eqJK.symm q.1) ∂(μK.prod μKc) := by
    rw [← hmpK.integral_comp' (fun u ↦ f (liftFromEmbedding J e u))]
    refine integral_congr_ae (.of_forall fun q ↦ ?_)
    change f (liftFromEmbedding J e ((splitCoord K).symm q)) =
      f ((splitCoord J).symm (eqJK.symm q.1, 0))
    refine eq_of_eqOn_coordSupport f fun j hj ↦ ?_
    have hjJ : j ∈ J := hsupp hj
    have heK : e ⟨j, hjJ⟩ ∈ K := (hK_iff (e ⟨j, hjJ⟩)).mpr ⟨⟨j, hjJ⟩, rfl⟩
    have heq_j : eqJK.symm q.1 ⟨j, hjJ⟩ = q.1 ⟨e ⟨j, hjJ⟩, heK⟩ :=
      Equiv.piCongrLeft_symm_apply (fun _ ↦ ℝ) eEquiv q.1 ⟨j, hjJ⟩
    rw [splitCoord_symm_of_mem J _ hjJ, liftFromEmbedding_of_mem J e _ hjJ,
      splitCoord_symm_of_mem K _ heK]
    exact heq_j.symm
  have hRHS2 : ∫ q : ({k : Fin r // k ∈ K} → ℝ) × ({k : Fin r // k ∉ K} → ℝ),
      g (eqJK.symm q.1) ∂(μK.prod μKc) = ∫ z, g (eqJK.symm z) ∂μK :=
    integral_prod_fst μK μKc (fun z ↦ g (eqJK.symm z))
  have hRHS3 : ∫ z, g (eqJK.symm z) ∂μK = ∫ y, g y ∂μJ := by
    rw [← hmpJK.integral_comp' (fun z ↦ g (eqJK.symm z))]
    simp
  exact hLHS1.trans (hLHS2.trans (hRHS3.symm.trans (hRHS2.symm.trans hRHS1.symm)))

/-! ### Exponential integrability under Gaussian and Laplace product measures -/

/-- For any `t : ℝ`, `exp (t * l2Norm x)` is integrable under `stdGaussianPi n`. -/
theorem integrable_exp_mul_l2Norm_stdGaussianPi (n : ℕ) (t : ℝ) :
    Integrable (fun x : Fin n → ℝ ↦ Real.exp (t * l2Norm x)) (stdGaussianPi n) := by
  have h1d : Integrable (fun y : ℝ ↦ Real.exp (|t| * |y|)) (gaussianReal 0 1) := by
    have hdom : Integrable (fun y : ℝ ↦ Real.exp (|t| * y) + Real.exp (-|t| * y))
        (gaussianReal 0 1) :=
      (ProbabilityTheory.integrable_exp_mul_gaussianReal |t|).add
        (ProbabilityTheory.integrable_exp_mul_gaussianReal (-|t|))
    refine hdom.mono' (by fun_prop) (.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    rcases le_total 0 y with hy | hy
    · rw [abs_of_nonneg hy]
      linarith [(Real.exp_pos (-|t| * y)).le]
    · rw [abs_of_nonpos hy, mul_neg, neg_mul]
      linarith [(Real.exp_pos (|t| * y)).le]
  have hprod : Integrable (fun x : Fin n → ℝ ↦ ∏ j : Fin n, Real.exp (|t| * |x j|))
      (stdGaussianPi n) := by
    rw [stdGaussianPi_def]
    exact Integrable.fintype_prod fun _ ↦ h1d
  refine hprod.mono' (by fun_prop) (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_sum, ← Finset.mul_sum, ← l1Norm_def]
  refine Real.exp_le_exp.mpr ?_
  calc t * l2Norm x ≤ |t * l2Norm x| := le_abs_self _
    _ = |t| * |l2Norm x| := abs_mul _ _
    _ = |t| * l2Norm x := by rw [abs_of_nonneg (l2Norm_nonneg x)]
    _ ≤ |t| * l1Norm x := mul_le_mul_of_nonneg_left (l2Norm_le_l1Norm x) (abs_nonneg t)

/-- Any `L`-Lipschitz complex function in `ℓ²` has integrable exponential under
`stdGaussianPi n`. -/
theorem integrable_exp_of_isL2Lipschitz {n : ℕ} {L : ℝ}
    {f : (Fin n → ℝ) → ℂ} (hf : IsL2Lipschitz L f) :
    Integrable (fun x ↦ Complex.exp (f x)) (stdGaussianPi n) := by
  have hint_dom : Integrable (fun x ↦ Real.exp ‖f 0‖ * Real.exp (L * l2Norm x))
      (stdGaussianPi n) :=
    (integrable_exp_mul_l2Norm_stdGaussianPi n L).const_mul _
  refine hint_dom.mono' (Complex.continuous_exp.comp hf.continuous).aestronglyMeasurable
    (.of_forall fun x ↦ ?_)
  rw [Complex.norm_exp]
  have hre : (f x).re ≤ ‖f 0‖ + L * l2Norm x := by
    calc (f x).re ≤ ‖f x‖ := Complex.re_le_norm (f x)
      _ = ‖f 0 + (f x - f 0)‖ := by ring_nf
      _ ≤ ‖f 0‖ + ‖f x - f 0‖ := norm_add_le _ _
      _ ≤ ‖f 0‖ + L * l2Norm (x - 0) := add_le_add (le_refl _) (hf x 0)
      _ = ‖f 0‖ + L * l2Norm x := by simp
  calc Real.exp (f x).re
      ≤ Real.exp (‖f 0‖ + L * l2Norm x) := Real.exp_le_exp.mpr hre
    _ = Real.exp ‖f 0‖ * Real.exp (L * l2Norm x) := Real.exp_add _ _

/-- For `t < 1`, `exp (t * l1Norm x)` is integrable under `stdExponentialPi n`. -/
theorem integrable_exp_mul_l1Norm_stdExponentialPi (n : ℕ) {t : ℝ} (ht : t < 1) :
    Integrable (fun x : Fin n → ℝ ↦ Real.exp (t * l1Norm x)) (stdExponentialPi n) := by
  have hprob : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure zero_lt_one 0
  have h1d : Integrable (fun y : ℝ ↦ Real.exp (t * |y|))
      (TauCeti.Probability.laplaceMeasure 0 1) := by
    rw [TauCeti.Probability.integrable_laplaceMeasure_iff]
    simp only [smul_eq_mul]
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    have hIic : IntegrableOn
        (fun y : ℝ ↦ TauCeti.Probability.laplacePDFReal 0 1 y * Real.exp (t * |y|)) (Iic 0) := by
      refine IntegrableOn.congr_fun
        ((integrableOn_exp_mul_Iic (show (0 : ℝ) < 1 - t by linarith) 0).const_mul (1 / 2 : ℝ))
        (fun y (hy : y ≤ 0) ↦ ?_) measurableSet_Iic
      rw [TauCeti.Probability.laplacePDFReal_of_pos zero_lt_one, sub_zero, abs_of_nonpos hy,
        mul_assoc, ← Real.exp_add]
      norm_num
      ring
    have hIoi : IntegrableOn
        (fun y : ℝ ↦ TauCeti.Probability.laplacePDFReal 0 1 y * Real.exp (t * |y|)) (Ioi 0) := by
      refine IntegrableOn.congr_fun
        ((integrableOn_exp_mul_Ioi (show t - 1 < (0 : ℝ) by linarith) 0).const_mul (1 / 2 : ℝ))
        (fun y (hy : 0 < y) ↦ ?_) measurableSet_Ioi
      rw [TauCeti.Probability.laplacePDFReal_of_pos zero_lt_one, sub_zero, abs_of_pos hy,
        mul_assoc, ← Real.exp_add]
      norm_num
      ring
    exact hIic.union hIoi
  have hprod : Integrable (fun x : Fin n → ℝ ↦ ∏ j : Fin n, Real.exp (t * |x j|))
      (stdExponentialPi n) := by
    rw [stdExponentialPi_def]
    exact Integrable.fintype_prod fun _ ↦ h1d
  refine hprod.congr (.of_forall fun x ↦ ?_)
  dsimp only
  rw [l1Norm_def, Finset.mul_sum, Real.exp_sum]

/-- Any `L`-Lipschitz complex function in `ℓ¹` with `L < 1` has integrable exponential under
`stdExponentialPi n`. -/
theorem integrable_exp_of_isL1Lipschitz {n : ℕ} {L : ℝ} (hL1 : L < 1)
    {f : (Fin n → ℝ) → ℂ} (hf : IsL1Lipschitz L f) :
    Integrable (fun x ↦ Complex.exp (f x)) (stdExponentialPi n) := by
  have hint_dom : Integrable (fun x ↦ Real.exp ‖f 0‖ * Real.exp (L * l1Norm x))
      (stdExponentialPi n) :=
    (integrable_exp_mul_l1Norm_stdExponentialPi n hL1).const_mul _
  refine hint_dom.mono' (Complex.continuous_exp.comp hf.continuous).aestronglyMeasurable
    (.of_forall fun x ↦ ?_)
  rw [Complex.norm_exp]
  have hre : (f x).re ≤ ‖f 0‖ + L * l1Norm x := by
    calc (f x).re ≤ ‖f x‖ := Complex.re_le_norm (f x)
      _ = ‖f 0 + (f x - f 0)‖ := by ring_nf
      _ ≤ ‖f 0‖ + ‖f x - f 0‖ := norm_add_le _ _
      _ ≤ ‖f 0‖ + L * l1Norm (x - 0) := add_le_add (le_refl _) (hf x 0)
      _ = ‖f 0‖ + L * l1Norm x := by simp
  calc Real.exp (f x).re
      ≤ Real.exp (‖f 0‖ + L * l1Norm x) := Real.exp_le_exp.mpr hre
    _ = Real.exp ‖f 0‖ * Real.exp (L * l1Norm x) := Real.exp_add _ _

/-! ### Additional Lipschitz, coordinate-restriction, ODE, and phase-cancellation helpers -/

theorem isL2Lipschitz_const {n : ℕ} (c : ℂ) :
    IsL2Lipschitz 0 (fun _ : Fin n → ℝ ↦ c) := fun x y ↦ by
  simp

theorem IsL2Lipschitz.sub {n : ℕ} {L₁ L₂ : ℝ} {ϕ₁ ϕ₂ : (Fin n → ℝ) → ℂ}
    (h₁ : IsL2Lipschitz L₁ ϕ₁) (h₂ : IsL2Lipschitz L₂ ϕ₂) :
    IsL2Lipschitz (L₁ + L₂) (fun x ↦ ϕ₁ x - ϕ₂ x) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

theorem IsL2Lipschitz.sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (L : ι → ℝ) (ϕ : ι → (Fin n → ℝ) → ℂ)
    (h : ∀ i ∈ s, IsL2Lipschitz (L i) (ϕ i)) :
    IsL2Lipschitz (∑ i ∈ s, L i) (fun x ↦ ∑ i ∈ s, ϕ i x) := by
  classical
  induction s using Finset.induction with
  | empty =>
      simp [isL2Lipschitz_const]
  | @insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact (h i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

theorem IsL2Lipschitz.convexCombo {n : ℕ} {L : ℝ} {ϕ₁ ϕ₂ : (Fin n → ℝ) → ℂ}
    (h₁ : IsL2Lipschitz L ϕ₁) (h₂ : IsL2Lipschitz L ϕ₂) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    IsL2Lipschitz L (fun x ↦ ((1 - s : ℝ) : ℂ) * ϕ₁ x + (s : ℂ) * ϕ₂ x) := by
  have h1s : 0 ≤ 1 - s := by linarith
  have hsum : ‖((1 - s : ℝ) : ℂ)‖ * L + ‖(s : ℂ)‖ * L = L := by
    rw [Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg h1s, Real.norm_of_nonneg hs0]
    ring
  convert (h₁.const_mul ((1 - s : ℝ) : ℂ)).add (h₂.const_mul (s : ℂ)) using 1
  exact hsum.symm

theorem isL1Lipschitz_const {n : ℕ} (c : ℂ) :
    IsL1Lipschitz 0 (fun _ : Fin n → ℝ ↦ c) := fun x y ↦ by
  simp

theorem IsL1Lipschitz.sub {n : ℕ} {L₁ L₂ : ℝ} {ϕ₁ ϕ₂ : (Fin n → ℝ) → ℂ}
    (h₁ : IsL1Lipschitz L₁ ϕ₁) (h₂ : IsL1Lipschitz L₂ ϕ₂) :
    IsL1Lipschitz (L₁ + L₂) (fun x ↦ ϕ₁ x - ϕ₂ x) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

theorem IsL1Lipschitz.sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (L : ι → ℝ) (ϕ : ι → (Fin n → ℝ) → ℂ)
    (h : ∀ i ∈ s, IsL1Lipschitz (L i) (ϕ i)) :
    IsL1Lipschitz (∑ i ∈ s, L i) (fun x ↦ ∑ i ∈ s, ϕ i x) := by
  classical
  induction s using Finset.induction with
  | empty =>
      simp [isL1Lipschitz_const]
  | @insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact (h i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

theorem IsL1Lipschitz.convexCombo {n : ℕ} {L : ℝ} {ϕ₁ ϕ₂ : (Fin n → ℝ) → ℂ}
    (h₁ : IsL1Lipschitz L ϕ₁) (h₂ : IsL1Lipschitz L ϕ₂) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    IsL1Lipschitz L (fun x ↦ ((1 - s : ℝ) : ℂ) * ϕ₁ x + (s : ℂ) * ϕ₂ x) := by
  have h1s : 0 ≤ 1 - s := by linarith
  have hsum : ‖((1 - s : ℝ) : ℂ)‖ * L + ‖(s : ℂ)‖ * L = L := by
    rw [Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg h1s, Real.norm_of_nonneg hs0]
    ring
  convert (h₁.const_mul ((1 - s : ℝ) : ℂ)).add (h₂.const_mul (s : ℂ)) using 1
  exact hsum.symm

/-- Fix the coordinates of `ϕ : (Fin n → ℝ) → β` in `J` to `xJ`, leaving the remaining
coordinates free as a function on `Fin n → ℝ`. -/
def fixCoords {n : ℕ} {β : Type*} (J : Finset (Fin n)) (ϕ : (Fin n → ℝ) → β)
    (xJ : {j : Fin n // j ∈ J} → ℝ) (y : Fin n → ℝ) : β :=
  ϕ (fun j ↦ if hj : j ∈ J then xJ ⟨j, hj⟩ else y j)

theorem fixCoords_def {n : ℕ} {β : Type*} (J : Finset (Fin n)) (ϕ : (Fin n → ℝ) → β)
    (xJ : {j : Fin n // j ∈ J} → ℝ) (y : Fin n → ℝ) :
    fixCoords J ϕ xJ y = ϕ (fun j ↦ if hj : j ∈ J then xJ ⟨j, hj⟩ else y j) := rfl

theorem coordSupport_fixCoords_subset {n : ℕ} {β : Type*} (J : Finset (Fin n))
    (ϕ : (Fin n → ℝ) → β) (xJ : {j : Fin n // j ∈ J} → ℝ) :
    coordSupport (fixCoords J ϕ xJ) ⊆ coordSupport ϕ \ J := by
  refine coordSupport_subset_of_dependsOn _ (coordSupport ϕ \ J) fun y₁ y₂ hy ↦ ?_
  refine eq_of_eqOn_coordSupport ϕ fun j hj ↦ ?_
  by_cases hjJ : j ∈ J
  · simp [hjJ]
  · simp only [hjJ, ↓reduceDIte]
    exact hy j (Finset.mem_sdiff.mpr ⟨hj, hjJ⟩)

theorem fixCoords_eq_self_of_disjoint {n : ℕ} {β : Type*} (J : Finset (Fin n))
    (ϕ : (Fin n → ℝ) → β) (xJ : {j : Fin n // j ∈ J} → ℝ)
    (hdisj : Disjoint (coordSupport ϕ) J) :
    fixCoords J ϕ xJ = ϕ := by
  ext y
  refine eq_of_eqOn_coordSupport ϕ fun j hj ↦ ?_
  have hjJ : j ∉ J := Finset.disjoint_left.mp hdisj hj
  simp [hjJ]

theorem IsL2Lipschitz.fixCoords {n : ℕ} {L : ℝ} (hL : 0 ≤ L) {ϕ : (Fin n → ℝ) → ℂ}
    (hϕ : IsL2Lipschitz L ϕ) (J : Finset (Fin n)) (xJ : {j : Fin n // j ∈ J} → ℝ) :
    Papers.arxiv_2606_23556.IsL2Lipschitz L
      (Papers.arxiv_2606_23556.fixCoords J ϕ xJ) := by
  intro y₁ y₂
  refine (hϕ _ _).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hL)
  refine Finset.sum_le_sum fun j _ ↦ ?_
  by_cases hj : j ∈ J
  · simp [hj, sq_nonneg]
  · simp [hj]

theorem IsL1Lipschitz.fixCoords {n : ℕ} {L : ℝ} (hL : 0 ≤ L) {ϕ : (Fin n → ℝ) → ℂ}
    (hϕ : IsL1Lipschitz L ϕ) (J : Finset (Fin n)) (xJ : {j : Fin n // j ∈ J} → ℝ) :
    Papers.arxiv_2606_23556.IsL1Lipschitz L
      (Papers.arxiv_2606_23556.fixCoords J ϕ xJ) := by
  intro y₁ y₂
  refine (hϕ _ _).trans (mul_le_mul_of_nonneg_left ?_ hL)
  refine Finset.sum_le_sum fun j _ ↦ ?_
  by_cases hj : j ∈ J
  · simp [hj, abs_nonneg]
  · simp [hj]

private lemma sum_coordSupport_update_le {n : ℕ} {ϕ : (Fin n → ℝ) → ℂ}
    (J : Finset (Fin n)) (xJ₁ xJ₂ : {j : Fin n // j ∈ J} → ℝ) (y : Fin n → ℝ)
    (f : ℝ → ℝ) (hf0 : ∀ a, 0 ≤ f a) (hf_zero : f 0 = 0) :
    ∑ j ∈ coordSupport ϕ,
        f ((if hj : j ∈ J then xJ₁ ⟨j, hj⟩ else y j) -
          (if hj : j ∈ J then xJ₂ ⟨j, hj⟩ else y j)) ≤
      ∑ j : {j : Fin n // j ∈ J},
        if j.1 ∈ coordSupport ϕ then f (xJ₁ j - xJ₂ j) else 0 := by
  let F : Fin n → ℝ := fun j ↦
    if hj : j ∈ J then (if j ∈ coordSupport ϕ then f (xJ₁ ⟨j, hj⟩ - xJ₂ ⟨j, hj⟩) else 0)
    else 0
  have hle : ∑ j ∈ coordSupport ϕ,
      f ((if hj : j ∈ J then xJ₁ ⟨j, hj⟩ else y j) -
        (if hj : j ∈ J then xJ₂ ⟨j, hj⟩ else y j)) ≤ ∑ j : Fin n, F j := by
    calc ∑ j ∈ coordSupport ϕ,
          f ((if hj : j ∈ J then xJ₁ ⟨j, hj⟩ else y j) -
            (if hj : j ∈ J then xJ₂ ⟨j, hj⟩ else y j))
        = ∑ j ∈ coordSupport ϕ, F j := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          by_cases hjJ : j ∈ J <;> simp [F, hj, hjJ, hf_zero]
      _ ≤ ∑ j : Fin n, F j := Finset.sum_le_univ_sum_of_nonneg fun j ↦ by
          by_cases hjJ : j ∈ J <;> by_cases hjc : j ∈ coordSupport ϕ <;>
            simp [F, hjJ, hjc, hf0]
  refine hle.trans_eq ?_
  have hJ : ∑ j : Fin n, F j = ∑ j ∈ J, F j :=
    (Finset.sum_subset (Finset.subset_univ J) fun j _ hj ↦ by simp [F, hj]).symm
  rw [hJ, ← Finset.sum_coe_sort J F]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [F, j.2]

theorem norm_fixCoords_sub_le_l2_of_lip {n : ℕ} {L : ℝ} (hL : 0 ≤ L)
    {ϕ : (Fin n → ℝ) → ℂ} (hϕ : IsL2Lipschitz L ϕ)
    (J : Finset (Fin n)) (xJ₁ xJ₂ : {j : Fin n // j ∈ J} → ℝ) (y : Fin n → ℝ) :
    ‖fixCoords J ϕ xJ₁ y - fixCoords J ϕ xJ₂ y‖ ≤
      L * √(∑ j : {j : Fin n // j ∈ J},
        if j.1 ∈ coordSupport ϕ then (xJ₁ j - xJ₂ j) ^ 2 else 0) := by
  have h1 := norm_sub_le_of_isL2Lipschitz_coordSupport hL hϕ
    (fun j ↦ if hj : j ∈ J then xJ₁ ⟨j, hj⟩ else y j)
    (fun j ↦ if hj : j ∈ J then xJ₂ ⟨j, hj⟩ else y j)
  exact h1.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (sum_coordSupport_update_le J xJ₁ xJ₂ y (fun a ↦ a ^ 2) sq_nonneg (zero_pow two_ne_zero))) hL)

theorem norm_fixCoords_sub_le_l1_of_lip {n : ℕ} {L : ℝ} (hL : 0 ≤ L)
    {ϕ : (Fin n → ℝ) → ℂ} (hϕ : IsL1Lipschitz L ϕ)
    (J : Finset (Fin n)) (xJ₁ xJ₂ : {j : Fin n // j ∈ J} → ℝ) (y : Fin n → ℝ) :
    ‖fixCoords J ϕ xJ₁ y - fixCoords J ϕ xJ₂ y‖ ≤
      L * ∑ j : {j : Fin n // j ∈ J},
        if j.1 ∈ coordSupport ϕ then |xJ₁ j - xJ₂ j| else 0 := by
  have h1 := norm_sub_le_of_isL1Lipschitz_coordSupport hL hϕ
    (fun j ↦ if hj : j ∈ J then xJ₁ ⟨j, hj⟩ else y j)
    (fun j ↦ if hj : j ∈ J then xJ₂ ⟨j, hj⟩ else y j)
  exact h1.trans (mul_le_mul_of_nonneg_left
    (sum_coordSupport_update_le J xJ₁ xJ₂ y abs abs_nonneg abs_zero) hL)

theorem norm_fixCoords_sub_le_l2 {n : ℕ} {ϕ : (Fin n → ℝ) → ℂ} (hϕ : IsL2Lipschitz 1 ϕ)
    (J : Finset (Fin n)) (xJ₁ xJ₂ : {j : Fin n // j ∈ J} → ℝ) (y : Fin n → ℝ) :
    ‖fixCoords J ϕ xJ₁ y - fixCoords J ϕ xJ₂ y‖ ≤
      √(∑ j : {j : Fin n // j ∈ J},
        if j.1 ∈ coordSupport ϕ then (xJ₁ j - xJ₂ j) ^ 2 else 0) := by
  simpa only [one_mul] using norm_fixCoords_sub_le_l2_of_lip zero_le_one hϕ J xJ₁ xJ₂ y

theorem norm_fixCoords_sub_le_l1 {n : ℕ} {ϕ : (Fin n → ℝ) → ℂ} (hϕ : IsL1Lipschitz 1 ϕ)
    (J : Finset (Fin n)) (xJ₁ xJ₂ : {j : Fin n // j ∈ J} → ℝ) (y : Fin n → ℝ) :
    ‖fixCoords J ϕ xJ₁ y - fixCoords J ϕ xJ₂ y‖ ≤
      ∑ j : {j : Fin n // j ∈ J},
        if j.1 ∈ coordSupport ϕ then |xJ₁ j - xJ₂ j| else 0 := by
  simpa only [one_mul] using norm_fixCoords_sub_le_l1_of_lip zero_le_one hϕ J xJ₁ xJ₂ y

theorem integral_pi_fixCoords {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : Finset (Fin n)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {f : (Fin n → ℝ) → E} (hf : Integrable f (Measure.pi fun _ : Fin n ↦ ν)) :
    ∫ x, f x ∂(Measure.pi fun _ : Fin n ↦ ν) =
      ∫ xJ : {j : Fin n // j ∈ J} → ℝ,
        (∫ y : Fin n → ℝ, fixCoords J f xJ y ∂(Measure.pi fun _ : Fin n ↦ ν))
        ∂(Measure.pi fun _ : {j : Fin n // j ∈ J} ↦ ν) := by
  rw [integral_pi_splitCoord J ν hf]
  refine integral_congr_ae (.of_forall fun xJ ↦ ?_)
  let μn : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ ν
  let μJ : Measure ({j : Fin n // j ∈ J} → ℝ) := Measure.pi fun _ : {j : Fin n // j ∈ J} ↦ ν
  let μJc : Measure ({j : Fin n // j ∉ J} → ℝ) := Measure.pi fun _ : {j : Fin n // j ∉ J} ↦ ν
  let h : ({j : Fin n // j ∉ J} → ℝ) → E := fun xJc ↦ f ((splitCoord J).symm (xJ, xJc))
  have hmp : MeasurePreserving (splitCoord J).toMeasurableEquiv μn (μJ.prod μJc) :=
    measurePreserving_splitCoord J ν
  have hcomp : ∀ y : Fin n → ℝ, fixCoords J f xJ y = h ((splitCoord J).toMeasurableEquiv y).2 :=
    fun y ↦ by
      dsimp [fixCoords, h]
      congr 1
  change ∫ xJc, h xJc ∂μJc = ∫ y, fixCoords J f xJ y ∂μn
  simp_rw [hcomp, hmp.integral_comp'
    (fun p : ({j : Fin n // j ∈ J} → ℝ) × ({j : Fin n // j ∉ J} → ℝ) ↦ h p.2)]
  exact (integral_prod_snd μJ μJc h).symm

/-- Integrating-factor bound on `[0, 1]`: if `G, G' : ℝ → ℂ` are continuous on `[0, 1]`,
`HasDerivAt G (G' s) s` on `(0, 1)`, `G s ≠ 0` on `[0, 1]`, and `‖G' s‖ ≤ C * ‖G s‖` on `[0, 1]`,
then `G 1 = Complex.exp α * G 0` for some `α : ℂ` with `‖α‖ ≤ C`. -/
theorem exists_exp_mul_eq_of_hasDerivAt_Icc {G G' : ℝ → ℂ} {C : ℝ}
    (hG_cont : ContinuousOn G (Icc 0 1)) (hG'_cont : ContinuousOn G' (Icc 0 1))
    (hG_deriv : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt G (G' s) s)
    (hG_ne : ∀ s ∈ Icc (0 : ℝ) 1, G s ≠ 0)
    (hG'_le : ∀ s ∈ Icc (0 : ℝ) 1, ‖G' s‖ ≤ C * ‖G s‖) :
    ∃ α : ℂ, G 1 = Complex.exp α * G 0 ∧ ‖α‖ ≤ C := by
  let f : ℝ → ℂ := fun t ↦ G' t / G t
  have hf_cont : ContinuousOn f (Icc 0 1) := hG'_cont.div hG_cont hG_ne
  let fExt : ℝ → ℂ := fun t ↦ f (projIcc 0 1 zero_le_one t)
  have hfExt_cont : Continuous fExt :=
    hf_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun t ↦ (projIcc 0 1 zero_le_one t).2
  have hfExt_eq : ∀ t ∈ Icc (0 : ℝ) 1, fExt t = f t := fun t ht ↦ by
    simp [fExt, projIcc_of_mem zero_le_one ht]
  let A : ℝ → ℂ := fun s ↦ ∫ t in (0 : ℝ)..s, fExt t
  have hA_cont : Continuous A :=
    intervalIntegral.continuous_primitive (fun a b ↦ hfExt_cont.intervalIntegrable a b) 0
  have hA_deriv : ∀ s : ℝ, HasDerivAt A (fExt s) s := fun s ↦
    intervalIntegral.integral_hasDerivAt_right (hfExt_cont.intervalIntegrable 0 s)
      (hfExt_cont.stronglyMeasurableAtFilter _ _) hfExt_cont.continuousAt
  let H : ℝ → ℂ := fun s ↦ G s * Complex.exp (-A s)
  have hH_cont : ContinuousOn H (Icc 0 1) :=
    hG_cont.mul (Complex.continuous_exp.comp_continuousOn hA_cont.neg.continuousOn)
  have hH_deriv : ∀ s ∈ interior (Ioo (0 : ℝ) 1),
      DifferentiableAt ℝ H s ∧ ‖deriv H s‖ ≤ (0 : ℝ) := by
    intro s hs
    rw [interior_Ioo] at hs
    have hs_icc : s ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hs
    have hnegA : HasDerivAt (fun t ↦ -A t) (-fExt s) s := (hA_deriv s).neg
    have hd : HasDerivAt H (G' s * Complex.exp (-A s) + G s * (-fExt s * Complex.exp (-A s))) s :=
      ((hG_deriv s hs).mul hnegA.cexp).congr_deriv (by ring)
    have hzero : G' s * Complex.exp (-A s) + G s * (-fExt s * Complex.exp (-A s)) = 0 := by
      have hGs : G s ≠ 0 := hG_ne s hs_icc
      rw [hfExt_eq s hs_icc]
      dsimp only [f]
      field_simp
      ring
    rw [hzero] at hd
    exact ⟨hd.differentiableAt, by rw [hd.deriv, norm_zero]⟩
  have hH_const : ∀ ε ∈ Ioo (0 : ℝ) (1 / 2), H (1 - ε) = H ε := by
    intro ε hε
    have h1 : ε ∈ interior (Ioo (0 : ℝ) 1) := by rw [interior_Ioo]; exact ⟨hε.1, by linarith [hε.2]⟩
    have h2 : 1 - ε ∈ interior (Ioo (0 : ℝ) 1) := by
      rw [interior_Ioo]; exact ⟨by linarith [hε.2], by linarith [hε.1]⟩
    have hconv : Convex ℝ (interior (Ioo (0 : ℝ) 1)) := by
      rw [interior_Ioo]
      exact convex_Ioo 0 1
    have hle := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun s hs ↦ (hH_deriv s hs).1) (fun s hs ↦ (hH_deriv s hs).2)
      hconv h1 h2
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hle
    exact hle
  have hH_eq : H 1 = H 0 := by
    have hnhds : Ioo (0 : ℝ) (1 / 2) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (by norm_num)
    have ht1 : Tendsto (fun ε : ℝ ↦ H (1 - ε)) (𝓝[>] (0 : ℝ)) (𝓝 (H 1)) := by
      refine (hH_cont 1 (right_mem_Icc.mpr zero_le_one)).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
      · simpa using (tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds) :
          Tendsto (fun ε : ℝ ↦ 1 - ε) (𝓝[>] (0 : ℝ)) (𝓝 (1 - 0)))
      · filter_upwards [hnhds] with ε hε
        exact ⟨by linarith [hε.2], by linarith [hε.1]⟩
    have ht0 : Tendsto H (𝓝[>] (0 : ℝ)) (𝓝 (H 0)) := by
      refine (hH_cont 0 (left_mem_Icc.mpr zero_le_one)).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨tendsto_id.mono_left nhdsWithin_le_nhds, ?_⟩)
      filter_upwards [hnhds] with ε hε
      exact ⟨hε.1.le, by linarith [hε.2]⟩
    exact tendsto_nhds_unique (ht1.congr' (eventually_of_mem hnhds hH_const)) ht0
  have hA0 : A 0 = 0 := intervalIntegral.integral_same
  have hG1 : G 1 = Complex.exp (A 1) * G 0 := by
    have h1 : G 1 * Complex.exp (-A 1) = G 0 := by simpa [H, hA0] using hH_eq
    calc G 1 = (G 1 * Complex.exp (-A 1)) * Complex.exp (A 1) := by
          rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
      _ = Complex.exp (A 1) * G 0 := by rw [h1, mul_comm]
  refine ⟨A 1, hG1, ?_⟩
  have hf_int1 : IntervalIntegrable fExt volume 0 1 := hfExt_cont.intervalIntegrable 0 1
  have hle_on : ∀ t ∈ Icc (0 : ℝ) 1, ‖fExt t‖ ≤ C := fun t ht ↦ by
    rw [hfExt_eq t ht]
    dsimp only [f]
    rw [norm_div]
    have hC0 : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg (G' t)).trans (hG'_le t ht))
      (norm_pos_iff.mpr (hG_ne t ht))
    exact div_le_of_le_mul₀ (norm_nonneg _) hC0 (hG'_le t ht)
  calc ‖A 1‖ = ‖∫ t in (0 : ℝ)..1, fExt t‖ := rfl
    _ ≤ ∫ t in (0 : ℝ)..1, ‖fExt t‖ := intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ _ in (0 : ℝ)..1, C :=
        intervalIntegral.integral_mono_on zero_le_one hf_int1.norm intervalIntegrable_const hle_on
    _ = C := by simp

/-- Phase-cancellation lower bound via Jensen, Hölder, and `cos 1`: if `f : Ω → ℂ` has zero mean
and `μ {1 < |Im f|}^(1/q) * (∫ exp(p Re f))^(1/p) ≤ 2 e^(-7)`, then
`(1 / 2) * ∫ ‖exp f‖ ≤ ‖∫ exp f‖`. -/
theorem norm_integral_exp_ge_half_integral_norm_of_holder {Ω : Type*} [TopologicalSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : Ω → ℂ} (hf_cont : Continuous f) (hf_int : Integrable f μ) (hf_mean : ∫ x, f x ∂μ = 0)
    (hexp_int : Integrable (fun x ↦ Real.exp (f x).re) μ)
    {p q : ℝ} (hpq : Real.HolderConjugate p q)
    (hp_exp_int : Integrable (fun x ↦ Real.exp (p * (f x).re)) μ)
    (hbound : (μ.real {x | 1 < |(f x).im|}) ^ q⁻¹ *
      (∫ x, Real.exp (p * (f x).re) ∂μ) ^ p⁻¹ ≤ 2 * Real.exp (-7)) :
    (1 / 2 : ℝ) * ∫ x, ‖Complex.exp (f x)‖ ∂μ ≤ ‖∫ x, Complex.exp (f x) ∂μ‖ := by
  let g : Ω → ℝ := fun x ↦ (f x).re
  let h : Ω → ℝ := fun x ↦ (f x).im
  have hg_int : Integrable g μ := Complex.reCLM.integrable_comp hf_int
  have hg_mean : ∫ x, g x ∂μ = 0 := by
    change ∫ x, Complex.reCLM (f x) ∂μ = 0
    rw [Complex.reCLM.integral_comp_comm hf_int, hf_mean]
    simp
  have hjensen : 1 ≤ ∫ x, Real.exp (g x) ∂μ := by
    have hadd : ∫ x, (1 + g x) ∂μ ≤ ∫ x, Real.exp (g x) ∂μ :=
      integral_mono ((integrable_const 1).add hg_int) hexp_int
        fun x ↦ by linarith [Real.add_one_le_exp (g x)]
    rwa [integral_add (integrable_const 1) hg_int, integral_const, probReal_univ,
      smul_eq_mul, mul_one, hg_mean, add_zero] at hadd
  let X : Set Ω := {x | |h x| ≤ 1}
  let Xc : Set Ω := {x | 1 < |h x|}
  have hh_cont : Continuous h := Complex.continuous_im.comp hf_cont
  have hX_meas : MeasurableSet X :=
    (isClosed_le hh_cont.abs continuous_const).measurableSet
  have hXc_meas : MeasurableSet Xc :=
    (isOpen_lt continuous_const hh_cont.abs).measurableSet
  have hXc_eq : Xᶜ = Xc := by ext x; simp [X, Xc]
  let a : ℝ := ∫ x in X, Real.exp (g x) ∂μ
  let b : ℝ := ∫ x in Xc, Real.exp (g x) ∂μ
  have hab_sum : a + b = ∫ x, Real.exp (g x) ∂μ := by
    dsimp only [a, b]
    rw [← hXc_eq]
    exact integral_add_compl hX_meas hexp_int
  have ha_nonneg : 0 ≤ a := setIntegral_nonneg hX_meas fun x _ ↦ (Real.exp_pos _).le
  have hb_nonneg : 0 ≤ b := setIntegral_nonneg hXc_meas fun x _ ↦ (Real.exp_pos _).le
  have hb_le : b ≤ 2 * Real.exp (-7) := by
    let F₁ : Ω → ℝ := Xc.indicator (fun _ ↦ 1)
    let F₂ : Ω → ℝ := fun x ↦ Real.exp (g x)
    have hF₁_nonneg : ∀ x, 0 ≤ F₁ x := fun x ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
    have hF₂_nonneg : ∀ x, 0 ≤ F₂ x := fun x ↦ (Real.exp_pos _).le
    have hF₁_memLp : MemLp F₁ (ENNReal.ofReal q) μ :=
      MemLp.of_bound
        ((stronglyMeasurable_const.indicator hXc_meas).aestronglyMeasurable) 1
        (.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (hF₁_nonneg x)]
          exact Set.indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ zero_le_one) x)
    have hF₂_rpow : (fun x ↦ ‖F₂ x‖ ^ p) = fun x ↦ Real.exp (p * g x) := by
      ext x
      rw [Real.norm_of_nonneg (hF₂_nonneg x), Real.rpow_def_of_pos (Real.exp_pos _),
        Real.log_exp, mul_comm]
    have hF₂_asm : AEStronglyMeasurable F₂ μ :=
      (Complex.continuous_re.comp hf_cont).rexp.aestronglyMeasurable
    have hF₂_memLp : MemLp F₂ (ENNReal.ofReal p) μ := by
      rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
        (mt ENNReal.ofReal_eq_zero.mp (not_le.mpr hpq.pos)) ENNReal.ofReal_ne_top hF₂_asm]
      simp only [ENNReal.toReal_ofReal hpq.pos.le]
      have hcongr : ∀ x, ‖F₂ x‖ₑ ^ p = ENNReal.ofReal (Real.exp (p * g x)) := fun x ↦ by
        rw [← ofReal_norm, Real.norm_of_nonneg (hF₂_nonneg x)]
        dsimp only [F₂]
        rw [mul_comm p (g x), Real.exp_mul]
        exact ENNReal.ofReal_rpow_of_pos (p := p) (Real.exp_pos (g x))
      rw [lintegral_congr hcongr, ← ofReal_integral_eq_lintegral_ofReal hp_exp_int
        (.of_forall fun x ↦ (Real.exp_pos _).le)]
      exact ENNReal.ofReal_lt_top
    have hholder := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hpq
      (.of_forall hF₂_nonneg) (.of_forall hF₁_nonneg) hF₂_memLp hF₁_memLp
    have hF₁_pow : (fun x ↦ F₁ x ^ q) = F₁ := by
      ext x
      by_cases hx : x ∈ Xc
      · simp [F₁, hx]
      · simp [F₁, hx, hpq.symm.pos.ne']
    have hF₁_int : ∫ x, F₁ x ^ q ∂μ = μ.real Xc := by
      rw [hF₁_pow]
      exact integral_indicator_one hXc_meas
    have hF₂_int : (fun x ↦ F₂ x ^ p) = fun x ↦ Real.exp (p * g x) := by
      ext x
      simpa [F₂, Real.norm_of_nonneg (hF₂_nonneg x)] using congrFun hF₂_rpow x
    have hb_eq : b = ∫ x, F₂ x * F₁ x ∂μ := by
      dsimp only [b, F₁, F₂]
      rw [← integral_indicator hXc_meas]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ Xc <;> simp [hx]
    rw [hb_eq]
    refine hholder.trans ?_
    rw [hF₁_int, hF₂_int, one_div, one_div, mul_comm]
    exact hbound
  have hcos_bound := Real.cos_bound (show |(1 / 2 : ℝ)| ≤ 1 by norm_num)
  have hcos_half : (1339 : ℝ) / 1536 ≤ Real.cos (1 / 2) := by
    have h1 := (abs_sub_le_iff.mp hcos_bound).2
    norm_num at h1
    linarith
  have hcos1 : (613273 : ℝ) / 1179648 ≤ Real.cos 1 := by
    have h2 : Real.cos 1 = 2 * Real.cos (1 / 2) ^ 2 - 1 := by
      simpa using Real.cos_two_mul (1 / 2)
    rw [h2]
    nlinarith
  have hexp_neg7 : Real.exp (-7) < 1 / 1000 := by
    have he1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have he7 : (1000 : ℝ) < Real.exp 7 := by
      have hpow : (2.7 : ℝ) ^ 7 < Real.exp 1 ^ 7 := pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
      rw [← Real.exp_nat_mul] at hpow
      norm_num at hpow ⊢
      linarith
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 7) (by norm_num)]
    linarith
  have hcexp_int : Integrable (fun x ↦ Complex.exp (f x)) μ := by
    refine hexp_int.mono' (Complex.continuous_exp.comp hf_cont).aestronglyMeasurable
      (.of_forall fun x ↦ ?_)
    rw [Complex.norm_exp]
  have hre_int : Integrable (fun x ↦ (Complex.exp (f x)).re) μ :=
    Complex.reCLM.integrable_comp hcexp_int
  have hre_X : Real.cos 1 * a ≤ ∫ x in X, (Complex.exp (f x)).re ∂μ := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (hexp_int.const_mul _).integrableOn hre_int.integrableOn hX_meas
      fun x (hx : |h x| ≤ 1) ↦ ?_
    rw [Complex.exp_re, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    rw [← Real.cos_abs (h x)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
      (by linarith [Real.two_le_pi]) hx
  have hre_Xc : -b ≤ ∫ x in Xc, (Complex.exp (f x)).re ∂μ := by
    dsimp only [b]
    rw [← integral_neg]
    refine setIntegral_mono_on hexp_int.neg.integrableOn hre_int.integrableOn hXc_meas fun x _ ↦ ?_
    rw [Complex.exp_re]
    exact neg_le_of_abs_le (by
      calc |Real.exp (g x) * Real.cos (h x)|
          = Real.exp (g x) * |Real.cos (h x)| := by
            rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        _ ≤ Real.exp (g x) * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.exp_pos _).le
        _ = Real.exp (g x) := mul_one _)
  have hre_tot : Real.cos 1 * a - b ≤ (∫ x, Complex.exp (f x) ∂μ).re := by
    change Real.cos 1 * a - b ≤ Complex.reCLM (∫ x, Complex.exp (f x) ∂μ)
    rw [← Complex.reCLM.integral_comp_comm hcexp_int]
    have hsplit : (∫ x, Complex.reCLM (Complex.exp (f x)) ∂μ) =
        (∫ x in X, (Complex.exp (f x)).re ∂μ) + ∫ x in Xc, (Complex.exp (f x)).re ∂μ := by
      rw [← hXc_eq]
      exact (integral_add_compl hX_meas hre_int).symm
    linarith
  have halg : (1 / 2 : ℝ) * (a + b) ≤ Real.cos 1 * a - b := by
    have hb_small : b ≤ 1 / 500 := by linarith
    have ha_ge : 1 - b ≤ a := by linarith
    nlinarith
  have hnorm_eq : ∫ x, ‖Complex.exp (f x)‖ ∂μ = a + b := by
    rw [hab_sum]
    exact integral_congr_ae (.of_forall fun x ↦ Complex.norm_exp (f x))
  rw [hnorm_eq]
  exact (halg.trans hre_tot).trans (Complex.re_le_norm _)

end Papers.arxiv_2606_23556
