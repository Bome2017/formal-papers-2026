module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. G. Solodky, Y. A. Volynets, "Numerical
   differentiation of functions on the half-line in a weighted uniform metric",
   arXiv:2609.23833, https://arxiv.org/abs/2609.23833. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_23833/README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.LaguerreBounds.Defs
public import PaperLib.Analysis.SequenceSpace.WeightedLp
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.ContinuousMap.Basic

import PaperLib.Analysis.OrthogonalPolynomials.LaguerreBounds.Muckenhoupt
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SumIntegralComparisons

/-!
# Preliminaries for Numerical Differentiation in a Weighted Uniform Metric

Develops the core spaces, exponents, differentiation identities, Muckenhoupt derivative scale,
regularized summation methods, and discrete power-sum estimates from Section 1 of Solodky and
Volynets, *Numerical differentiation of functions on the half-line in a weighted uniform metric*
(`arXiv:2609.23833`).

## Main declarations

* **Exponents**: `invExp`, `accExp`, `balDenom`, `optRate` and positivity/order bounds.
* **Weighted uniform metric on `(0, ∞)`**: `restrictIoiCont`, `supNorm`, `weightedSupNorm`,
  with monotonicity, homogeneity, triangle inequality, finite-sum, and series bounds.
* **Weighted Wiener spaces `W_s^μ`**: `wienerWeight`, `laguerreCoeff`, `InWienerSpace`,
  `toWienerWeightedLp`, `wienerNorm`, and unit ball `wienerBall` on
  `Lp ℝ 2 (laguerreMeasure α)`.
* **Differentiation and Muckenhoupt scale**: `lemma_diff_ge`, `lemma_diff_lt`, `lemma_diff`,
  `reduction_identity`, `laguerreFun_uniform_bound`, and `lemma_scale`.
* **Summation methods `S_N^ν` and `S^θ`**: `summationApprox`, `IsSummationClass`,
  `fourierArray`, `linearTruncation`, `cosineTruncation`, and membership of both smoothed
  truncation methods in `IsSummationClass θ (ρ ^ (-θ))` for all `ρ ∈ (0, 1)` and `θ > 0`.
* **Discrete power-sum bounds**: `sum_Icc_rpow_le`, `sum_Ico_rpow_le`, `summable_rpow_gt`, and
  `tsum_rpow_gt_le`.

## Source correspondence

* Section 1, `DifLag_20260920_en.tex`:
  - `W_s^μ` and `‖ · ‖_{C}`: `weightedSupNorm`, `InWienerSpace`, `wienerNorm`, `wienerBall`.
  - `(\ref{ModVer})`, `(\ref{qual})`,  (`\ref{vp}`, `\ref{hann}`):
    `summationApprox`, `IsSummationClass`, `fourierArray`, `linearTruncation`,
    `cosineTruncation`, `linearTruncation_mem_isSummationClass`,
    `cosineTruncation_mem_isSummationClass`.
  - , `(\ref{reduction})`: `lemma_diff`, `reduction_identity`.
  - : `lemma_scale`, `laguerreFun_uniform_bound`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset Filter MeasureTheory Set
open scoped BigOperators ENNReal Nat Real

namespace Papers.arxiv_2609_23833

/-! ### 1. Accuracy and Balancing Exponents -/

/-- The reciprocal exponent `1 / p` on `ℝ≥0∞`, with `invExp ⊤ = 0` and `invExp 0 = 0`. -/
@[expose] def invExp (p : ℝ≥0∞) : ℝ := p⁻¹.toReal

/-- Definitional unfolding of `invExp`. -/
theorem invExp_def (p : ℝ≥0∞) : invExp p = p⁻¹.toReal := rfl

/-- `invExp 0 = 0` (from `0⁻¹ = ⊤` in `ℝ≥0∞`). -/
@[simp, grind =] theorem invExp_zero : invExp 0 = 0 := by simp [invExp_def]

/-- `invExp 1 = 1`. -/
@[simp, grind =] theorem invExp_one : invExp 1 = 1 := by simp [invExp_def]

/-- `invExp 2 = 2⁻¹`. -/
@[simp, grind =] theorem invExp_two : invExp 2 = 2⁻¹ := by simp [invExp_def]

/-- `invExp ⊤ = 0`. -/
@[simp, grind =] theorem invExp_top : invExp ⊤ = 0 := by simp [invExp_def]

/-- `invExp p` equals `(p.toReal)⁻¹` for all `p : ℝ≥0∞`. -/
theorem invExp_eq_inv_toReal (p : ℝ≥0∞) : invExp p = p.toReal⁻¹ := by
  rw [invExp_def, ENNReal.toReal_inv]

/-- Nonnegativity of `invExp p` for all `p : ℝ≥0∞`. -/
theorem invExp_nonneg (p : ℝ≥0∞) : 0 ≤ invExp p := ENNReal.toReal_nonneg

/-- For `1 ≤ p`, `invExp p ≤ 1`. -/
theorem invExp_le_one {p : ℝ≥0∞} (hp : 1 ≤ p) : invExp p ≤ 1 := by
  rw [invExp_def]
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top (ENNReal.inv_le_one.mpr hp)

/-- For `p ≠ 0` and `p ≠ ⊤`, `0 < invExp p`. -/
theorem invExp_pos {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ⊤) : 0 < invExp p := by
  rw [invExp_def]
  exact ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr hp) (ENNReal.inv_ne_top.mpr hp0)

/-- For `1 ≤ p` and `p ≠ ⊤`, `0 < invExp p`. -/
theorem invExp_pos_of_one_le {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) : 0 < invExp p :=
  invExp_pos (zero_lt_one.trans_le hp1).ne' hp

/-- Monotonicity: for `0 < p ≤ q`, `invExp q ≤ invExp p`. -/
theorem invExp_antitone {p q : ℝ≥0∞} (hp : 0 < p) (hpq : p ≤ q) : invExp q ≤ invExp p := by
  rw [invExp_def, invExp_def]
  exact ENNReal.toReal_mono (ENNReal.inv_ne_top.mpr hp.ne') (ENNReal.inv_le_inv' hpq)

/-- Accuracy-decay exponent `μ + 1 / s - 1 - r` for recovery of the `r`-th derivative on
`W_s^μ`. -/
@[expose] def accExp (r : ℕ) (s : ℝ≥0∞) (μ : ℝ) : ℝ := μ + invExp s - 1 - r

/-- Definitional unfolding of `accExp`. -/
theorem accExp_def (r : ℕ) (s : ℝ≥0∞) (μ : ℝ) : accExp r s μ = μ + invExp s - 1 - r := rfl

/-- Positivity equivalence `0 < accExp r s μ ↔ r + 1 - 1 / s < μ`. -/
theorem accExp_pos_iff (r : ℕ) (s : ℝ≥0∞) (μ : ℝ) :
    0 < accExp r s μ ↔ (r : ℝ) + 1 - invExp s < μ := by
  rw [accExp_def]; constructor <;> intro h <;> linarith

/-- Balancing denominator `μ + 1 / s - 1 / p` governing the truncation level `N`. -/
@[expose] def balDenom (s p : ℝ≥0∞) (μ : ℝ) : ℝ := μ + invExp s - invExp p

/-- Definitional unfolding of `balDenom`. -/
theorem balDenom_def (s p : ℝ≥0∞) (μ : ℝ) : balDenom s p μ = μ + invExp s - invExp p := rfl

/-- Comparison `accExp r s μ ≤ balDenom s p μ` for `1 ≤ p`. -/
theorem accExp_le_balDenom (r : ℕ) (s : ℝ≥0∞) {p : ℝ≥0∞} (hp : 1 ≤ p) (μ : ℝ) :
    accExp r s μ ≤ balDenom s p μ := by
  rw [accExp_def, balDenom_def]
  linarith [invExp_le_one hp, Nat.cast_nonneg (α := ℝ) r]

/-- Strict comparison `accExp r s μ < balDenom s p μ` when `1 ≤ r` and `1 ≤ p`. -/
theorem accExp_lt_balDenom {r : ℕ} (hr : 1 ≤ r) (s : ℝ≥0∞) {p : ℝ≥0∞} (hp : 1 ≤ p) (μ : ℝ) :
    accExp r s μ < balDenom s p μ := by
  rw [accExp_def, balDenom_def]
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  linarith [invExp_le_one hp]

/-- Positivity of `balDenom s p μ` under `1 ≤ r`, `1 ≤ p`, and `r + 1 - 1 / s < μ`. -/
theorem balDenom_pos {r : ℕ} (hr : 1 ≤ r) (s : ℝ≥0∞) {p : ℝ≥0∞} (hp : 1 ≤ p) {μ : ℝ}
    (hμ : (r : ℝ) + 1 - invExp s < μ) : 0 < balDenom s p μ :=
  ((accExp_pos_iff r s μ).mpr hμ).trans (accExp_lt_balDenom hr s hp μ)

/-- Optimal recovery accuracy exponent `(μ + 1 / s - 1 - r) / (μ + 1 / s - 1 / p)`. -/
@[expose] def optRate (r : ℕ) (s p : ℝ≥0∞) (μ : ℝ) : ℝ := accExp r s μ / balDenom s p μ

/-- Definitional unfolding of `optRate`. -/
theorem optRate_def (r : ℕ) (s p : ℝ≥0∞) (μ : ℝ) :
    optRate r s p μ = accExp r s μ / balDenom s p μ := rfl

/-- Positivity of `optRate r s p μ` for `1 ≤ r`, `1 ≤ p`, and `r + 1 - 1 / s < μ`. -/
theorem optRate_pos {r : ℕ} (hr : 1 ≤ r) (s : ℝ≥0∞) {p : ℝ≥0∞} (hp : 1 ≤ p) {μ : ℝ}
    (hμ : (r : ℝ) + 1 - invExp s < μ) : 0 < optRate r s p μ :=
  div_pos ((accExp_pos_iff r s μ).mpr hμ) (balDenom_pos hr s hp hμ)

/-- Strict upper bound `optRate r s p μ < 1` for `1 ≤ r`, `1 ≤ p`, and `r + 1 - 1 / s < μ`. -/
theorem optRate_lt_one {r : ℕ} (hr : 1 ≤ r) (s : ℝ≥0∞) {p : ℝ≥0∞} (hp : 1 ≤ p) {μ : ℝ}
    (hμ : (r : ℝ) + 1 - invExp s < μ) : optRate r s p μ < 1 := by
  rw [optRate_def, div_lt_one (balDenom_pos hr s hp hμ)]
  exact accExp_lt_balDenom hr s hp μ

/-- Non-strict upper bound `optRate r s p μ ≤ 1` for `1 ≤ r`, `1 ≤ p`, and `r + 1 - 1 / s < μ`. -/
theorem optRate_le_one {r : ℕ} (hr : 1 ≤ r) (s : ℝ≥0∞) {p : ℝ≥0∞} (hp : 1 ≤ p) {μ : ℝ}
    (hμ : (r : ℝ) + 1 - invExp s < μ) : optRate r s p μ ≤ 1 :=
  (optRate_lt_one hr s hp hμ).le

/-! ### 2. Weighted Uniform Metric on `C((0, ∞), ℝ)` -/

/-- Restrict a function continuous on `(0, ∞)` to an element of `C(Set.Ioi (0 : ℝ), ℝ)`. -/
@[expose] def restrictIoiCont {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Ioi (0 : ℝ))) :
    C(Set.Ioi (0 : ℝ), ℝ) :=
  ⟨fun t ↦ g t.1, continuousOn_iff_continuous_domRestrict.mp hg⟩

/-- Definitional unfolding of `restrictIoiCont`. -/
theorem restrictIoiCont_def {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Ioi (0 : ℝ))) :
    restrictIoiCont hg = ⟨fun t ↦ g t.1, continuousOn_iff_continuous_domRestrict.mp hg⟩ :=
  rfl

/-- Pointwise evaluation of `restrictIoiCont hg`. -/
@[simp, grind =]
theorem restrictIoiCont_apply {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Ioi (0 : ℝ)))
    (t : Set.Ioi (0 : ℝ)) : restrictIoiCont hg t = g t.1 :=
  rfl

/-- Extended uniform norm `‖g‖_C = sup_{t > 0} |g(t)| ∈ [0, ∞]` on `(0, ∞)`. -/
@[expose] def supNorm (g : Set.Ioi (0 : ℝ) → ℝ) : ℝ≥0∞ :=
  ⨆ t : Set.Ioi (0 : ℝ), ENNReal.ofReal |g t|

/-- Definitional unfolding of `supNorm`. -/
theorem supNorm_def (g : Set.Ioi (0 : ℝ) → ℝ) :
    supNorm g = ⨆ t : Set.Ioi (0 : ℝ), ENNReal.ofReal |g t| := rfl

/-- Characterization of upper bounds on `supNorm g`. -/
theorem supNorm_le_iff (g : Set.Ioi (0 : ℝ) → ℝ) (C : ℝ≥0∞) :
    supNorm g ≤ C ↔ ∀ t : Set.Ioi (0 : ℝ), ENNReal.ofReal |g t| ≤ C := by
  rw [supNorm_def, iSup_le_iff]

/-- Real-valued characterization of upper bounds `supNorm g ≤ ENNReal.ofReal C` for `0 ≤ C`. -/
theorem supNorm_le_ofReal_iff (g : Set.Ioi (0 : ℝ) → ℝ) {C : ℝ} (hC : 0 ≤ C) :
    supNorm g ≤ ENNReal.ofReal C ↔ ∀ t : Set.Ioi (0 : ℝ), |g t| ≤ C := by
  rw [supNorm_le_iff]; simp only [ENNReal.ofReal_le_ofReal_iff hC]

/-- Pointwise lower bound `ENNReal.ofReal |g t| ≤ supNorm g`. -/
theorem le_supNorm (g : Set.Ioi (0 : ℝ) → ℝ) (t : Set.Ioi (0 : ℝ)) :
    ENNReal.ofReal |g t| ≤ supNorm g := by
  rw [supNorm_def]; exact le_iSup (fun t ↦ ENNReal.ofReal |g t|) t

/-- `supNorm 0 = 0`. -/
@[simp, grind =] theorem supNorm_zero : supNorm 0 = 0 := by rw [supNorm_def]; simp

/-- `supNorm (-g) = supNorm g`. -/
@[simp] theorem supNorm_neg (g : Set.Ioi (0 : ℝ) → ℝ) : supNorm (-g) = supNorm g := by
  simp [supNorm_def]

/-- Positive homogeneity `supNorm (c • g) = ENNReal.ofReal |c| * supNorm g`. -/
theorem supNorm_smul (c : ℝ) (g : Set.Ioi (0 : ℝ) → ℝ) :
    supNorm (c • g) = ENNReal.ofReal |c| * supNorm g := by
  rw [supNorm_def, supNorm_def, ENNReal.mul_iSup]
  refine iSup_congr fun t ↦ ?_
  rw [Pi.smul_apply, smul_eq_mul, abs_mul, ENNReal.ofReal_mul (abs_nonneg c)]

/-- Triangle inequality `supNorm (f + g) ≤ supNorm f + supNorm g`. -/
theorem supNorm_add_le (f g : Set.Ioi (0 : ℝ) → ℝ) :
    supNorm (f + g) ≤ supNorm f + supNorm g := by
  rw [supNorm_le_iff]
  intro t
  calc ENNReal.ofReal |(f + g) t|
      ≤ ENNReal.ofReal (|f t| + |g t|) := ENNReal.ofReal_le_ofReal (abs_add_le (f t) (g t))
    _ = ENNReal.ofReal |f t| + ENNReal.ofReal |g t| :=
        ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)
    _ ≤ supNorm f + supNorm g := add_le_add (le_supNorm f t) (le_supNorm g t)

/-- Subadditivity `supNorm (f - g) ≤ supNorm f + supNorm g`. -/
theorem supNorm_sub_le (f g : Set.Ioi (0 : ℝ) → ℝ) :
    supNorm (f - g) ≤ supNorm f + supNorm g := by
  rw [sub_eq_add_neg]; exact (supNorm_add_le f (-g)).trans_eq (by rw [supNorm_neg])

/-- Extended weighted uniform norm `‖g √(w_α)‖_C = sup_{t > 0} |g(t)| √(t^α e^{-t})` on
`(0, ∞)`. -/
@[expose] def weightedSupNorm (α : ℝ) (g : Set.Ioi (0 : ℝ) → ℝ) : ℝ≥0∞ :=
  ⨆ t : Set.Ioi (0 : ℝ),
    ENNReal.ofReal (|g t| * Real.sqrt (MeasureTheory.laguerreWeight α t.1))

/-- Definitional unfolding of `weightedSupNorm`. -/
theorem weightedSupNorm_def (α : ℝ) (g : Set.Ioi (0 : ℝ) → ℝ) :
    weightedSupNorm α g =
      ⨆ t : Set.Ioi (0 : ℝ),
        ENNReal.ofReal (|g t| * Real.sqrt (MeasureTheory.laguerreWeight α t.1)) := rfl

/-- Characterization `weightedSupNorm α g = supNorm (fun t ↦ g t * √(laguerreWeight α t.1))`. -/
theorem weightedSupNorm_eq_supNorm_mul_sqrt (α : ℝ) (g : Set.Ioi (0 : ℝ) → ℝ) :
    weightedSupNorm α g =
      supNorm (fun t ↦ g t * Real.sqrt (MeasureTheory.laguerreWeight α t.1)) := by
  rw [weightedSupNorm_def, supNorm_def]
  exact iSup_congr fun t ↦ by rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]

/-- Characterization of upper bounds on `weightedSupNorm α g`. -/
theorem weightedSupNorm_le_iff (α : ℝ) (g : Set.Ioi (0 : ℝ) → ℝ) (C : ℝ≥0∞) :
    weightedSupNorm α g ≤ C ↔
      ∀ t : Set.Ioi (0 : ℝ),
        ENNReal.ofReal (|g t| * Real.sqrt (MeasureTheory.laguerreWeight α t.1)) ≤ C := by
  rw [weightedSupNorm_def, iSup_le_iff]

/-- Real-valued characterization of `weightedSupNorm α g ≤ ENNReal.ofReal C` for `0 ≤ C`. -/
theorem weightedSupNorm_le_ofReal_iff (α : ℝ) (g : Set.Ioi (0 : ℝ) → ℝ) {C : ℝ} (hC : 0 ≤ C) :
    weightedSupNorm α g ≤ ENNReal.ofReal C ↔
      ∀ t : Set.Ioi (0 : ℝ), |g t| * Real.sqrt (MeasureTheory.laguerreWeight α t.1) ≤ C := by
  rw [weightedSupNorm_le_iff]; simp only [ENNReal.ofReal_le_ofReal_iff hC]

/-- Pointwise lower bound for `weightedSupNorm α g`. -/
theorem le_weightedSupNorm (α : ℝ) (g : Set.Ioi (0 : ℝ) → ℝ) (t : Set.Ioi (0 : ℝ)) :
    ENNReal.ofReal (|g t| * Real.sqrt (MeasureTheory.laguerreWeight α t.1)) ≤
      weightedSupNorm α g := by
  rw [weightedSupNorm_def]
  exact le_iSup
    (fun t ↦ ENNReal.ofReal (|g t| * Real.sqrt (MeasureTheory.laguerreWeight α t.1))) t

/-- Pointwise monotonicity for `weightedSupNorm`. -/
theorem weightedSupNorm_mono (α : ℝ) {f g : Set.Ioi (0 : ℝ) → ℝ}
    (hfg : ∀ t : Set.Ioi (0 : ℝ), |f t| ≤ |g t|) :
    weightedSupNorm α f ≤ weightedSupNorm α g := by
  rw [weightedSupNorm_le_iff]
  exact fun t ↦ (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (hfg t) (Real.sqrt_nonneg _))).trans (le_weightedSupNorm α g t)

/-- `weightedSupNorm α 0 = 0`. -/
@[simp, grind =]
theorem weightedSupNorm_zero (α : ℝ) : weightedSupNorm α 0 = 0 := by
  rw [weightedSupNorm_eq_supNorm_mul_sqrt, show (fun t : Set.Ioi (0 : ℝ) ↦
    (0 : Set.Ioi (0 : ℝ) → ℝ) t * Real.sqrt (MeasureTheory.laguerreWeight α t.1)) = 0 from
      funext fun t ↦ by simp, supNorm_zero]

/-- `weightedSupNorm α (-g) = weightedSupNorm α g`. -/
@[simp]
theorem weightedSupNorm_neg (α : ℝ) (g : Set.Ioi (0 : ℝ) → ℝ) :
    weightedSupNorm α (-g) = weightedSupNorm α g := by simp [weightedSupNorm_def]

/-- Positive homogeneity `weightedSupNorm α (c • g) = ENNReal.ofReal |c| * weightedSupNorm α g`.
-/
theorem weightedSupNorm_smul (α : ℝ) (c : ℝ) (g : Set.Ioi (0 : ℝ) → ℝ) :
    weightedSupNorm α (c • g) = ENNReal.ofReal |c| * weightedSupNorm α g := by
  rw [weightedSupNorm_eq_supNorm_mul_sqrt, weightedSupNorm_eq_supNorm_mul_sqrt,
    show (fun t ↦ (c • g) t * Real.sqrt (MeasureTheory.laguerreWeight α t.1)) =
      c • fun t ↦ g t * Real.sqrt (MeasureTheory.laguerreWeight α t.1) from
      funext fun t ↦ by simp [mul_assoc], supNorm_smul]

/-- Triangle inequality `weightedSupNorm α (f + g) ≤ weightedSupNorm α f + weightedSupNorm α g`. -/
theorem weightedSupNorm_add_le (α : ℝ) (f g : Set.Ioi (0 : ℝ) → ℝ) :
    weightedSupNorm α (f + g) ≤ weightedSupNorm α f + weightedSupNorm α g := by
  rw [weightedSupNorm_eq_supNorm_mul_sqrt, weightedSupNorm_eq_supNorm_mul_sqrt,
    weightedSupNorm_eq_supNorm_mul_sqrt,
    show (fun t ↦ (f + g) t * Real.sqrt (MeasureTheory.laguerreWeight α t.1)) =
      (fun t ↦ f t * Real.sqrt (MeasureTheory.laguerreWeight α t.1)) +
        (fun t ↦ g t * Real.sqrt (MeasureTheory.laguerreWeight α t.1)) from
      funext fun t ↦ by simp [add_mul]]
  exact supNorm_add_le _ _

/-- Subadditivity `weightedSupNorm α (f - g) ≤ weightedSupNorm α f + weightedSupNorm α g`. -/
theorem weightedSupNorm_sub_le (α : ℝ) (f g : Set.Ioi (0 : ℝ) → ℝ) :
    weightedSupNorm α (f - g) ≤ weightedSupNorm α f + weightedSupNorm α g := by
  rw [sub_eq_add_neg]
  exact (weightedSupNorm_add_le α f (-g)).trans_eq (by rw [weightedSupNorm_neg])

/-- Finite-sum triangle inequality for `weightedSupNorm`. -/
theorem weightedSupNorm_finsetSum_le {ι : Type*} (α : ℝ) (s : Finset ι)
    (F : ι → Set.Ioi (0 : ℝ) → ℝ) :
    weightedSupNorm α (fun t ↦ ∑ k ∈ s, F k t) ≤ ∑ k ∈ s, weightedSupNorm α (F k) := by
  classical
  induction s using Finset.induction_on with
  | empty => change weightedSupNorm α 0 ≤ 0; rw [weightedSupNorm_zero]
  | insert a s ha ih =>
    have heq : (fun t ↦ ∑ k ∈ insert a s, F k t) = F a + fun t ↦ ∑ k ∈ s, F k t :=
      funext fun t ↦ Finset.sum_insert ha
    rw [heq, Finset.sum_insert ha]
    exact (weightedSupNorm_add_le α _ _).trans (add_le_add le_rfl ih)

/-- Infinite-series triangle inequality for `weightedSupNorm` under pointwise absolute
summability. -/
theorem weightedSupNorm_tsum_le {ι : Type*} (α : ℝ) (F : ι → Set.Ioi (0 : ℝ) → ℝ)
    (hF : ∀ t : Set.Ioi (0 : ℝ), Summable fun k ↦ |F k t|) :
    weightedSupNorm α (fun t ↦ ∑' k, F k t) ≤ ∑' k, weightedSupNorm α (F k) := by
  rw [weightedSupNorm_le_iff]
  intro t
  have hnorm : Summable fun k ↦ ‖F k t‖ := by simpa only [Real.norm_eq_abs] using hF t
  have htsum_abs : |∑' k, F k t| ≤ ∑' k, |F k t| := by
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hnorm
  have hmul : |∑' k, F k t| * Real.sqrt (MeasureTheory.laguerreWeight α t.1) ≤
      ∑' k, |F k t| * Real.sqrt (MeasureTheory.laguerreWeight α t.1) :=
    (mul_le_mul_of_nonneg_right htsum_abs (Real.sqrt_nonneg _)).trans_eq
      ((hF t).hasSum.mul_right _).tsum_eq.symm
  calc ENNReal.ofReal (|∑' k, F k t| * Real.sqrt (MeasureTheory.laguerreWeight α t.1))
      ≤ ENNReal.ofReal (∑' k, |F k t| * Real.sqrt (MeasureTheory.laguerreWeight α t.1)) :=
        ENNReal.ofReal_le_ofReal hmul
    _ = ∑' k, ENNReal.ofReal (|F k t| * Real.sqrt (MeasureTheory.laguerreWeight α t.1)) :=
        ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
          ((hF t).mul_right _)
    _ ≤ ∑' k, weightedSupNorm α (F k) := tsum_le_tsum fun k ↦ le_weightedSupNorm α (F k) t

/-- Series domination bound: if `|F k t| * √(w_α(t)) ≤ u k` uniformly and `u` is summable, then
`‖(∑' k, F k) √(w_α)‖_C ≤ ENNReal.ofReal (∑' k, u k)`. -/
theorem weightedSupNorm_tsum_le_of_le {ι : Type*} (α : ℝ) (F : ι → Set.Ioi (0 : ℝ) → ℝ)
    {u : ι → ℝ} (hu : Summable u)
    (hbound : ∀ k (t : Set.Ioi (0 : ℝ)),
      |F k t| * Real.sqrt (MeasureTheory.laguerreWeight α t.1) ≤ u k) :
    weightedSupNorm α (fun t ↦ ∑' k, F k t) ≤ ENNReal.ofReal (∑' k, u k) := by
  have hu_nn : ∀ k, 0 ≤ u k := fun k ↦
    (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)).trans (hbound k ⟨1, one_pos⟩)
  have hF_abs : ∀ t : Set.Ioi (0 : ℝ), Summable fun k ↦ |F k t| := by
    intro t
    have hw : 0 < Real.sqrt (MeasureTheory.laguerreWeight α t.1) :=
      Real.sqrt_pos.mpr (MeasureTheory.laguerreWeight_pos α t.2)
    refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun k ↦ ?_)
      (hu.mul_left (Real.sqrt (MeasureTheory.laguerreWeight α t.1))⁻¹)
    calc |F k t| = (Real.sqrt (MeasureTheory.laguerreWeight α t.1))⁻¹ *
          (|F k t| * Real.sqrt (MeasureTheory.laguerreWeight α t.1)) := by field_simp [hw.ne']
      _ ≤ (Real.sqrt (MeasureTheory.laguerreWeight α t.1))⁻¹ * u k :=
          mul_le_mul_of_nonneg_left (hbound k t) (inv_nonneg.mpr hw.le)
  calc weightedSupNorm α (fun t ↦ ∑' k, F k t)
      ≤ ∑' k, weightedSupNorm α (F k) := weightedSupNorm_tsum_le α F hF_abs
    _ ≤ ∑' k, ENNReal.ofReal (u k) := tsum_le_tsum fun k ↦
        (weightedSupNorm_le_iff _ _ _).mpr fun t ↦ ENNReal.ofReal_le_ofReal (hbound k t)
    _ = ENNReal.ofReal (∑' k, u k) := (ENNReal.ofReal_tsum_of_nonneg hu_nn hu).symm

/-! ### 3. Weighted Wiener Spaces `W_s^μ` on `L²(laguerreMeasure α)` -/

/-- Wiener weight `k_bar ^ μ = (max 1 k : ℝ) ^ μ` for `k : ℕ` and `μ : ℝ`. -/
@[expose] def wienerWeight (μ : ℝ) (k : ℕ) : ℝ := (max (1 : ℝ) k) ^ μ

/-- Definitional unfolding of `wienerWeight`. -/
theorem wienerWeight_def (μ : ℝ) (k : ℕ) : wienerWeight μ k = (max (1 : ℝ) k) ^ μ := rfl

/-- Strict positivity of `wienerWeight μ k`. -/
theorem wienerWeight_pos (μ : ℝ) (k : ℕ) : 0 < wienerWeight μ k := by
  rw [wienerWeight_def]
  exact Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (le_max_left 1 _)) μ

/-- `wienerWeight μ 0 = 1`. -/
@[simp, grind =]
theorem wienerWeight_zero (μ : ℝ) : wienerWeight μ 0 = 1 := by
  rw [wienerWeight_def, Nat.cast_zero, max_eq_left zero_le_one, Real.one_rpow]

/-- Exact value `wienerWeight μ k = (k : ℝ) ^ μ` for `1 ≤ k`. -/
theorem wienerWeight_eq_nat {μ : ℝ} {k : ℕ} (hk : 1 ≤ k) :
    wienerWeight μ k = (k : ℝ) ^ μ := by
  rw [wienerWeight_def, max_eq_right (by exact_mod_cast hk)]

/-- For `0 ≤ μ`, `1 ≤ wienerWeight μ k`. -/
theorem one_le_wienerWeight {μ : ℝ} (hμ : 0 ≤ μ) (k : ℕ) : 1 ≤ wienerWeight μ k := by
  rw [wienerWeight_def]; exact Real.one_le_rpow (le_max_left 1 _) hμ

/-- The `k`-th Fourier–Laguerre coefficient `⟨f, ℓ_k^{(α)}⟩` of
`f ∈ Lp ℝ 2 (laguerreMeasure α)`. -/
@[expose] def laguerreCoeff (α : ℝ) (hα : -1 < α)
    (f : MeasureTheory.Lp ℝ 2 (MeasureTheory.laguerreMeasure α)) (k : ℕ) : ℝ :=
  (Polynomial.unitLaguerreHilbertBasis α hα).repr f k

/-- Definitional unfolding of `laguerreCoeff`. -/
theorem laguerreCoeff_def (α : ℝ) (hα : -1 < α)
    (f : MeasureTheory.Lp ℝ 2 (MeasureTheory.laguerreMeasure α)) (k : ℕ) :
    laguerreCoeff α hα f k = (Polynomial.unitLaguerreHilbertBasis α hα).repr f k := rfl

/-- `laguerreCoeff` of `0` vanishes. -/
@[simp, grind =]
theorem laguerreCoeff_zero (α : ℝ) (hα : -1 < α) (k : ℕ) :
    laguerreCoeff α hα 0 k = 0 := by simp [laguerreCoeff_def]

/-- Additivity of `laguerreCoeff`. -/
theorem laguerreCoeff_add (α : ℝ) (hα : -1 < α)
    (f g : MeasureTheory.Lp ℝ 2 (MeasureTheory.laguerreMeasure α)) (k : ℕ) :
    laguerreCoeff α hα (f + g) k = laguerreCoeff α hα f k + laguerreCoeff α hα g k := by
  simp [laguerreCoeff_def]

/-- Negation of `laguerreCoeff`. -/
theorem laguerreCoeff_neg (α : ℝ) (hα : -1 < α)
    (f : MeasureTheory.Lp ℝ 2 (MeasureTheory.laguerreMeasure α)) (k : ℕ) :
    laguerreCoeff α hα (-f) k = -laguerreCoeff α hα f k := by simp [laguerreCoeff_def]

/-- Subtraction of `laguerreCoeff`. -/
theorem laguerreCoeff_sub (α : ℝ) (hα : -1 < α)
    (f g : MeasureTheory.Lp ℝ 2 (MeasureTheory.laguerreMeasure α)) (k : ℕ) :
    laguerreCoeff α hα (f - g) k = laguerreCoeff α hα f k - laguerreCoeff α hα g k := by
  simp [laguerreCoeff_def]

/-- Scalar homogeneity of `laguerreCoeff`. -/
theorem laguerreCoeff_smul (α : ℝ) (hα : -1 < α) (c : ℝ)
    (f : MeasureTheory.Lp ℝ 2 (MeasureTheory.laguerreMeasure α)) (k : ℕ) :
    laguerreCoeff α hα (c • f) k = c * laguerreCoeff α hα f k := by
  simp [laguerreCoeff_def, smul_eq_mul]

/-- Finite-sum linearity of `laguerreCoeff`. -/
theorem laguerreCoeff_finsetSum {ι : Type*} (α : ℝ) (hα : -1 < α) (J : Finset ι)
    (F : ι → MeasureTheory.Lp ℝ 2 (MeasureTheory.laguerreMeasure α)) (k : ℕ) :
    laguerreCoeff α hα (∑ j ∈ J, F j) k = ∑ j ∈ J, laguerreCoeff α hα (F j) k := by
  rw [laguerreCoeff_def, map_sum, lp.coeFn_sum]
  simp [laguerreCoeff_def]

/-- Orthonormality of `laguerreCoeff` on the Laguerre basis. -/
theorem laguerreCoeff_basis (α : ℝ) (hα : -1 < α) (j k : ℕ) :
    laguerreCoeff α hα (Polynomial.unitLaguerreHilbertBasis α hα j) k =
      if j = k then 1 else 0 := by
  rw [laguerreCoeff_def, HilbertBasis.repr_apply_apply,
    orthonormal_iff_ite.mp (Polynomial.unitLaguerreHilbertBasis α hα).orthonormal k j]
  by_cases h : j = k
  · simp [h]
  · simp [h, Ne.symm h]

/-- Integral representation of `laguerreCoeff` on `(0, ∞)`. -/
theorem laguerreCoeff_eq_integral (α : ℝ) (hα : -1 < α)
    (f : MeasureTheory.Lp ℝ 2 (MeasureTheory.laguerreMeasure α)) (k : ℕ) :
    laguerreCoeff α hα f k =
      ∫ t in Set.Ioi (0 : ℝ),
        MeasureTheory.laguerreWeight α t * ((Polynomial.unitLaguerrePoly α k).eval t * f t) := by
  rw [laguerreCoeff_def, HilbertBasis.repr_apply_apply,
    Polynomial.inner_unitLaguerreHilbertBasis_eq_integral]

/-- Membership predicate `f ∈ W_s^μ` for `f ∈ Lp ℝ 2 (laguerreMeasure α)`. -/
@[expose] def InWienerSpace (α : ℝ) (hα : -1 < α) (s : ℝ≥0∞) (μ : ℝ)
    (f : MeasureTheory.Lp ℝ 2 (MeasureTheory.laguerreMeasure α)) : Prop :=
  Memℓp (fun k ↦ wienerWeight μ k * |laguerreCoeff α hα f k|) s

/-- Definitional unfolding of `InWienerSpace`. -/
theorem inWienerSpace_def (α : ℝ) (hα : -1 < α) (s : ℝ≥0∞) (μ : ℝ)
    (f : MeasureTheory.Lp ℝ 2 (MeasureTheory.laguerreMeasure α)) :
    InWienerSpace α hα s μ f =
      Memℓp (fun k ↦ wienerWeight μ k * |laguerreCoeff α hα f k|) s :=
  rfl

/-- Equivalent `Memℓp` characterization of `InWienerSpace`. -/
theorem inWienerSpace_iff (α : ℝ) (hα : -1 < α) (s : ℝ≥0∞) (μ : ℝ)
    (f : MeasureTheory.Lp ℝ 2 (MeasureTheory.laguerreMeasure α)) :
    InWienerSpace α hα s μ f ↔
      Memℓp (fun k ↦ wienerWeight μ k * |laguerreCoeff α hα f k|) s :=
  Iff.rfl

/-- Summability characterization of `InWienerSpace` when `0 < s.toReal` (in particular for
`1 ≤ s < ⊤`). -/
theorem inWienerSpace_iff_summable (α : ℝ) (hα : -1 < α) {s : ℝ≥0∞} (hs : 0 < s.toReal) (μ : ℝ)
    (f : MeasureTheory.Lp ℝ 2 (MeasureTheory.laguerreMeasure α)) :
    InWienerSpace α hα s μ f ↔
      Summable fun k ↦ (wienerWeight μ k * |laguerreCoeff α hα f k|) ^ s.toReal := by
  rw [inWienerSpace_iff, memℓp_gen_iff hs]
  refine summable_congr fun k ↦ ?_
  rw [Real.norm_of_nonneg (mul_nonneg (wienerWeight_pos μ k).le (abs_nonneg _))]

/-- Boundedness characterization of `InWienerSpace` for `s = ⊤`. -/
theorem inWienerSpace_top_iff (α : ℝ) (hα : -1 < α) (μ : ℝ)
    (f : MeasureTheory.Lp ℝ 2 (MeasureTheory.laguerreMeasure α)) :
    InWienerSpace α hα ⊤ μ f ↔
      BddAbove (Set.range fun k ↦ wienerWeight μ k * |laguerreCoeff α hα f k|) := by
  rw [inWienerSpace_iff, memℓp_infty_iff]
  have heq : (fun k ↦ ‖wienerWeight μ k * |laguerreCoeff α hα f k|‖) =
      fun k ↦ wienerWeight μ k * |laguerreCoeff α hα f k| := by
    ext k
    exact Real.norm_of_nonneg (mul_nonneg (wienerWeight_pos μ k).le (abs_nonneg _))
  rw [heq]

/-- `0 ∈ W_s^μ`. -/
theorem inWienerSpace_zero (α : ℝ) (hα : -1 < α) (s : ℝ≥0∞) (μ : ℝ) :
    InWienerSpace α hα s μ 0 := by
  rw [inWienerSpace_iff]
  simpa [laguerreCoeff_zero] using (zero_mem_ℓp' (α := ℕ) (E := fun _ ↦ ℝ) (p := s))

/-- Closure of `W_s^μ` under negation. -/
theorem inWienerSpace_neg {α : ℝ} {hα : -1 < α} {s : ℝ≥0∞} {μ : ℝ}
    {f : MeasureTheory.Lp ℝ 2 (MeasureTheory.laguerreMeasure α)}
    (hf : InWienerSpace α hα s μ f) : InWienerSpace α hα s μ (-f) := by
  simpa [inWienerSpace_iff, laguerreCoeff_neg, abs_neg] using hf

/-- Closure of `W_s^μ` under scalar multiplication. -/
theorem inWienerSpace_smul {α : ℝ} {hα : -1 < α} {s : ℝ≥0∞} {μ : ℝ} (c : ℝ)
    {f : MeasureTheory.Lp ℝ 2 (MeasureTheory.laguerreMeasure α)}
    (hf : InWienerSpace α hα s μ f) : InWienerSpace α hα s μ (c • f) := by
  rw [inWienerSpace_iff] at hf ⊢
  have heq : (fun k ↦ wienerWeight μ k * |laguerreCoeff α hα (c • f) k|) =
      fun k ↦ |c| * (wienerWeight μ k * |laguerreCoeff α hα f k|) := by
    ext k
    rw [laguerreCoeff_smul, abs_mul]
    ring
  rw [heq]
  exact hf.const_mul |c|

/-- Closure of `W_s^μ` under addition. -/
theorem inWienerSpace_add {α : ℝ} {hα : -1 < α} {s : ℝ≥0∞} {μ : ℝ}
    {f g : MeasureTheory.Lp ℝ 2 (MeasureTheory.laguerreMeasure α)}
    (hf : InWienerSpace α hα s μ f) (hg : InWienerSpace α hα s μ g) :
    InWienerSpace α hα s μ (f + g) := by
  rw [inWienerSpace_iff] at hf hg ⊢
  refine Memℓp.mono (hf.add hg) fun k ↦ ?_
  rw [Real.norm_of_nonneg (mul_nonneg (wienerWeight_pos μ k).le (abs_nonneg _)), Pi.add_apply,
    laguerreCoeff_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (wienerWeight_pos μ k).le

/-- Closure of `W_s^μ` under finite sums. -/
theorem inWienerSpace_finsetSum {ι : Type*} {α : ℝ} {hα : -1 < α} {s : ℝ≥0∞} {μ : ℝ}
    (J : Finset ι) (F : ι → MeasureTheory.Lp ℝ 2 (MeasureTheory.laguerreMeasure α))
    (hF : ∀ j ∈ J, InWienerSpace α hα s μ (F j)) :
    InWienerSpace α hα s μ (∑ j ∈ J, F j) := by
  classical
  induction J using Finset.induction_on with
  | empty => simpa using inWienerSpace_zero α hα s μ
  | insert a J ha ih =>
    rw [Finset.sum_insert ha]
    exact inWienerSpace_add (hF a (Finset.mem_insert_self a J))
      (ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj))

/-- Every basis polynomial `ℓ_j^{(α)}` belongs to `W_s^μ`. -/
theorem inWienerSpace_basis (α : ℝ) (hα : -1 < α) (s : ℝ≥0∞) (μ : ℝ) (j : ℕ) :
    InWienerSpace α hα s μ (Polynomial.unitLaguerreHilbertBasis α hα j) := by
  rw [inWienerSpace_iff]
  refine (memℓp_zero ?_).of_exponent_ge bot_le
  refine (Set.finite_singleton j).subset fun k hk ↦ ?_
  by_contra hkj
  have h0 : wienerWeight μ k * |laguerreCoeff α hα (Polynomial.unitLaguerreHilbertBasis α hα j) k| =
      0 := by
    rw [laguerreCoeff_basis, ite_eq_right (Ne.symm hkj), abs_zero, mul_zero]
  exact hk h0

/-- Every finite linear combination of Laguerre basis vectors belongs to `W_s^μ`. -/
theorem inWienerSpace_finsetSum_basis (α : ℝ) (hα : -1 < α) (s : ℝ≥0∞) (μ : ℝ)
    (J : Finset ℕ) (c : ℕ → ℝ) :
    InWienerSpace α hα s μ (∑ j ∈ J, c j • Polynomial.unitLaguerreHilbertBasis α hα j) :=
  inWienerSpace_finsetSum J _ fun j _ ↦
    inWienerSpace_smul (c j) (inWienerSpace_basis α hα s μ j)

/-- Embed an element `f ∈ W_s^μ` into `SequenceSpace.WeightedLp s (wienerWeight μ) _ ℝ`. -/
@[expose] def toWienerWeightedLp (α : ℝ) (hα : -1 < α) (s : ℝ≥0∞) (μ : ℝ)
    (f : MeasureTheory.Lp ℝ 2 (MeasureTheory.laguerreMeasure α))
    (hf : InWienerSpace α hα s μ f) :
    SequenceSpace.WeightedLp s (wienerWeight μ) (wienerWeight_pos μ) ℝ :=
  SequenceSpace.WeightedLp.ofMemℓp (fun k ↦ laguerreCoeff α hα f k) (by
    simpa only [inWienerSpace_def, Real.norm_eq_abs] using hf)

/-- Definitional unfolding of `toWienerWeightedLp`. -/
theorem toWienerWeightedLp_def (α : ℝ) (hα : -1 < α) (s : ℝ≥0∞) (μ : ℝ)
    (f : MeasureTheory.Lp ℝ 2 (MeasureTheory.laguerreMeasure α))
    (hf : InWienerSpace α hα s μ f) :
    toWienerWeightedLp α hα s μ f hf =
      SequenceSpace.WeightedLp.ofMemℓp (fun k ↦ laguerreCoeff α hα f k) (by
        simpa only [inWienerSpace_def, Real.norm_eq_abs] using hf) :=
  rfl

/-- Coordinate evaluation of `toWienerWeightedLp`. -/
@[simp, grind =]
theorem toWienerWeightedLp_apply (α : ℝ) (hα : -1 < α) (s : ℝ≥0∞) (μ : ℝ)
    (f : MeasureTheory.Lp ℝ 2 (MeasureTheory.laguerreMeasure α))
    (hf : InWienerSpace α hα s μ f) (k : ℕ) :
    toWienerWeightedLp α hα s μ f hf k = laguerreCoeff α hα f k :=
  rfl

/-- Wiener norm `‖f‖_{s, μ}` on `Lp ℝ 2 (laguerreMeasure α)`, equal to `‖toWienerWeightedLp‖`
when `f ∈ W_s^μ` and `0` otherwise. -/
@[expose] def wienerNorm (α : ℝ) (hα : -1 < α) (s : ℝ≥0∞) (μ : ℝ)
    (f : MeasureTheory.Lp ℝ 2 (MeasureTheory.laguerreMeasure α)) : ℝ :=
  @dite ℝ (InWienerSpace α hα s μ f) (Classical.propDecidable _)
    (fun hf ↦ ‖toWienerWeightedLp α hα s μ f hf‖) (fun _ ↦ 0)

/-- Definitional unfolding of `wienerNorm`. -/
theorem wienerNorm_def (α : ℝ) (hα : -1 < α) (s : ℝ≥0∞) (μ : ℝ)
    (f : MeasureTheory.Lp ℝ 2 (MeasureTheory.laguerreMeasure α)) :
    wienerNorm α hα s μ f =
      @dite ℝ (InWienerSpace α hα s μ f) (Classical.propDecidable _)
        (fun hf ↦ ‖toWienerWeightedLp α hα s μ f hf‖) (fun _ ↦ 0) :=
  rfl

/-- Nonnegativity of `wienerNorm`. -/
theorem wienerNorm_nonneg (α : ℝ) (hα : -1 < α) (s : ℝ≥0∞) (μ : ℝ)
    (f : MeasureTheory.Lp ℝ 2 (MeasureTheory.laguerreMeasure α)) :
    0 ≤ wienerNorm α hα s μ f := by
  rw [wienerNorm_def]
  split_ifs
  · exact SequenceSpace.WeightedLp.norm_nonneg' _
  · exact le_rfl

/-- Agreement `wienerNorm α hα s μ f = ‖toWienerWeightedLp α hα s μ f hf‖` for `f ∈ W_s^μ`. -/
theorem wienerNorm_eq_weightedLp {α : ℝ} {hα : -1 < α} {s : ℝ≥0∞} {μ : ℝ}
    {f : MeasureTheory.Lp ℝ 2 (MeasureTheory.laguerreMeasure α)}
    (hf : InWienerSpace α hα s μ f) :
    wienerNorm α hα s μ f = ‖toWienerWeightedLp α hα s μ f hf‖ := by
  rw [wienerNorm_def, dite_eq_left_of_eq_true (eq_true hf)]

/-- `wienerNorm` vanishes outside `W_s^μ`. -/
theorem wienerNorm_of_not_mem {α : ℝ} {hα : -1 < α} {s : ℝ≥0∞} {μ : ℝ}
    {f : MeasureTheory.Lp ℝ 2 (MeasureTheory.laguerreMeasure α)}
    (hf : ¬ InWienerSpace α hα s μ f) :
    wienerNorm α hα s μ f = 0 := by
  rw [wienerNorm_def, dite_eq_right_of_eq_false (eq_false hf)]

/-- `wienerNorm α hα s μ 0 = 0`. -/
@[simp, grind =]
theorem wienerNorm_zero (α : ℝ) (hα : -1 < α) (s : ℝ≥0∞) (μ : ℝ) :
    wienerNorm α hα s μ 0 = 0 := by
  have h0 : toWienerWeightedLp α hα s μ 0 (inWienerSpace_zero α hα s μ) = 0 := by
    ext k
    simp [laguerreCoeff_zero]
  rw [wienerNorm_eq_weightedLp (inWienerSpace_zero α hα s μ), h0]
  exact lp.norm_zero
    (E := fun k ↦ SequenceSpace.ScaledNorm (wienerWeight μ k) (wienerWeight_pos μ k) ℝ) (p := s)

/-- Explicit series formula for `wienerNorm` when `1 ≤ s < ⊤`. -/
theorem wienerNorm_eq_tsum {α : ℝ} {hα : -1 < α} {s : ℝ≥0∞} (hs1 : 1 ≤ s) (hs2 : s ≠ ⊤) {μ : ℝ}
    {f : MeasureTheory.Lp ℝ 2 (MeasureTheory.laguerreMeasure α)}
    (hf : InWienerSpace α hα s μ f) :
    wienerNorm α hα s μ f =
      (∑' k, (wienerWeight μ k * |laguerreCoeff α hα f k|) ^ s.toReal) ^ (1 / s.toReal) := by
  have hs0 : 0 < s.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hs1).ne' hs2
  rw [wienerNorm_eq_weightedLp hf, SequenceSpace.WeightedLp.norm_eq_tsum_rpow_mul hs0]
  refine congrArg (· ^ (1 / s.toReal)) (tsum_congr fun k ↦ ?_)
  rw [toWienerWeightedLp_apply, Real.norm_eq_abs]

/-- Explicit power-sum identity `(wienerNorm α hα s μ f) ^ s.toReal = ∑' k, ...` for `1 ≤ s < ⊤`.
-/
theorem wienerNorm_rpow_eq_tsum {α : ℝ} {hα : -1 < α} {s : ℝ≥0∞} (hs1 : 1 ≤ s) (hs2 : s ≠ ⊤)
    {μ : ℝ} {f : MeasureTheory.Lp ℝ 2 (MeasureTheory.laguerreMeasure α)}
    (hf : InWienerSpace α hα s μ f) :
    wienerNorm α hα s μ f ^ s.toReal =
      ∑' k, (wienerWeight μ k * |laguerreCoeff α hα f k|) ^ s.toReal := by
  have hs0 : 0 < s.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hs1).ne' hs2
  rw [wienerNorm_eq_weightedLp hf]
  exact (SequenceSpace.WeightedLp.hasSum_mul_norm_rpow hs0
    (toWienerWeightedLp α hα s μ f hf)).tsum_eq.symm.trans (tsum_congr fun k ↦ by
      rw [toWienerWeightedLp_apply, Real.norm_eq_abs])

/-- Explicit `ℓ¹` sum formula for `wienerNorm` at `s = 1`. -/
theorem wienerNorm_eq_tsum_one {α : ℝ} {hα : -1 < α} {μ : ℝ}
    {f : MeasureTheory.Lp ℝ 2 (MeasureTheory.laguerreMeasure α)}
    (hf : InWienerSpace α hα 1 μ f) :
    wienerNorm α hα 1 μ f = ∑' k, wienerWeight μ k * |laguerreCoeff α hα f k| := by
  rw [wienerNorm_eq_weightedLp hf, SequenceSpace.WeightedLp.norm_eq_tsum_mul_norm_one]
  exact tsum_congr fun k ↦ by rw [toWienerWeightedLp_apply, Real.norm_eq_abs]

/-- Explicit `ℓ^∞` supremum formula for `wienerNorm` at `s = ⊤`. -/
theorem wienerNorm_eq_ciSup {α : ℝ} {hα : -1 < α} {μ : ℝ}
    {f : MeasureTheory.Lp ℝ 2 (MeasureTheory.laguerreMeasure α)}
    (hf : InWienerSpace α hα ⊤ μ f) :
    wienerNorm α hα ⊤ μ f = ⨆ k, wienerWeight μ k * |laguerreCoeff α hα f k| := by
  rw [wienerNorm_eq_weightedLp hf, SequenceSpace.WeightedLp.norm_eq_ciSup_mul]
  exact iSup_congr fun k ↦ by rw [toWienerWeightedLp_apply, Real.norm_eq_abs]

/-- Negation invariance `wienerNorm α hα s μ (-f) = wienerNorm α hα s μ f`. -/
theorem wienerNorm_neg (α : ℝ) (hα : -1 < α) (s : ℝ≥0∞) (μ : ℝ)
    (f : MeasureTheory.Lp ℝ 2 (MeasureTheory.laguerreMeasure α)) :
    wienerNorm α hα s μ (-f) = wienerNorm α hα s μ f := by
  by_cases hf : InWienerSpace α hα s μ f
  · have hnf : InWienerSpace α hα s μ (-f) := inWienerSpace_neg hf
    rw [wienerNorm_eq_weightedLp hnf, wienerNorm_eq_weightedLp hf]
    have heq : toWienerWeightedLp α hα s μ (-f) hnf = -toWienerWeightedLp α hα s μ f hf := by
      ext k
      simp [laguerreCoeff_neg]
    rw [heq]
    exact lp.norm_neg (f := (toWienerWeightedLp α hα s μ f hf).toLp)
  · have hnf : ¬ InWienerSpace α hα s μ (-f) := fun h ↦ hf (by simpa using inWienerSpace_neg h)
    rw [wienerNorm_of_not_mem hnf, wienerNorm_of_not_mem hf]

/-- Scalar homogeneity `wienerNorm α hα s μ (c • f) = |c| * wienerNorm α hα s μ f` for `1 ≤ s`.
-/
theorem wienerNorm_smul {α : ℝ} {hα : -1 < α} {s : ℝ≥0∞} (hs : 1 ≤ s) (μ : ℝ) (c : ℝ)
    (f : MeasureTheory.Lp ℝ 2 (MeasureTheory.laguerreMeasure α)) :
    wienerNorm α hα s μ (c • f) = |c| * wienerNorm α hα s μ f := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  by_cases hf : InWienerSpace α hα s μ f
  · have hcf : InWienerSpace α hα s μ (c • f) := inWienerSpace_smul c hf
    have instFact : Fact (1 ≤ s) := ⟨hs⟩
    have heq : toWienerWeightedLp α hα s μ (c • f) hcf =
        c • toWienerWeightedLp α hα s μ f hf := by
      ext k
      simp [laguerreCoeff_smul]
    rw [wienerNorm_eq_weightedLp hcf, wienerNorm_eq_weightedLp hf, heq, norm_smul, Real.norm_eq_abs]
  · have hcf : ¬ InWienerSpace α hα s μ (c • f) := by
      intro h
      apply hf
      have heq : c⁻¹ • (c • f) = f := inv_smul_smul₀ hc f
      rw [← heq]
      exact inWienerSpace_smul c⁻¹ h
    rw [wienerNorm_of_not_mem hcf, wienerNorm_of_not_mem hf, mul_zero]

/-- Triangle inequality for `wienerNorm` on `W_s^μ` when `1 ≤ s`. -/
theorem wienerNorm_add_le {α : ℝ} {hα : -1 < α} {s : ℝ≥0∞} (hs : 1 ≤ s) {μ : ℝ}
    {f g : MeasureTheory.Lp ℝ 2 (MeasureTheory.laguerreMeasure α)}
    (hf : InWienerSpace α hα s μ f) (hg : InWienerSpace α hα s μ g) :
    wienerNorm α hα s μ (f + g) ≤ wienerNorm α hα s μ f + wienerNorm α hα s μ g := by
  have hfg : InWienerSpace α hα s μ (f + g) := inWienerSpace_add hf hg
  have instFact : Fact (1 ≤ s) := ⟨hs⟩
  have heq : toWienerWeightedLp α hα s μ (f + g) hfg =
      toWienerWeightedLp α hα s μ f hf + toWienerWeightedLp α hα s μ g hg := by
    ext k
    simp [laguerreCoeff_add]
  rw [wienerNorm_eq_weightedLp hfg, wienerNorm_eq_weightedLp hf, wienerNorm_eq_weightedLp hg, heq]
  exact norm_add_le _ _

/-- Exact `wienerNorm` of a single Laguerre basis vector `ℓ_j^{(α)}` for `1 ≤ s`. -/
theorem wienerNorm_basis {α : ℝ} {hα : -1 < α} {s : ℝ≥0∞} (hs : 1 ≤ s) (μ : ℝ) (j : ℕ) :
    wienerNorm α hα s μ (Polynomial.unitLaguerreHilbertBasis α hα j) = wienerWeight μ j := by
  classical
  have hb := inWienerSpace_basis α hα s μ j
  have heq : toWienerWeightedLp α hα s μ (Polynomial.unitLaguerreHilbertBasis α hα j) hb =
      SequenceSpace.WeightedLp.single s j (1 : ℝ) := by
    ext k
    by_cases h : j = k <;> simp [laguerreCoeff_basis, h]
  rw [wienerNorm_eq_weightedLp hb, heq,
    SequenceSpace.WeightedLp.norm_single (zero_lt_one.trans_le hs), norm_one, mul_one]

/-- Exact Fourier–Laguerre coefficient of a finite linear combination of basis vectors. -/
theorem laguerreCoeff_finsetSum_basis (α : ℝ) (hα : -1 < α) (J : Finset ℕ) (c : ℕ → ℝ) (k : ℕ) :
    laguerreCoeff α hα (∑ j ∈ J, c j • Polynomial.unitLaguerreHilbertBasis α hα j) k =
      if k ∈ J then c k else 0 := by
  classical
  rw [laguerreCoeff_finsetSum]
  have hterm : ∀ j ∈ J,
      laguerreCoeff α hα (c j • Polynomial.unitLaguerreHilbertBasis α hα j) k =
        if j = k then c k else 0 := fun j _ ↦ by
    rw [laguerreCoeff_smul, laguerreCoeff_basis]
    split_ifs with h <;> simp [h]
  rw [Finset.sum_congr rfl hterm]
  simp [Finset.sum_ite_eq']

/-- Finite-sum bound for `wienerNorm` on linear combinations of basis vectors when `1 ≤ s`. -/
theorem wienerNorm_finsetSum_basis_le {α : ℝ} {hα : -1 < α} {s : ℝ≥0∞} (hs : 1 ≤ s) (μ : ℝ)
    (J : Finset ℕ) (c : ℕ → ℝ) :
    wienerNorm α hα s μ (∑ j ∈ J, c j • Polynomial.unitLaguerreHilbertBasis α hα j) ≤
      ∑ j ∈ J, |c j| * wienerWeight μ j := by
  classical
  induction J using Finset.induction_on with
  | empty => simp
  | insert a J ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha_mem := inWienerSpace_smul (c a) (inWienerSpace_basis α hα s μ a)
    have hJ_mem := inWienerSpace_finsetSum_basis α hα s μ J c
    calc wienerNorm α hα s μ
          (c a • Polynomial.unitLaguerreHilbertBasis α hα a +
            ∑ j ∈ J, c j • Polynomial.unitLaguerreHilbertBasis α hα j)
        ≤ wienerNorm α hα s μ (c a • Polynomial.unitLaguerreHilbertBasis α hα a) +
            wienerNorm α hα s μ (∑ j ∈ J, c j • Polynomial.unitLaguerreHilbertBasis α hα j) :=
          wienerNorm_add_le hs ha_mem hJ_mem
      _ = |c a| * wienerWeight μ a +
            wienerNorm α hα s μ (∑ j ∈ J, c j • Polynomial.unitLaguerreHilbertBasis α hα j) := by
          rw [wienerNorm_smul hs μ (c a), wienerNorm_basis hs μ a]
      _ ≤ |c a| * wienerWeight μ a + ∑ j ∈ J, |c j| * wienerWeight μ j :=
          add_le_add le_rfl ih

/-- Uniform `W_s^μ`-norm bound `‖∑_{j ∈ J} c_j ℓ_j‖_{s, μ} ≤ (#J)^{1/s} B` whenever
`wienerWeight μ j * |c j| ≤ B` on `J` and `1 ≤ s`. -/
theorem wienerNorm_finsetSum_basis_le_card_rpow {α : ℝ} {hα : -1 < α} {s : ℝ≥0∞} (hs : 1 ≤ s)
    (μ : ℝ) (J : Finset ℕ) (c : ℕ → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hc : ∀ j ∈ J, wienerWeight μ j * |c j| ≤ B) :
    wienerNorm α hα s μ (∑ j ∈ J, c j • Polynomial.unitLaguerreHilbertBasis α hα j) ≤
      (J.card : ℝ) ^ invExp s * B := by
  classical
  have hmem := inWienerSpace_finsetSum_basis α hα s μ J c
  rcases eq_or_ne s ⊤ with rfl | hs_top
  · rw [wienerNorm_eq_ciSup hmem, invExp_top, Real.rpow_zero, one_mul]
    refine ciSup_le fun k ↦ ?_
    rw [laguerreCoeff_finsetSum_basis]
    split_ifs with hk
    · exact hc k hk
    · simpa [abs_zero, mul_zero] using hB
  · have hs0 : 0 < s.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hs).ne' hs_top
    have hpow : wienerNorm α hα s μ
        (∑ j ∈ J, c j • Polynomial.unitLaguerreHilbertBasis α hα j) ^ s.toReal ≤
        (J.card : ℝ) * B ^ s.toReal := by
      rw [wienerNorm_rpow_eq_tsum hs hs_top hmem]
      have hterm : (fun k ↦ (wienerWeight μ k *
          |laguerreCoeff α hα (∑ j ∈ J, c j • Polynomial.unitLaguerreHilbertBasis α hα j) k|) ^
            s.toReal) = fun k ↦ if k ∈ J then (wienerWeight μ k * |c k|) ^ s.toReal else 0 := by
        ext k
        rw [laguerreCoeff_finsetSum_basis]
        split_ifs with hk
        · rfl
        · simp [abs_zero, mul_zero, Real.zero_rpow hs0.ne']
      rw [hterm, tsum_eq_sum (s := J) fun k hk ↦ by simp [hk],
        Finset.sum_congr rfl fun j hj ↦ ite_eq_left hj]
      calc ∑ j ∈ J, (wienerWeight μ j * |c j|) ^ s.toReal
          ≤ ∑ _j ∈ J, B ^ s.toReal := Finset.sum_le_sum fun j hj ↦
            Real.rpow_le_rpow (mul_nonneg (wienerWeight_pos μ j).le (abs_nonneg _)) (hc j hj)
              hs0.le
        _ = (J.card : ℝ) * B ^ s.toReal := by simp [Finset.sum_const, nsmul_eq_mul]
    have hrhs_nn : 0 ≤ (J.card : ℝ) ^ invExp s * B :=
      mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) hB
    rw [← Real.rpow_le_rpow_iff (wienerNorm_nonneg α hα s μ _) hrhs_nn hs0]
    refine hpow.trans_eq ?_
    rw [Real.mul_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) hB,
      ← Real.rpow_mul (Nat.cast_nonneg _), invExp_eq_inv_toReal, inv_mul_cancel₀ hs0.ne',
      Real.rpow_one]

/-- Coordinatewise bound `wienerWeight μ k * |laguerreCoeff α hα f k| ≤ wienerNorm α hα s μ f`
for `1 ≤ s` and `f ∈ W_s^μ`. -/
theorem wienerWeight_mul_abs_laguerreCoeff_le_wienerNorm {α : ℝ} {hα : -1 < α} {s : ℝ≥0∞}
    (hs : 1 ≤ s) {μ : ℝ} {f : MeasureTheory.Lp ℝ 2 (MeasureTheory.laguerreMeasure α)}
    (hf : InWienerSpace α hα s μ f) (k : ℕ) :
    wienerWeight μ k * |laguerreCoeff α hα f k| ≤ wienerNorm α hα s μ f := by
  rw [wienerNorm_eq_weightedLp hf]
  simpa only [toWienerWeightedLp_apply, Real.norm_eq_abs] using
    SequenceSpace.WeightedLp.norm_mul_apply_le_norm (zero_lt_one.trans_le hs).ne'
      (toWienerWeightedLp α hα s μ f hf) k

/-- The unit ball of the weighted Wiener space `W_s^μ`. -/
@[expose] def wienerBall (α : ℝ) (hα : -1 < α) (s : ℝ≥0∞) (μ : ℝ) :
    Set (MeasureTheory.Lp ℝ 2 (MeasureTheory.laguerreMeasure α)) :=
  {f | InWienerSpace α hα s μ f ∧ wienerNorm α hα s μ f ≤ 1}

/-- Definitional unfolding of `wienerBall`. -/
theorem wienerBall_def (α : ℝ) (hα : -1 < α) (s : ℝ≥0∞) (μ : ℝ) :
    wienerBall α hα s μ = {f | InWienerSpace α hα s μ f ∧ wienerNorm α hα s μ f ≤ 1} := rfl

/-- Membership characterization for `wienerBall`. -/
@[simp, grind =]
theorem mem_wienerBall_iff {α : ℝ} {hα : -1 < α} {s : ℝ≥0∞} {μ : ℝ}
    {f : MeasureTheory.Lp ℝ 2 (MeasureTheory.laguerreMeasure α)} :
    f ∈ wienerBall α hα s μ ↔ InWienerSpace α hα s μ f ∧ wienerNorm α hα s μ f ≤ 1 := Iff.rfl

/-- `0 ∈ wienerBall α hα s μ`. -/
theorem zero_mem_wienerBall (α : ℝ) (hα : -1 < α) (s : ℝ≥0∞) (μ : ℝ) :
    (0 : MeasureTheory.Lp ℝ 2 (MeasureTheory.laguerreMeasure α)) ∈ wienerBall α hα s μ :=
  ⟨inWienerSpace_zero α hα s μ, by simp⟩

/-- Symmetry of `wienerBall` under negation. -/
theorem neg_mem_wienerBall {α : ℝ} {hα : -1 < α} {s : ℝ≥0∞} {μ : ℝ}
    {f : MeasureTheory.Lp ℝ 2 (MeasureTheory.laguerreMeasure α)}
    (hf : f ∈ wienerBall α hα s μ) : -f ∈ wienerBall α hα s μ :=
  ⟨inWienerSpace_neg hf.1, (wienerNorm_neg α hα s μ f).symm ▸ hf.2⟩

/-! ### 4. Differentiation Formula and Muckenhoupt Derivative Scale -/

/-- Exact `r`-th derivative formula for `ℓ_k^{(α)}` when `r ≤ k`. -/
theorem lemma_diff_ge (α : ℝ) {r k : ℕ} (hrk : r ≤ k) (t : ℝ) :
    iteratedDeriv r (fun x : ℝ ↦ (Polynomial.unitLaguerrePoly α k).eval x) t =
      (-1 : ℝ) ^ r * Real.sqrt ((k ! : ℝ) / ((k - r)! : ℝ)) *
        (Polynomial.unitLaguerrePoly (α + r) (k - r)).eval t := by
  rw [Polynomial.iteratedDeriv_eval_unitLaguerrePoly,
    Polynomial.iterate_derivative_unitLaguerrePoly α r k, ite_eq_left hrk,
    Polynomial.eval_mul, Polynomial.eval_C]

/-- Exact vanishing of the `r`-th derivative of `ℓ_k^{(α)}` when `k < r`. -/
theorem lemma_diff_lt (α : ℝ) {r k : ℕ} (hkr : k < r) (t : ℝ) :
    iteratedDeriv r (fun x : ℝ ↦ (Polynomial.unitLaguerrePoly α k).eval x) t = 0 := by
  rw [Polynomial.iteratedDeriv_eval_unitLaguerrePoly,
    Polynomial.iterate_derivative_unitLaguerrePoly α r k, ite_eq_right (Nat.not_le_of_lt hkr),
    Polynomial.eval_zero]

/-- Combined `r`-th derivative formula for `ℓ_k^{(α)}`. -/
theorem lemma_diff (α : ℝ) (r k : ℕ) (t : ℝ) :
    iteratedDeriv r (fun x : ℝ ↦ (Polynomial.unitLaguerrePoly α k).eval x) t =
      if r ≤ k then
        (-1 : ℝ) ^ r * Real.sqrt ((k ! : ℝ) / ((k - r)! : ℝ)) *
          (Polynomial.unitLaguerrePoly (α + r) (k - r)).eval t
      else 0 := by
  by_cases hrk : r ≤ k
  · rw [ite_eq_left hrk, lemma_diff_ge α hrk t]
  · rw [ite_eq_right hrk, lemma_diff_lt α (Nat.lt_of_not_le hrk) t]

/-- Weighted reduction identity `(ℓ_k^{(α)})^{(r)}(t) √(w_α(t)) = (-1)^r √(k!/(k-r)!)
t^{-r/2} φ_{k-r}^{(α+r)}(t)` for `r ≤ k` and `0 < t`. -/
theorem reduction_identity (α : ℝ) {r k : ℕ} (hrk : r ≤ k) {t : ℝ} (ht : 0 < t) :
    iteratedDeriv r (fun x : ℝ ↦ (Polynomial.unitLaguerrePoly α k).eval x) t *
        Real.sqrt (MeasureTheory.laguerreWeight α t) =
      (-1 : ℝ) ^ r * Real.sqrt ((k ! : ℝ) / ((k - r)! : ℝ)) *
        t ^ (-(r : ℝ) / 2) * Real.laguerreFun (α + r) (k - r) t :=
  Real.iteratedDeriv_unitLaguerrePoly_mul_sqrt_laguerreWeight α hrk ht

/-- Uniform Muckenhoupt bound for `j = 0`: `‖ℓ_k^{(α)} √(w_α)‖_C ≤ C` for `0 ≤ α`. -/
theorem laguerreFun_uniform_bound {α : ℝ} (hα : 0 ≤ α) :
    ∃ c > 0, ∀ k : ℕ,
      weightedSupNorm α (fun t ↦ (Polynomial.unitLaguerrePoly α k).eval t.1) ≤
        ENNReal.ofReal c := by
  obtain ⟨c, hc, hbd⟩ := Real.exists_abs_laguerreFun_le hα
  refine ⟨c, hc, fun k ↦ (weightedSupNorm_le_ofReal_iff _ _ hc.le).mpr fun t ↦ ?_⟩
  rw [show |(Polynomial.unitLaguerrePoly α k).eval t.1| *
      Real.sqrt (MeasureTheory.laguerreWeight α t.1) = |Real.laguerreFun α k t.1| by
    rw [Real.laguerreFun_eq_eval_mul_sqrt_laguerreWeight α k t.2, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _)]]
  exact hbd k t.2

private lemma factorial_div_sub_le_pow {j k : ℕ} (hjk : j ≤ k) :
    (k ! : ℝ) / ((k - j)! : ℝ) ≤ (k : ℝ) ^ j := by
  induction j with
  | zero => simp [Nat.cast_ne_zero.mpr k.factorial_ne_zero]
  | succ j ih =>
    have hj : j ≤ k := Nat.le_of_succ_le hjk
    have hstep : k - j = (k - (j + 1)) + 1 := by omega
    have hkj : (0 : ℝ) < ((k - (j + 1))! : ℝ) :=
      Nat.cast_pos.mpr (k - (j + 1)).factorial_pos
    have hfac : ((k - j)! : ℝ) = ((k - j : ℕ) : ℝ) * ((k - (j + 1))! : ℝ) := by
      rw [hstep, Nat.factorial_succ, Nat.cast_mul, ← hstep]
    have hcast : ((k - j : ℕ) : ℝ) = (k : ℝ) - j := Nat.cast_sub hj
    have hkj_pos : (0 : ℝ) < (k : ℝ) - j := by
      rw [← hcast]; exact Nat.cast_pos.mpr (by omega)
    calc (k ! : ℝ) / ((k - (j + 1))! : ℝ)
        = ((k ! : ℝ) / ((k - j)! : ℝ)) * ((k : ℝ) - j) := by
          rw [hfac, ← hcast]; field_simp [hkj.ne', hkj_pos.ne']
      _ ≤ (k : ℝ) ^ j * (k : ℝ) := by
          gcongr
          · exact ih hj
          · linarith [Nat.cast_nonneg (α := ℝ) j]
      _ = (k : ℝ) ^ (j + 1) := by rw [pow_succ]

private lemma exists_muckenhoupt_deriv_const {α : ℝ} (hα : 0 ≤ α) (j : ℕ) :
    ∃ c > 0, ∀ k : ℕ, j ≤ k →
      weightedSupNorm α
          (fun t ↦ iteratedDeriv j (fun x : ℝ ↦ (Polynomial.unitLaguerrePoly α k).eval x) t.1) ≤
        ENNReal.ofReal (c * (k : ℝ) ^ j) := by
  rcases eq_or_ne j 0 with rfl | hj0
  · obtain ⟨c, hc, hbd⟩ := laguerreFun_uniform_bound hα
    exact ⟨c, hc, fun k _ ↦ by simpa using hbd k⟩
  have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
  obtain ⟨C, hC, hMuck⟩ := Real.exists_muckenhoupt_laguerreFun_bounds (by positivity : 0 ≤ α + j)
  let A : ℝ := 2 * α + 6
  have hA : 0 < A := by positivity
  refine ⟨C * A ^ ((j : ℝ) / 2), by positivity, fun k hjk ↦ ?_⟩
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (hj1.trans hjk)
  have hk_pos : (0 : ℝ) < k := lt_of_lt_of_le zero_lt_one hk1
  rw [weightedSupNorm_le_ofReal_iff _ _ (by positivity)]
  intro t
  have ht : 0 < t.1 := t.2
  let m : ℕ := k - j
  let ν : ℝ := 4 * (m : ℝ) + 2 * (α + j) + 2
  have hν_pos : 0 < ν := by positivity
  have hν_le : ν ≤ A * k := by
    dsimp [ν, m, A]; rw [Nat.cast_sub hjk]
    nlinarith [hk1, show (1 : ℝ) ≤ j from by exact_mod_cast hj1]
  have hred : |iteratedDeriv j (fun x : ℝ ↦ (Polynomial.unitLaguerrePoly α k).eval x) t.1| *
      Real.sqrt (MeasureTheory.laguerreWeight α t.1) =
      Real.sqrt ((k ! : ℝ) / ((k - j)! : ℝ)) *
        (t.1 ^ (-(j : ℝ) / 2) * |Real.laguerreFun (α + j) m t.1|) := by
    rw [← abs_of_nonneg (Real.sqrt_nonneg (MeasureTheory.laguerreWeight α t.1)), ← abs_mul,
      reduction_identity α hjk ht, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
      one_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.rpow_nonneg ht.le _)]
    dsimp [m]; ring
  have hphi : t.1 ^ (-(j : ℝ) / 2) * |Real.laguerreFun (α + j) m t.1| ≤
      C * ν ^ ((j : ℝ) / 2) := by
    rcases le_or_gt t.1 (1 / ν) with ht_small | ht_big
    · have hbd1 := (hMuck m ht).1 ht_small
      have hpow_t : t.1 ^ (-(j : ℝ) / 2) * t.1 ^ ((α + j) / 2) = t.1 ^ (α / 2) := by
        rw [← Real.rpow_add ht]; congr 1; ring
      have ht_pow : t.1 ^ (α / 2) ≤ ν ^ (-α / 2) := by
        calc t.1 ^ (α / 2) ≤ (1 / ν) ^ (α / 2) := Real.rpow_le_rpow ht.le ht_small (by positivity)
          _ = ν ^ (-α / 2) := by
              rw [one_div, Real.inv_rpow hν_pos.le, ← Real.rpow_neg hν_pos.le, neg_div]
      calc t.1 ^ (-(j : ℝ) / 2) * |Real.laguerreFun (α + j) m t.1|
          ≤ t.1 ^ (-(j : ℝ) / 2) * (C * (t.1 * ν) ^ ((α + j) / 2)) :=
            mul_le_mul_of_nonneg_left hbd1 (Real.rpow_nonneg ht.le _)
        _ = C * (t.1 ^ (α / 2) * ν ^ ((α + j) / 2)) := by
            rw [Real.mul_rpow ht.le hν_pos.le, ← hpow_t]; ring
        _ ≤ C * (ν ^ (-α / 2) * ν ^ ((α + j) / 2)) := by gcongr
        _ = C * ν ^ ((j : ℝ) / 2) := by rw [← Real.rpow_add hν_pos]; congr 2; ring
    · have hinv : t.1⁻¹ ≤ ν := (inv_le_comm₀ ht hν_pos).mpr (by simpa [one_div] using ht_big.le)
      have ht_pow : t.1 ^ (-(j : ℝ) / 2) ≤ ν ^ ((j : ℝ) / 2) := by
        calc t.1 ^ (-(j : ℝ) / 2) = (t.1⁻¹) ^ ((j : ℝ) / 2) := by
              rw [Real.inv_rpow ht.le, ← Real.rpow_neg ht.le, neg_div]
          _ ≤ ν ^ ((j : ℝ) / 2) := Real.rpow_le_rpow (inv_nonneg.mpr ht.le) hinv (by positivity)
      calc t.1 ^ (-(j : ℝ) / 2) * |Real.laguerreFun (α + j) m t.1|
          ≤ ν ^ ((j : ℝ) / 2) * C := mul_le_mul ht_pow (hMuck m ht).2 (abs_nonneg _) (by positivity)
        _ = C * ν ^ ((j : ℝ) / 2) := mul_comm _ _
  have hν_pow : ν ^ ((j : ℝ) / 2) ≤ A ^ ((j : ℝ) / 2) * (k : ℝ) ^ ((j : ℝ) / 2) := by
    rw [← Real.mul_rpow hA.le hk_pos.le]
    exact Real.rpow_le_rpow hν_pos.le hν_le (by positivity)
  have hsqrt_k : Real.sqrt ((k ! : ℝ) / ((k - j)! : ℝ)) ≤ (k : ℝ) ^ ((j : ℝ) / 2) := by
    calc Real.sqrt ((k ! : ℝ) / ((k - j)! : ℝ))
        ≤ Real.sqrt ((k : ℝ) ^ j) := Real.sqrt_le_sqrt (factorial_div_sub_le_pow hjk)
      _ = (k : ℝ) ^ ((j : ℝ) / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (k : ℝ) j, ← Real.rpow_mul hk_pos.le,
            mul_one_div]
  have hk_split : (k : ℝ) ^ ((j : ℝ) / 2) * (k : ℝ) ^ ((j : ℝ) / 2) = (k : ℝ) ^ j := by
    rw [← Real.rpow_add hk_pos, add_halves, Real.rpow_natCast]
  rw [hred]
  calc Real.sqrt ((k ! : ℝ) / ((k - j)! : ℝ)) *
        (t.1 ^ (-(j : ℝ) / 2) * |Real.laguerreFun (α + j) m t.1|)
      ≤ (k : ℝ) ^ ((j : ℝ) / 2) * (C * ν ^ ((j : ℝ) / 2)) :=
        mul_le_mul hsqrt_k hphi (by positivity) (by positivity)
    _ ≤ (k : ℝ) ^ ((j : ℝ) / 2) * (C * (A ^ ((j : ℝ) / 2) * (k : ℝ) ^ ((j : ℝ) / 2))) := by
        gcongr
    _ = C * A ^ ((j : ℝ) / 2) * (k : ℝ) ^ j := by
        calc _ = C * A ^ ((j : ℝ) / 2) * ((k : ℝ) ^ ((j : ℝ) / 2) * (k : ℝ) ^ ((j : ℝ) / 2)) := by
              ring
          _ = C * A ^ ((j : ℝ) / 2) * (k : ℝ) ^ j := by rw [hk_split]

/-- **Muckenhoupt derivative scale**: for `0 ≤ α` and `1 ≤ r`,
`‖(ℓ_k^{(α)})^{(j)} √(w_α)‖_C ≤ c * k ^ j` uniformly for `1 ≤ j ≤ r` and `j ≤ k`. -/
theorem lemma_scale {α : ℝ} (hα : 0 ≤ α) {r : ℕ} (hr : 1 ≤ r) :
    ∃ c > 0, ∀ j, 1 ≤ j → j ≤ r → ∀ k, j ≤ k →
      weightedSupNorm α
          (fun t ↦ iteratedDeriv j (fun x : ℝ ↦ (Polynomial.unitLaguerrePoly α k).eval x) t.1) ≤
        ENNReal.ofReal (c * (k : ℝ) ^ j) := by
  choose c_fn hc_pos hc_bd using fun j ↦ exists_muckenhoupt_deriv_const hα j
  let c : ℝ := ∑ j ∈ Finset.Icc 1 r, c_fn j
  have hc : 0 < c := Finset.sum_pos (fun j _ ↦ hc_pos j) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hr⟩⟩
  refine ⟨c, hc, fun j hj1 hjr k hjk ↦ ?_⟩
  have hle : c_fn j ≤ c :=
    Finset.single_le_sum (fun i _ ↦ (hc_pos i).le) (Finset.mem_Icc.mpr ⟨hj1, hjr⟩)
  refine (hc_bd j k hjk).trans (ENNReal.ofReal_le_ofReal ?_)
  exact mul_le_mul_of_nonneg_right hle (by positivity)

/-- Combined uniform Muckenhoupt scale bound over all `0 ≤ j ≤ r` and all `k : ℕ`:
`‖(ℓ_k^{(α)})^{(j)} √(w_α)‖_C ≤ c * (max 1 k) ^ r`. -/
theorem lemma_scale_all {α : ℝ} (hα : 0 ≤ α) (r : ℕ) :
    ∃ c > 0, ∀ j ≤ r, ∀ k : ℕ,
      weightedSupNorm α
          (fun t ↦ iteratedDeriv j (fun x : ℝ ↦ (Polynomial.unitLaguerrePoly α k).eval x) t.1) ≤
        ENNReal.ofReal (c * (max (1 : ℝ) k) ^ r) := by
  choose c_fn hc_pos hc_bd using fun j ↦ exists_muckenhoupt_deriv_const hα j
  let c : ℝ := ∑ j ∈ Finset.range (r + 1), c_fn j
  have hc : 0 < c :=
    Finset.sum_pos (fun j _ ↦ hc_pos j) ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ r)⟩
  refine ⟨c, hc, fun j hj k ↦ ?_⟩
  by_cases hjk : j ≤ k
  · have hle : c_fn j ≤ c :=
      Finset.single_le_sum (fun i _ ↦ (hc_pos i).le)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
    have hpow : (k : ℝ) ^ j ≤ (max (1 : ℝ) k) ^ r := by
      calc (k : ℝ) ^ j ≤ (max (1 : ℝ) k) ^ j :=
            pow_le_pow_left₀ (Nat.cast_nonneg k) (le_max_right 1 _) j
        _ ≤ (max (1 : ℝ) k) ^ r := pow_le_pow_right₀ (le_max_left 1 _) hj
    refine (hc_bd j k hjk).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul hle hpow (by positivity) hc.le
  · have hzero : (fun t : Set.Ioi (0 : ℝ) ↦
        iteratedDeriv j (fun x : ℝ ↦ (Polynomial.unitLaguerrePoly α k).eval x) t.1) = 0 := by
      ext t
      exact lemma_diff_lt α (Nat.lt_of_not_le hjk) t.1
    rw [hzero, weightedSupNorm_zero]
    exact bot_le

/-! ### 5. Summation Methods `S_N^ν` and Qualification Class `S^θ` -/

/-- The finite summation approximation operator
`S_N^ν y (t) = ∑_{k = 0}^N ν_k^N y_k ℓ_k^{(α)}(t)`. -/
@[expose] def summationApprox (α : ℝ) (ν : ℕ → ℕ → ℝ) (N : ℕ) (y : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (N + 1), ν N k * y k * (Polynomial.unitLaguerrePoly α k).eval t

/-- Definitional unfolding of `summationApprox`. -/
theorem summationApprox_def (α : ℝ) (ν : ℕ → ℕ → ℝ) (N : ℕ) (y : ℕ → ℝ) (t : ℝ) :
    summationApprox α ν N y t =
      ∑ k ∈ Finset.range (N + 1), ν N k * y k * (Polynomial.unitLaguerrePoly α k).eval t :=
  rfl

private lemma contDiff_eval_unitLaguerrePoly (α : ℝ) (k : ℕ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun x : ℝ ↦ (Polynomial.unitLaguerrePoly α k).eval x) := by
  induction Polynomial.unitLaguerrePoly α k using Polynomial.induction_on' with
  | add f g fc gc => simpa using fc.add gc
  | monomial m a => simpa using contDiff_const.mul (contDiff_id.pow m)

/-- Smoothness of `summationApprox α ν N y`. -/
theorem summationApprox_contDiff (α : ℝ) (ν : ℕ → ℕ → ℝ) (N : ℕ) (y : ℕ → ℝ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (summationApprox α ν N y) := by
  have heq : summationApprox α ν N y = fun t ↦
      ∑ k ∈ Finset.range (N + 1), ν N k * y k * (Polynomial.unitLaguerrePoly α k).eval t :=
    rfl
  rw [heq]
  exact ContDiff.sum fun k _ ↦
    contDiff_const.mul (contDiff_eval_unitLaguerrePoly α k n)

/-- Continuity of `summationApprox α ν N y` on `ℝ`. -/
theorem summationApprox_continuous (α : ℝ) (ν : ℕ → ℕ → ℝ) (N : ℕ) (y : ℕ → ℝ) :
    Continuous (summationApprox α ν N y) :=
  (summationApprox_contDiff α ν N y 0).continuous

/-- Continuity of `summationApprox α ν N y` on `(0, ∞)`. -/
theorem summationApprox_continuousOn (α : ℝ) (ν : ℕ → ℕ → ℝ) (N : ℕ) (y : ℕ → ℝ) :
    ContinuousOn (summationApprox α ν N y) (Set.Ioi (0 : ℝ)) :=
  (summationApprox_continuous α ν N y).continuousOn

/-- Linearity of `summationApprox` in the difference `y₁ - y₂`. -/
theorem summationApprox_sub (α : ℝ) (ν : ℕ → ℕ → ℝ) (N : ℕ) (y₁ y₂ : ℕ → ℝ) (t : ℝ) :
    summationApprox α ν N y₁ t - summationApprox α ν N y₂ t =
      summationApprox α ν N (y₁ - y₂) t := by
  simp only [summationApprox_def, Pi.sub_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Linearity of `summationApprox` in the filter difference `ν₁ - ν₂`. -/
theorem summationApprox_sub_array (α : ℝ) (ν₁ ν₂ : ℕ → ℕ → ℝ) (N : ℕ) (y : ℕ → ℝ) (t : ℝ) :
    summationApprox α ν₁ N y t - summationApprox α ν₂ N y t =
      ∑ k ∈ Finset.range (N + 1),
        (ν₁ N k - ν₂ N k) * y k * (Polynomial.unitLaguerrePoly α k).eval t := by
  simp only [summationApprox_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Termwise `r`-th derivative of `summationApprox α ν N y`. -/
theorem iteratedDeriv_summationApprox (α : ℝ) (ν : ℕ → ℕ → ℝ) (N : ℕ) (y : ℕ → ℝ)
    (r : ℕ) (t : ℝ) :
    iteratedDeriv r (summationApprox α ν N y) t =
      ∑ k ∈ Finset.range (N + 1),
        ν N k * y k *
          iteratedDeriv r (fun x : ℝ ↦ (Polynomial.unitLaguerrePoly α k).eval x) t := by
  have heq : summationApprox α ν N y = fun x : ℝ ↦
      ∑ k ∈ Finset.range (N + 1),
        ν N k * y k * (Polynomial.unitLaguerrePoly α k).eval x :=
    funext (summationApprox_def α ν N y)
  rw [heq, iteratedDeriv_fun_sum (fun k _ ↦
    (contDiff_const.mul (contDiff_eval_unitLaguerrePoly α k r)).contDiffAt)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact iteratedDeriv_const_mul (ν N k * y k) (contDiff_eval_unitLaguerrePoly α k r).contDiffAt

/-- Truncated form of `iteratedDeriv r (summationApprox α ν N y)` summed over `Finset.Icc r N`,
using `(ℓ_k^{(α)})^{(r)} = 0` for `k < r`. -/
theorem iteratedDeriv_summationApprox_eq_Icc (α : ℝ) (ν : ℕ → ℕ → ℝ) (N : ℕ) (y : ℕ → ℝ)
    (r : ℕ) (t : ℝ) :
    iteratedDeriv r (summationApprox α ν N y) t =
      ∑ k ∈ Finset.Icc r N,
        ν N k * y k *
          iteratedDeriv r (fun x : ℝ ↦ (Polynomial.unitLaguerrePoly α k).eval x) t := by
  rw [iteratedDeriv_summationApprox]
  by_cases hrN : r ≤ N
  · have hsub : Finset.Icc r N ⊆ Finset.range (N + 1) := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le hk.2)
    symm
    refine Finset.sum_subset hsub fun k hk hk' ↦ ?_
    rw [Finset.mem_range, Nat.lt_succ_iff] at hk
    rw [Finset.mem_Icc, not_and] at hk'
    have hlt : k < r := Nat.lt_of_not_ge fun h ↦ hk' h hk
    rw [lemma_diff_lt α hlt t, mul_zero]
  · have hlt : N < r := Nat.lt_of_not_ge hrN
    rw [Finset.Icc_eq_empty_of_lt hlt, Finset.sum_empty]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hklt : k < r := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans_lt hlt
    rw [lemma_diff_lt α hklt t, mul_zero]

/-- Smoothness of `iteratedDeriv r (summationApprox α ν N y)`, hence continuity on `(0, ∞)`. -/
theorem continuousOn_iteratedDeriv_summationApprox (α : ℝ) (ν : ℕ → ℕ → ℝ) (N : ℕ)
    (y : ℕ → ℝ) (r : ℕ) :
    ContinuousOn (iteratedDeriv r (summationApprox α ν N y)) (Set.Ioi (0 : ℝ)) :=
  ((summationApprox_contDiff α ν N y r).continuous_iteratedDeriv' r).continuousOn

/-- Qualification condition `\mathcal{S}^\theta` on a triangular summation array `ν`:
`0 < θ`, `0 < Cν`, and `|1 - ν_k^N| ≤ Cν (k / N)^θ` for all `N ≥ 1` and `k ≤ N`. -/
@[expose] def IsSummationClass (θ Cν : ℝ) (ν : ℕ → ℕ → ℝ) : Prop :=
  0 < θ ∧ 0 < Cν ∧ ∀ N ≥ 1, ∀ k ≤ N, |1 - ν N k| ≤ Cν * ((k : ℝ) / N) ^ θ

/-- Definitional unfolding of `IsSummationClass`. -/
theorem isSummationClass_def (θ Cν : ℝ) (ν : ℕ → ℕ → ℝ) :
    IsSummationClass θ Cν ν =
      (0 < θ ∧ 0 < Cν ∧ ∀ N ≥ 1, ∀ k ≤ N, |1 - ν N k| ≤ Cν * ((k : ℝ) / N) ^ θ) :=
  rfl

/-- Equivalent predicate form of `IsSummationClass`. -/
theorem isSummationClass_iff (θ Cν : ℝ) (ν : ℕ → ℕ → ℝ) :
    IsSummationClass θ Cν ν ↔
      0 < θ ∧ 0 < Cν ∧ ∀ N ≥ 1, ∀ k ≤ N, |1 - ν N k| ≤ Cν * ((k : ℝ) / N) ^ θ :=
  Iff.rfl

/-- Extraction of the qualification estimate `|1 - ν N k| ≤ Cν * (k / N) ^ θ`. -/
theorem abs_sub_le_of_isSummationClass {θ Cν : ℝ} {ν : ℕ → ℕ → ℝ}
    (hν : IsSummationClass θ Cν ν) {N : ℕ} (hN : 1 ≤ N) {k : ℕ} (hk : k ≤ N) :
    |1 - ν N k| ≤ Cν * ((k : ℝ) / N) ^ θ :=
  hν.2.2 N hN k hk

/-- Uniform boundedness `|ν N k| ≤ 1 + Cν` for `N ≥ 1` and `k ≤ N`. -/
theorem abs_le_one_add_of_isSummationClass {θ Cν : ℝ} {ν : ℕ → ℕ → ℝ}
    (hν : IsSummationClass θ Cν ν) {N : ℕ} (hN : 1 ≤ N) {k : ℕ} (hk : k ≤ N) :
    |ν N k| ≤ 1 + Cν := by
  have hθ : 0 < θ := hν.1
  have hC : 0 < Cν := hν.2.1
  have hsub := hν.2.2 N hN k hk
  have hkN_nn : 0 ≤ (k : ℝ) / N := by positivity
  have hkN_le : (k : ℝ) / N ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hk) (by positivity)
  have hpow_le : ((k : ℝ) / N) ^ θ ≤ 1 := Real.rpow_le_one hkN_nn hkN_le hθ.le
  calc |ν N k| = |1 - (1 - ν N k)| := by ring_nf
    _ ≤ |1| + |1 - ν N k| := abs_sub 1 (1 - ν N k)
    _ = 1 + |1 - ν N k| := by rw [abs_one]
    _ ≤ 1 + Cν * ((k : ℝ) / N) ^ θ := add_le_add le_rfl hsub
    _ ≤ 1 + Cν * 1 := by gcongr
    _ = 1 + Cν := by ring

/-- Ordinary Fourier–Laguerre partial sum array `ν_k^N ≡ 1`. -/
@[expose] def fourierArray (_ _ : ℕ) : ℝ :=
  1

/-- Definitional unfolding of `fourierArray`. -/
theorem fourierArray_def (N k : ℕ) : fourierArray N k = 1 :=
  rfl

/-- Evaluation of `fourierArray`. -/
@[simp, grind =]
theorem fourierArray_apply (N k : ℕ) : fourierArray N k = 1 :=
  rfl

/-- The Fourier array belongs to `IsSummationClass θ 1` for every `θ > 0`. -/
theorem fourierArray_mem_isSummationClass {θ : ℝ} (hθ : 0 < θ) :
    IsSummationClass θ 1 fourierArray := by
  refine ⟨hθ, zero_lt_one, fun N _ k _ ↦ ?_⟩
  rw [fourierArray_apply, sub_self, abs_zero, one_mul]
  positivity

/-- Linear smoothed truncation (de la Vallée Poussin filter) with threshold parameter `ρ`. -/
@[expose] def linearTruncation (ρ : ℝ) (N k : ℕ) : ℝ :=
  if k ≤ Nat.floor (ρ * N) then 1
  else if k ≤ N then ((N : ℝ) - k) / ((N : ℝ) - (Nat.floor (ρ * N) : ℕ))
  else 0

/-- Definitional unfolding of `linearTruncation`. -/
theorem linearTruncation_def (ρ : ℝ) (N k : ℕ) :
    linearTruncation ρ N k =
      if k ≤ Nat.floor (ρ * N) then 1
      else if k ≤ N then ((N : ℝ) - k) / ((N : ℝ) - (Nat.floor (ρ * N) : ℕ))
      else 0 :=
  rfl

/-- `linearTruncation ρ N k = 1` for `k ≤ ⌊ρ * N⌋₊`. -/
theorem linearTruncation_of_le {ρ : ℝ} {N k : ℕ} (hk : k ≤ Nat.floor (ρ * N)) :
    linearTruncation ρ N k = 1 := by
  rw [linearTruncation_def, ite_eq_left hk]

/-- Cosine smoothed truncation (Hann window) with threshold parameter `ρ`. -/
@[expose] def cosineTruncation (ρ : ℝ) (N k : ℕ) : ℝ :=
  if k ≤ Nat.floor (ρ * N) then 1
  else if k ≤ N then
    (1 / 2 : ℝ) *
      (1 + Real.cos (Real.pi * ((k : ℝ) - (Nat.floor (ρ * N) : ℕ)) /
        ((N : ℝ) - (Nat.floor (ρ * N) : ℕ))))
  else 0

/-- Definitional unfolding of `cosineTruncation`. -/
theorem cosineTruncation_def (ρ : ℝ) (N k : ℕ) :
    cosineTruncation ρ N k =
      if k ≤ Nat.floor (ρ * N) then 1
      else if k ≤ N then
        (1 / 2 : ℝ) *
          (1 + Real.cos (Real.pi * ((k : ℝ) - (Nat.floor (ρ * N) : ℕ)) /
            ((N : ℝ) - (Nat.floor (ρ * N) : ℕ))))
      else 0 :=
  rfl

/-- `cosineTruncation ρ N k = 1` for `k ≤ ⌊ρ * N⌋₊`. -/
theorem cosineTruncation_of_le {ρ : ℝ} {N k : ℕ} (hk : k ≤ Nat.floor (ρ * N)) :
    cosineTruncation ρ N k = 1 := by
  rw [cosineTruncation_def, ite_eq_left hk]

private lemma one_le_rpow_neg_mul_div {ρ θ : ℝ} (hρ0 : 0 < ρ) (hθ : 0 < θ)
    {N k : ℕ} (hN : 1 ≤ N) (hk : Nat.floor (ρ * N) < k) :
    1 ≤ ρ ^ (-θ) * ((k : ℝ) / N) ^ θ := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have hρ_lt : ρ < (k : ℝ) / N := (lt_div_iff₀ hN_pos).mpr
    ((Nat.lt_floor_add_one (ρ * N)).trans_le (by exact_mod_cast hk))
  have hpow : ρ ^ θ ≤ ((k : ℝ) / N) ^ θ := Real.rpow_le_rpow hρ0.le hρ_lt.le hθ.le
  calc (1 : ℝ) = ρ ^ (-θ) * ρ ^ θ := by rw [← Real.rpow_add hρ0, neg_add_cancel, Real.rpow_zero]
    _ ≤ ρ ^ (-θ) * ((k : ℝ) / N) ^ θ := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hρ0.le _)

/-- Every linear truncation filter (`ρ ∈ (0, 1)`) lies in `IsSummationClass θ (ρ ^ (-θ))` for all
`θ > 0`. -/
theorem linearTruncation_mem_isSummationClass {ρ θ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hθ : 0 < θ) :
    IsSummationClass θ (ρ ^ (-θ)) (linearTruncation ρ) := by
  refine ⟨hθ, Real.rpow_pos_of_pos hρ0 (-θ), fun N hN k hkN ↦ ?_⟩
  rw [linearTruncation_def]
  split_ifs with hk_fl
  · rw [sub_self, abs_zero]; positivity
  · have hk_gt : Nat.floor (ρ * N) < k := Nat.lt_of_not_ge hk_fl
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
    have hn_lt : (Nat.floor (ρ * N) : ℝ) < N :=
      (Nat.floor_le (by positivity)).trans_lt (by nlinarith)
    have hden : 0 < (N : ℝ) - (Nat.floor (ρ * N) : ℕ) := sub_pos.mpr hn_lt
    have hk_le_N : (k : ℝ) ≤ N := by exact_mod_cast hkN
    have hfl_le_k : (Nat.floor (ρ * N) : ℝ) ≤ k := by exact_mod_cast hk_gt.le
    have hval_nn : 0 ≤ ((N : ℝ) - k) / ((N : ℝ) - (Nat.floor (ρ * N) : ℕ)) :=
      div_nonneg (sub_nonneg.mpr hk_le_N) hden.le
    have hval_le : ((N : ℝ) - k) / ((N : ℝ) - (Nat.floor (ρ * N) : ℕ)) ≤ 1 :=
      (div_le_one hden).mpr (by linarith)
    have habs : |1 - ((N : ℝ) - k) / ((N : ℝ) - (Nat.floor (ρ * N) : ℕ))| ≤ 1 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    exact habs.trans (one_le_rpow_neg_mul_div hρ0 hθ hN hk_gt)

/-- Every cosine truncation filter (`ρ ∈ (0, 1)`) lies in `IsSummationClass θ (ρ ^ (-θ))` for all
`θ > 0`. -/
theorem cosineTruncation_mem_isSummationClass {ρ θ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hθ : 0 < θ) :
    IsSummationClass θ (ρ ^ (-θ)) (cosineTruncation ρ) := by
  refine ⟨hθ, Real.rpow_pos_of_pos hρ0 (-θ), fun N hN k hkN ↦ ?_⟩
  rw [cosineTruncation_def]
  split_ifs with hk_fl
  · rw [sub_self, abs_zero]
    positivity
  · have hk_gt : Nat.floor (ρ * N) < k := Nat.lt_of_not_ge hk_fl
    let c := Real.cos (Real.pi * ((k : ℝ) - (Nat.floor (ρ * N) : ℕ)) /
      ((N : ℝ) - (Nat.floor (ρ * N) : ℕ)))
    have hc1 : -1 ≤ c := Real.neg_one_le_cos _
    have hc2 : c ≤ 1 := Real.cos_le_one _
    have habs : |1 - (1 / 2 : ℝ) * (1 + c)| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith
    exact habs.trans (one_le_rpow_neg_mul_div hρ0 hθ hN hk_gt)

/-! ### 6. Discrete Power-Sum and Tail-Series Bounds -/

/-- Partial power-sum bound `∑_{k = r}^N k ^ λ ≤ ((λ + 2) / (λ + 1)) * N ^ (λ + 1)` valid for
all `λ > -1`, `1 ≤ r`, and `1 ≤ N`. -/
theorem sum_Icc_rpow_le {lam : ℝ} (hlam : -1 < lam) {r N : ℕ} (hr : 1 ≤ r) (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Icc r N, (k : ℝ) ^ lam ≤ ((lam + 2) / (lam + 1)) * (N : ℝ) ^ (lam + 1) := by
  have hlam1 : 0 < lam + 1 := by linarith
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have hsub : ∑ k ∈ Finset.Icc r N, (k : ℝ) ^ lam ≤ ∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ lam := by
    by_cases hrN : r ≤ N
    · refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_)
        (fun k _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg k) lam)
      rw [Finset.mem_Icc] at hk ⊢
      exact ⟨hr.trans hk.1, hk.2⟩
    · rw [Finset.Icc_eq_empty_of_lt (Nat.lt_of_not_ge hrN), Finset.sum_empty]
      exact Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (Nat.cast_nonneg k) lam
  refine hsub.trans ?_
  rcases le_or_gt 0 lam with h0 | h0
  · have hterm : ∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ lam ≤ (N : ℝ) ^ (lam + 1) := by
      calc ∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ lam
          ≤ ∑ _k ∈ Finset.Icc 1 N, (N : ℝ) ^ lam := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            exact Real.rpow_le_rpow (Nat.cast_nonneg k)
              (by exact_mod_cast (Finset.mem_Icc.mp hk).2) h0
        _ = (N : ℝ) * (N : ℝ) ^ lam := by
            simp [Finset.sum_const, Nat.card_Icc]
        _ = (N : ℝ) ^ (lam + 1) := by
            rw [Real.rpow_add hN_pos, Real.rpow_one, mul_comm]
    have hcoeff : 1 ≤ (lam + 2) / (lam + 1) := (one_le_div hlam1).mpr (by linarith)
    calc ∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ lam
        ≤ (N : ℝ) ^ (lam + 1) := hterm
      _ = 1 * (N : ℝ) ^ (lam + 1) := (one_mul _).symm
      _ ≤ ((lam + 2) / (lam + 1)) * (N : ℝ) ^ (lam + 1) :=
          mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg hN_pos.le _)
  · have hsplit : ∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ lam =
        1 + ∑ k ∈ Finset.Ico 1 N, ((k + 1 : ℕ) : ℝ) ^ lam := by
      have h1 : Finset.Icc 1 N = insert 1 (Finset.Ico 2 (N + 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [h1, Finset.sum_insert (by simp), Nat.cast_one, Real.one_rpow]
      congr 1
      rw [Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range, show N + 1 - 2 = N - 1 by omega]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show 2 + k = 1 + k + 1 by omega]
    have hanti : AntitoneOn (fun x : ℝ ↦ x ^ lam) (Set.Icc ((1 : ℕ) : ℝ) N) :=
      fun x hx y hy hxy ↦
        Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le (by norm_num) hx.1) hxy h0.le
    have hint_le : ∑ k ∈ Finset.Ico 1 N, ((k + 1 : ℕ) : ℝ) ^ lam ≤
        ∫ x in ((1 : ℕ) : ℝ)..(N : ℝ), x ^ lam := hanti.sum_le_integral_Ico hN
    have hint_eq : ∫ x in ((1 : ℕ) : ℝ)..(N : ℝ), x ^ lam =
        ((N : ℝ) ^ (lam + 1) - 1) / (lam + 1) := by
      rw [integral_rpow (Or.inl hlam), Nat.cast_one, Real.one_rpow]
    have hbound1 : 1 + ((N : ℝ) ^ (lam + 1) - 1) / (lam + 1) ≤
        (N : ℝ) ^ (lam + 1) / (lam + 1) := by
      rw [one_add_div hlam1.ne']
      exact div_le_div_of_nonneg_right (by linarith) hlam1.le
    have hcoeff : 1 / (lam + 1) ≤ (lam + 2) / (lam + 1) :=
      div_le_div_of_nonneg_right (by linarith) hlam1.le
    calc ∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ lam
        = 1 + ∑ k ∈ Finset.Ico 1 N, ((k + 1 : ℕ) : ℝ) ^ lam := hsplit
      _ ≤ 1 + ((N : ℝ) ^ (lam + 1) - 1) / (lam + 1) :=
          add_le_add le_rfl (hint_le.trans_eq hint_eq)
      _ ≤ (N : ℝ) ^ (lam + 1) / (lam + 1) := hbound1
      _ = (1 / (lam + 1)) * (N : ℝ) ^ (lam + 1) := by rw [one_div_mul_eq_div]
      _ ≤ ((lam + 2) / (lam + 1)) * (N : ℝ) ^ (lam + 1) :=
          mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg hN_pos.le _)

/-- Half-open interval variant `∑_{k ∈ Ico r (N + 1)} k ^ λ ≤ ((λ + 2) / (λ + 1)) * N ^ (λ + 1)`
for `λ > -1`, `1 ≤ r`, and `1 ≤ N`. -/
theorem sum_Ico_rpow_le {lam : ℝ} (hlam : -1 < lam) {r N : ℕ} (hr : 1 ≤ r) (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Ico r (N + 1), (k : ℝ) ^ lam ≤
      ((lam + 2) / (lam + 1)) * (N : ℝ) ^ (lam + 1) := by
  have heq : Finset.Ico r (N + 1) = Finset.Icc r N := by
    ext k; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  rw [heq]
  exact sum_Icc_rpow_le hlam hr hN

/-- Summability of the shifted `p`-series `((k + N + 1 : ℕ) : ℝ) ^ (-p)` for `1 < p`. -/
theorem summable_rpow_gt {p : ℝ} (hp : 1 < p) (N : ℕ) :
    Summable fun k : ℕ ↦ ((k + N + 1 : ℕ) : ℝ) ^ (-p) := by
  have h1 : (0 : ℝ) < ((1 : ℕ) : ℝ) := by norm_num
  have hanti : AntitoneOn (fun x : ℝ ↦ x ^ (-p)) (Set.Ici ((1 : ℕ) : ℝ)) := fun x hx y _ hxy ↦
    Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le h1 hx) hxy (by linarith)
  have hint : IntegrableOn (fun x : ℝ ↦ x ^ (-p)) (Set.Ioi ((1 : ℕ) : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) h1
  have hnonneg : ∀ t ∈ Set.Ioi ((1 : ℕ) : ℝ), 0 ≤ t ^ (-p) := fun t ht ↦
    Real.rpow_nonneg (h1.le.trans (Set.mem_Ioi.mp ht).le) (-p)
  have hsum := (summable_nat_add_iff (N + 1)).mpr
    (hanti.summable_of_integrableOn_Ioi hint hnonneg)
  exact hsum.congr fun k ↦ by simp [Nat.add_assoc]

/-- Integral-test tail bound `∑' k : ℕ, ((k + N + 1 : ℕ) : ℝ) ^ (-p) ≤ N ^ (1 - p) / (p - 1)` for
`1 < p` and `1 ≤ N`. -/
theorem tsum_rpow_gt_le {p : ℝ} (hp : 1 < p) {N : ℕ} (hN : 1 ≤ N) :
    ∑' k : ℕ, ((k + N + 1 : ℕ) : ℝ) ^ (-p) ≤ (N : ℝ) ^ (1 - p) / (p - 1) := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have hanti : AntitoneOn (fun x : ℝ ↦ x ^ (-p)) (Set.Ici (N : ℝ)) := fun x hx y _ hxy ↦
    Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hN_pos hx) hxy (by linarith)
  have hint : IntegrableOn (fun x : ℝ ↦ x ^ (-p)) (Set.Ioi (N : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) hN_pos
  have hnonneg : ∀ t ∈ Set.Ioi (N : ℝ), 0 ≤ t ^ (-p) := fun t ht ↦
    Real.rpow_nonneg (hN_pos.le.trans (Set.mem_Ioi.mp ht).le) (-p)
  have htsum := hanti.tsum_comp_add_le_integral N hint hnonneg
  have h1p : 1 - p ≠ 0 := by linarith
  have hp1 : p - 1 ≠ 0 := by linarith
  have hint_eq : ∫ x in Set.Ioi (N : ℝ), x ^ (-p) = (N : ℝ) ^ (1 - p) / (p - 1) := by
    rw [integral_Ioi_rpow_of_lt (by linarith) hN_pos, show -p + 1 = 1 - p by ring]
    field_simp [h1p, hp1]
    ring
  exact htsum.trans_eq hint_eq

end Papers.arxiv_2609_23833
