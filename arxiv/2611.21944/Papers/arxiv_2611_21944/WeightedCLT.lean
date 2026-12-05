module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dimitris Bertsimas, Danique de Moor, Dick den Hertog, Federica Donnini, "Decision-Weighted Limit
Theorems: Less Conservative Robust Optimization", arXiv:2611.21944 (v2),
https://arxiv.org/abs/2611.21944v2. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2611_21944/README.md. -/

public import PaperLib.Optimization.Conic.SecondOrderCone
public import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
public import TauCeti.Probability.Distributions.Gaussian.Quantile

import Mathlib.Probability.Independence.CharacteristicFunction

/-!
# Decision-Weighted Central Limit Theorem and Gaussian SOC Equivalence

This module formalizes the core definitions, Gaussian second-order cone equivalence, and
weighted triangular-array central limit theorem from Section 2 of
Bertsimas, de Moor, den Hertog, and Donnini, *Decision-Weighted Limit Theorems: Less Conservative
Robust Optimization* (`arXiv:2611.21944v2`).

## Main declarations

* `Papers.arxiv_2611_21944.weightedCenteredSum`, `Papers.arxiv_2611_21944.diagEuclideanNorm`,
  `Papers.arxiv_2611_21944.weightedNormalApproxError`,
  `Papers.arxiv_2611_21944.maxWeightRatio`,
  `Papers.arxiv_2611_21944.uniformNormalApproxError`: centered decision-weighted sums `S(x)`,
  diagonal standard deviation norm `‖D x‖₂`, uniform Kolmogorov error `δ(x)`, maximum coordinate
  weight ratio `R(x)`, and uniform approximation error `ψ(r)`.
* `Papers.arxiv_2611_21944.gaussianReal_zero_one_quantile_pos`,
  `Papers.arxiv_2611_21944.chanceConstraint_iff_soc_of_gaussian`,
  `Papers.arxiv_2611_21944.weightedDetConstraint_mem_secondOrderCone_iff`: exact Gaussian
  chance-constraint reformulation and second-order cone representation.
* `Papers.arxiv_2611_21944.tendstoInDistribution_weightedSum_of_isLindeberg`: weighted
  triangular-array central limit theorem under `IsLindebergArray`.

## Source correspondence

Corresponds to `sn-article-12pages.tex` (`arXiv:2611.21944v2`,
Section 2, lines 225–297):
* Weighted sum `S(x)`, `‖D x‖₂`, `δ(x)`, `R(x)`
  (`\eqref{eq:cond_nodominantcoefficients}`), and `ψ(r)` (`\eqref{eq:BE-bound}`):
  `weightedCenteredSum`, `diagEuclideanNorm`, `weightedNormalApproxError`, `maxWeightRatio`,
  `uniformNormalApproxError`.
* Exact Gaussian equivalence and second-order cone constraint (`\eqref{eq:chance constraint}`,
  `\eqref{eq:asymptotic deterministic constraint equiv}`): `gaussianReal_zero_one_quantile_pos`,
  `chanceConstraint_iff_soc_of_gaussian`, `weightedDetConstraint_mem_secondOrderCone_iff`.
* Weighted triangular-array CLT (`\eqref{eq:conditions weighted CLT}`):
  `tendstoInDistribution_weightedSum_of_isLindeberg`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2611_21944

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### Core Definitions and Uniform Error Bounds -/

section CoreDefs

/-- Pointwise centered decision-weighted sum `S(x) = ∑ j, x j * (a j - μ j)`. -/
def weightedCenteredSum {n : ℕ} (a μ x : Fin n → ℝ) : ℝ :=
  ∑ j, x j * (a j - μ j)

/-- Definitional function equality for `Papers.arxiv_2611_21944.weightedCenteredSum`. -/
lemma weightedCenteredSum_def {n : ℕ} :
    weightedCenteredSum (n := n) = fun a μ x ↦ ∑ j, x j * (a j - μ j) := by rfl

/-- Evaluation formula `weightedCenteredSum a μ x = ∑ j, x j * (a j - μ j)`. -/
@[simp, grind =]
lemma weightedCenteredSum_apply {n : ℕ} (a μ x : Fin n → ℝ) :
    weightedCenteredSum a μ x = ∑ j, x j * (a j - μ j) := by rfl

/-- Diagonal-scaled Euclidean norm `‖D x‖₂ = ‖WithLp.toLp 2 (fun j ↦ σ j * x j)‖`. -/
noncomputable def diagEuclideanNorm {n : ℕ} (σ x : Fin n → ℝ) : ℝ :=
  ‖WithLp.toLp 2 (fun j ↦ σ j * x j)‖

/-- Definitional function equality for `Papers.arxiv_2611_21944.diagEuclideanNorm`. -/
lemma diagEuclideanNorm_def {n : ℕ} :
    diagEuclideanNorm (n := n) = fun σ x ↦ ‖WithLp.toLp 2 (fun j ↦ σ j * x j)‖ := by rfl

/-- Evaluation formula `diagEuclideanNorm σ x = ‖WithLp.toLp 2 (fun j ↦ σ j * x j)‖`. -/
@[simp, grind =]
lemma diagEuclideanNorm_apply {n : ℕ} (σ x : Fin n → ℝ) :
    diagEuclideanNorm σ x = ‖WithLp.toLp 2 (fun j ↦ σ j * x j)‖ := by rfl

/-- Explicit square-root formula `diagEuclideanNorm σ x = √(∑ j, (σ j * x j) ^ 2)`. -/
theorem diagEuclideanNorm_eq_sqrt {n : ℕ} (σ x : Fin n → ℝ) :
    diagEuclideanNorm σ x = √(∑ j, (σ j * x j) ^ 2) := by
  rw [diagEuclideanNorm_apply, PiLp.norm_eq_of_L2]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun j _ ↦ ?_)
  change |σ j * x j| ^ 2 = (σ j * x j) ^ 2
  rw [sq_abs]

/-- Explicit squared formula `diagEuclideanNorm σ x ^ 2 = ∑ j, (σ j * x j) ^ 2`. -/
theorem diagEuclideanNorm_sq {n : ℕ} (σ x : Fin n → ℝ) :
    diagEuclideanNorm σ x ^ 2 = ∑ j, (σ j * x j) ^ 2 := by
  rw [diagEuclideanNorm_eq_sqrt, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]

/-- When all standard deviations `σ j` are positive and `x ≠ 0`, `diagEuclideanNorm σ x > 0`. -/
theorem diagEuclideanNorm_pos {n : ℕ} {σ x : Fin n → ℝ} (hσ : ∀ j, 0 < σ j)
    (hx : x ≠ 0) : 0 < diagEuclideanNorm σ x := by
  rw [diagEuclideanNorm_apply, norm_pos_iff]
  intro hzero
  apply hx; ext j
  have hj : (WithLp.toLp 2 (fun i ↦ σ i * x i)) j = 0 := by rw [hzero]; rfl
  change σ j * x j = 0 at hj
  exact (mul_eq_zero.mp hj).resolve_left (hσ j).ne'

/-- Uniform normal approximation error `δ(x)` of the standardized weighted sum
`S(x) / ‖D x‖₂`. -/
noncomputable def weightedNormalApproxError {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (a : Fin n → Ω → ℝ) (μ σ x : Fin n → ℝ) : ℝ :=
  sSup (Set.range fun t : ℝ ↦
    |P.real {ω | (∑ j, x j * (a j ω - μ j)) / ‖WithLp.toLp 2 (fun j ↦ σ j * x j)‖ ≤ t} -
      cdf (gaussianReal 0 1) t|)

/-- Definitional function equality for `Papers.arxiv_2611_21944.weightedNormalApproxError`. -/
lemma weightedNormalApproxError_def {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] :
    weightedNormalApproxError (n := n) (Ω := Ω) = fun P a μ σ x ↦
      sSup (Set.range fun t : ℝ ↦
        |P.real {ω | (∑ j, x j * (a j ω - μ j)) /
            ‖WithLp.toLp 2 (fun j ↦ σ j * x j)‖ ≤ t} -
          cdf (gaussianReal 0 1) t|) := by rfl

/-- Evaluation formula for `Papers.arxiv_2611_21944.weightedNormalApproxError`. -/
@[simp, grind =]
lemma weightedNormalApproxError_apply {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (a : Fin n → Ω → ℝ) (μ σ x : Fin n → ℝ) :
    weightedNormalApproxError P a μ σ x =
      sSup (Set.range fun t : ℝ ↦
        |P.real {ω | (∑ j, x j * (a j ω - μ j)) /
            ‖WithLp.toLp 2 (fun j ↦ σ j * x j)‖ ≤ t} -
          cdf (gaussianReal 0 1) t|) := by rfl

/-- On any finite measure space, the CDF discrepancy set defining `weightedNormalApproxError`
is bounded above. -/
theorem bddAbove_range_weightedNormalApproxError {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (a : Fin n → Ω → ℝ) (μ σ x : Fin n → ℝ) :
    BddAbove (Set.range fun t : ℝ ↦
      |P.real {ω | (∑ j, x j * (a j ω - μ j)) /
          ‖WithLp.toLp 2 (fun j ↦ σ j * x j)‖ ≤ t} -
        cdf (gaussianReal 0 1) t|) := by
  refine ⟨P.real Set.univ + 1, ?_⟩
  rintro _ ⟨t, rfl⟩
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_of_nonneg measureReal_nonneg]
    exact measureReal_mono (Set.subset_univ _)
  · rw [abs_of_nonneg (cdf_nonneg _ _)]
    exact cdf_le_one _ _

/-- `weightedNormalApproxError` is nonnegative. -/
theorem weightedNormalApproxError_nonneg {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (a : Fin n → Ω → ℝ) (μ σ x : Fin n → ℝ) :
    0 ≤ weightedNormalApproxError P a μ σ x := by
  rw [weightedNormalApproxError_apply]
  exact Real.sSup_nonneg (by rintro _ ⟨_, rfl⟩; exact abs_nonneg _)

/-- On any probability space, `weightedNormalApproxError` is at most `1`. -/
theorem weightedNormalApproxError_le_one {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (a : Fin n → Ω → ℝ) (μ σ x : Fin n → ℝ) :
    weightedNormalApproxError P a μ σ x ≤ 1 := by
  rw [weightedNormalApproxError_apply]
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨t, rfl⟩
  have hp0 : 0 ≤ P.real
      {ω | (∑ j, x j * (a j ω - μ j)) /
        ‖WithLp.toLp 2 (fun j ↦ σ j * x j)‖ ≤ t} :=
    measureReal_nonneg
  have hp1 : P.real
      {ω | (∑ j, x j * (a j ω - μ j)) /
        ‖WithLp.toLp 2 (fun j ↦ σ j * x j)‖ ≤ t} ≤ 1 :=
    measureReal_le_one
  have hc0 : 0 ≤ cdf (gaussianReal 0 1) t := cdf_nonneg _ _
  have hc1 : cdf (gaussianReal 0 1) t ≤ 1 := cdf_le_one _ _
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Maximum relative coordinate standard deviation `R(x) = ‖D x‖_∞ / ‖D x‖₂`. -/
noncomputable def maxWeightRatio {n : ℕ} (σ x : Fin n → ℝ) : ℝ :=
  ‖WithLp.toLp ⊤ (fun j ↦ σ j * x j)‖ / ‖WithLp.toLp 2 (fun j ↦ σ j * x j)‖

/-- Definitional function equality for `Papers.arxiv_2611_21944.maxWeightRatio`. -/
lemma maxWeightRatio_def {n : ℕ} :
    maxWeightRatio (n := n) = fun σ x ↦
      ‖WithLp.toLp ⊤ (fun j ↦ σ j * x j)‖ /
        ‖WithLp.toLp 2 (fun j ↦ σ j * x j)‖ := by rfl

/-- Evaluation formula for `Papers.arxiv_2611_21944.maxWeightRatio`. -/
@[simp, grind =]
lemma maxWeightRatio_apply {n : ℕ} (σ x : Fin n → ℝ) :
    maxWeightRatio σ x =
      ‖WithLp.toLp ⊤ (fun j ↦ σ j * x j)‖ /
        ‖WithLp.toLp 2 (fun j ↦ σ j * x j)‖ := by rfl

/-- For `1 ≤ n` and nonnegative `σ`, `maxWeightRatio σ x` equals
`(max_j σ j * |x j|) / ‖D x‖₂`. -/
theorem maxWeightRatio_eq_sup'_div {n : ℕ} (hn : 1 ≤ n) {σ : Fin n → ℝ}
    (hσ : ∀ j, 0 ≤ σ j) (x : Fin n → ℝ) :
    maxWeightRatio σ x =
      (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) fun j ↦ σ j * |x j|) /
        ‖WithLp.toLp 2 (fun j ↦ σ j * x j)‖ := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [maxWeightRatio_apply, PiLp.norm_eq_ciSup]
  congr 1
  rw [← Finset.sup'_univ_eq_ciSup]
  refine Finset.sup'_congr Finset.univ_nonempty rfl fun j _ ↦ ?_
  change |σ j * x j| = σ j * |x j|
  rw [abs_mul, abs_of_nonneg (hσ j)]

/-- `maxWeightRatio` is always nonnegative. -/
theorem maxWeightRatio_nonneg {n : ℕ} (σ x : Fin n → ℝ) : 0 ≤ maxWeightRatio σ x :=
  div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- Lower bound `1 / √n ≤ R(x)` for `1 ≤ n`, `σ > 0`, and `x ≠ 0`. -/
theorem one_div_sqrt_le_maxWeightRatio {n : ℕ} (hn : 1 ≤ n) {σ x : Fin n → ℝ}
    (hσ : ∀ j, 0 < σ j) (hx : x ≠ 0) :
    1 / √(n : ℝ) ≤ maxWeightRatio σ x := by
  have hD : 0 < diagEuclideanNorm σ x := diagEuclideanNorm_pos hσ hx
  have hsqrt : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  let M : ℝ := ‖WithLp.toLp ⊤ (fun j ↦ σ j * x j)‖
  have hM_nn : 0 ≤ M := norm_nonneg _
  have hle_M : ∀ j : Fin n, |σ j * x j| ≤ M := fun j ↦ by
    have hle := PiLp.norm_apply_le (WithLp.toLp ⊤ (fun i ↦ σ i * x i)) j
    change |σ j * x j| ≤ M at hle
    exact hle
  have hsum : ∑ j : Fin n, (σ j * x j) ^ 2 ≤ (n : ℝ) * M ^ 2 := by
    calc ∑ j : Fin n, (σ j * x j) ^ 2
        ≤ ∑ _j : Fin n, M ^ 2 := Finset.sum_le_sum fun j _ ↦ by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hle_M j) 2
      _ = (n : ℝ) * M ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
  have hD_le : diagEuclideanNorm σ x ≤ √(n : ℝ) * M := by
    rw [diagEuclideanNorm_eq_sqrt]
    calc √(∑ j : Fin n, (σ j * x j) ^ 2)
        ≤ √((n : ℝ) * M ^ 2) := Real.sqrt_le_sqrt hsum
      _ = √(n : ℝ) * M := by rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq hM_nn]
  rw [maxWeightRatio_apply, ← diagEuclideanNorm_apply]
  change 1 / √(n : ℝ) ≤ M / diagEuclideanNorm σ x
  exact (div_le_div_iff₀ hsqrt hD).mpr (by linarith)

/-- Upper bound `R(x) ≤ 1`. -/
theorem maxWeightRatio_le_one {n : ℕ} (σ x : Fin n → ℝ) : maxWeightRatio σ x ≤ 1 := by
  rw [maxWeightRatio_apply]
  refine div_le_one_of_le₀ ?_ (norm_nonneg _)
  rw [PiLp.norm_eq_ciSup]
  rcases isEmpty_or_nonempty (Fin n) with hempty | hne
  · simp
  · refine ciSup_le fun j ↦ ?_
    change |σ j * x j| ≤ ‖WithLp.toLp 2 (fun j ↦ σ j * x j)‖
    rw [← Real.sqrt_sq_eq_abs, ← diagEuclideanNorm_apply, diagEuclideanNorm_eq_sqrt]
    exact Real.sqrt_le_sqrt <|
      Finset.single_le_sum (f := fun j ↦ (σ j * x j) ^ 2) (fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ j)

/-- Worst-case normal approximation error `ψ(r)` over all dimensions `n ≥ 1` and nonzero
decisions with `R(x) ≤ r`. -/
noncomputable def uniformNormalApproxError {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : (n : ℕ) → Measure (Ω n)) (a : (n : ℕ) → Fin n → Ω n → ℝ)
    (μ σ : (n : ℕ) → Fin n → ℝ) (r : ℝ) : ℝ :=
  sSup {d : ℝ | ∃ (n : ℕ), 1 ≤ n ∧ ∃ x : Fin n → ℝ, x ≠ 0 ∧
    maxWeightRatio (σ n) x ≤ r ∧ d = weightedNormalApproxError (P n) (a n) (μ n) (σ n) x}

/-- Definitional function equality for `Papers.arxiv_2611_21944.uniformNormalApproxError`. -/
lemma uniformNormalApproxError_def {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] :
    uniformNormalApproxError (Ω := Ω) = fun P a μ σ r ↦
      sSup {d : ℝ | ∃ (n : ℕ), 1 ≤ n ∧ ∃ x : Fin n → ℝ, x ≠ 0 ∧
        maxWeightRatio (σ n) x ≤ r ∧
        d = weightedNormalApproxError (P n) (a n) (μ n) (σ n) x} := by rfl

/-- Evaluation formula for `Papers.arxiv_2611_21944.uniformNormalApproxError`. -/
@[simp, grind =]
lemma uniformNormalApproxError_apply {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : (n : ℕ) → Measure (Ω n)) (a : (n : ℕ) → Fin n → Ω n → ℝ)
    (μ σ : (n : ℕ) → Fin n → ℝ) (r : ℝ) :
    uniformNormalApproxError P a μ σ r =
      sSup {d : ℝ | ∃ (n : ℕ), 1 ≤ n ∧ ∃ x : Fin n → ℝ, x ≠ 0 ∧
        maxWeightRatio (σ n) x ≤ r ∧
        d = weightedNormalApproxError (P n) (a n) (μ n) (σ n) x} := by rfl

/-- For `r > 0` and positive standard deviations `σ n j > 0`, the defining set of
`uniformNormalApproxError` is nonempty (witnessed by `x_j = σ_{n,j}⁻¹` for `n ≥ r⁻²`). -/
theorem nonempty_uniformNormalApproxError_set {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : (n : ℕ) → Measure (Ω n)) (a : (n : ℕ) → Fin n → Ω n → ℝ)
    (μ : (n : ℕ) → Fin n → ℝ) {σ : (n : ℕ) → Fin n → ℝ}
    (hσ : ∀ n, 1 ≤ n → ∀ j, 0 < σ n j) {r : ℝ} (hr : 0 < r) :
    {d : ℝ | ∃ (n : ℕ), 1 ≤ n ∧ ∃ x : Fin n → ℝ, x ≠ 0 ∧
      maxWeightRatio (σ n) x ≤ r ∧
      d = weightedNormalApproxError (P n) (a n) (μ n) (σ n) x}.Nonempty := by
  let n : ℕ := max 1 ⌈r⁻¹ ^ 2⌉₊
  have hn : 1 ≤ n := le_max_left _ _
  let x : Fin n → ℝ := fun j ↦ (σ n j)⁻¹
  have hx : x ≠ 0 := by
    intro h0
    have hj0 := congrFun h0 ⟨0, hn⟩
    exact (inv_pos.mpr (hσ n hn ⟨0, hn⟩)).ne' hj0
  have hprod : ∀ j : Fin n, σ n j * x j = 1 := fun j ↦
    mul_inv_cancel₀ (hσ n hn j).ne'
  have hratio : maxWeightRatio (σ n) x = 1 / √(n : ℝ) := by
    rw [maxWeightRatio_apply, PiLp.norm_eq_ciSup, ← diagEuclideanNorm_apply,
      diagEuclideanNorm_eq_sqrt]
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hsup : (⨆ j : Fin n, ‖WithLp.toLp ⊤ (fun i ↦ σ n i * x i) j‖) = 1 := by
      have hterm : ∀ j : Fin n, ‖WithLp.toLp ⊤ (fun i ↦ σ n i * x i) j‖ = 1 := fun j ↦ by
        change |σ n j * x j| = 1
        rw [hprod j, abs_one]
      simp [hterm]
    have hsum : ∑ j : Fin n, (σ n j * x j) ^ 2 = (n : ℝ) := by
      simp [hprod]
    rw [hsup, hsum, one_div]
  have hr_le : maxWeightRatio (σ n) x ≤ r := by
    rw [hratio, div_le_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)),
      ← inv_mul_le_iff₀ hr, mul_one]
    have hle_n : ⌈r⁻¹ ^ 2⌉₊ ≤ n := le_max_right 1 ⌈r⁻¹ ^ 2⌉₊
    exact Real.le_sqrt_of_sq_le <| (Nat.le_ceil (r⁻¹ ^ 2)).trans (Nat.cast_le.mpr hle_n)
  exact ⟨_, n, hn, x, hx, hr_le, rfl⟩

/-- On probability spaces, the defining set of `uniformNormalApproxError` is bounded above
by `1`. -/
theorem bddAbove_uniformNormalApproxError_set {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (a : (n : ℕ) → Fin n → Ω n → ℝ) (μ σ : (n : ℕ) → Fin n → ℝ) (r : ℝ) :
    BddAbove {d : ℝ | ∃ (n : ℕ), 1 ≤ n ∧ ∃ x : Fin n → ℝ, x ≠ 0 ∧
      maxWeightRatio (σ n) x ≤ r ∧
      d = weightedNormalApproxError (P n) (a n) (μ n) (σ n) x} := by
  refine ⟨1, ?_⟩
  rintro _ ⟨n, _, x, _, _, rfl⟩
  exact weightedNormalApproxError_le_one (P n) (a n) (μ n) (σ n) x

/-- `uniformNormalApproxError` is nonnegative. -/
theorem uniformNormalApproxError_nonneg {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : (n : ℕ) → Measure (Ω n))
    (a : (n : ℕ) → Fin n → Ω n → ℝ) (μ σ : (n : ℕ) → Fin n → ℝ) (r : ℝ) :
    0 ≤ uniformNormalApproxError P a μ σ r := by
  rw [uniformNormalApproxError_apply]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨n, _, x, _, _, rfl⟩
  exact weightedNormalApproxError_nonneg (P n) (a n) (μ n) (σ n) x

/-- `uniformNormalApproxError` is monotone on `(0, ∞)`. -/
theorem uniformNormalApproxError_mono {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (a : (n : ℕ) → Fin n → Ω n → ℝ) (μ σ : (n : ℕ) → Fin n → ℝ) :
    MonotoneOn (uniformNormalApproxError P a μ σ) (Set.Ioi 0) := by
  intro r₁ _ r₂ _ hle
  rw [uniformNormalApproxError_apply, uniformNormalApproxError_apply]
  set S₁ := {d : ℝ | ∃ (n : ℕ), 1 ≤ n ∧ ∃ x : Fin n → ℝ, x ≠ 0 ∧
    maxWeightRatio (σ n) x ≤ r₁ ∧ d = weightedNormalApproxError (P n) (a n) (μ n) (σ n) x}
  set S₂ := {d : ℝ | ∃ (n : ℕ), 1 ≤ n ∧ ∃ x : Fin n → ℝ, x ≠ 0 ∧
    maxWeightRatio (σ n) x ≤ r₂ ∧ d = weightedNormalApproxError (P n) (a n) (μ n) (σ n) x}
  by_cases hne : S₁.Nonempty
  · exact csSup_le_csSup (bddAbove_uniformNormalApproxError_set P a μ σ r₂) hne
      (fun d ⟨n, hn, x, hx, hrx, hd⟩ ↦ ⟨n, hn, x, hx, hrx.trans hle, hd⟩)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact Real.sSup_nonneg fun d ⟨n, _, x, _, _, hd⟩ ↦
      hd ▸ weightedNormalApproxError_nonneg (P n) (a n) (μ n) (σ n) x

/-- Pointwise bound `δ(x) ≤ ψ(R(x))` for every `n ≥ 1` and `x ≠ 0`. -/
theorem weightedNormalApproxError_le_uniformNormalApproxError {Ω : ℕ → Type*}
    [∀ k, MeasurableSpace (Ω k)] (P : (k : ℕ) → Measure (Ω k))
    [∀ k, IsProbabilityMeasure (P k)] (a : (k : ℕ) → Fin k → Ω k → ℝ)
    (μ σ : (k : ℕ) → Fin k → ℝ) {n : ℕ} (hn : 1 ≤ n) {x : Fin n → ℝ} (hx : x ≠ 0) :
    weightedNormalApproxError (P n) (a n) (μ n) (σ n) x ≤
      uniformNormalApproxError P a μ σ (maxWeightRatio (σ n) x) := by
  rw [uniformNormalApproxError_apply]
  exact le_csSup (bddAbove_uniformNormalApproxError_set P a μ σ (maxWeightRatio (σ n) x))
    ⟨n, hn, x, hx, le_rfl, rfl⟩

end CoreDefs

/-! ### Gaussian Exact Equivalence and Second-Order Cone Representation -/

section GaussianSOC

/-- For `ε ∈ (0, 1 / 2)`, the `(1 - ε)`-quantile of the standard normal distribution is strictly
positive. -/
theorem gaussianReal_zero_one_quantile_pos {ε : ℝ} (hε : ε ∈ Set.Ioo 0 (1 / 2)) :
    0 < (gaussianReal 0 1).quantile (1 - ε) := by
  have h1 : 0 < 1 - ε := by linarith [hε.2]
  have h2 : 1 - ε < 1 := by linarith [hε.1]
  rw [Measure.lt_quantile_iff _ h1 h2, TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
  linarith [hε.2]

/-- Exact equivalence between a Gaussian linear chance constraint `P(aᵀ x ≤ b) ≥ 1 - ε` and
the deterministic second-order cone constraint `μᵀ x + z_{1 - ε} ‖D x‖₂ ≤ b`. -/
theorem chanceConstraint_iff_soc_of_gaussian {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {a : Fin n → Ω → ℝ} {μ σ : Fin n → ℝ}
    (hindep : iIndepFun a P) (hσ : ∀ j, 0 < σ j)
    (hlaw : ∀ j, HasLaw (a j) (gaussianReal (μ j) ⟨σ j ^ 2, sq_nonneg _⟩) P)
    {ε : ℝ} (hε : ε ∈ Set.Ioo 0 (1 / 2)) (x : Fin n → ℝ) (b : ℝ) :
    1 - ε ≤ P.real {ω | ∑ j, a j ω * x j ≤ b} ↔
      ∑ j, μ j * x j + (gaussianReal 0 1).quantile (1 - ε) *
        ‖WithLp.toLp 2 (fun j ↦ σ j * x j)‖ ≤ b := by
  have h1 : 0 < 1 - ε := by linarith [hε.2]
  have h2 : 1 - ε < 1 := by linarith [hε.1]
  by_cases hx : x = 0
  · subst hx
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add]
    have htoLp : WithLp.toLp 2 (fun _ : Fin n ↦ (0 : ℝ)) = 0 := by
      ext j; rfl
    rw [htoLp, norm_zero, mul_zero]
    by_cases hb : 0 ≤ b
    · have hset : {ω : Ω | (0 : ℝ) ≤ b} = Set.univ := Set.eq_univ_of_forall fun _ ↦ hb
      rw [hset, probReal_univ]
      exact iff_of_true (by linarith [hε.1]) hb
    · have hset : {ω : Ω | (0 : ℝ) ≤ b} = ∅ :=
        Set.eq_empty_of_forall_notMem fun _ ↦ hb
      rw [hset, measureReal_empty]
      exact iff_of_false (by linarith [hε.2]) hb
  · have hD : 0 < diagEuclideanNorm σ x := diagEuclideanNorm_pos hσ hx
    let m : ℝ := ∑ j, μ j * x j
    let v : ℝ≥0 := ⟨∑ j, (σ j * x j) ^ 2, Finset.sum_nonneg fun _ _ ↦ sq_nonneg _⟩
    have hv : v ≠ 0 := by
      intro hv0
      have hv_real : (v : ℝ) = 0 := by simp [hv0]
      have hD_sq : diagEuclideanNorm σ x ^ 2 = (v : ℝ) := diagEuclideanNorm_sq σ x
      linarith [sq_pos_of_pos hD]
    have hsqrt_v : √(v : ℝ) = ‖WithLp.toLp 2 (fun j ↦ σ j * x j)‖ := by
      dsimp only [v]; rw [← diagEuclideanNorm_apply, diagEuclideanNorm_eq_sqrt]; rfl
    have hindep_prod : iIndepFun (fun j ω ↦ a j ω * x j) P :=
      hindep.comp (fun j y ↦ y * x j) (fun _ ↦ by fun_prop)
    have hmeas_sum : AEMeasurable (fun ω ↦ ∑ j, a j ω * x j) P :=
      Finset.aemeasurable_fun_sum _ fun j _ ↦ (hlaw j).aemeasurable.mul_const _
    have hmap_eq : P.map (fun ω ↦ ∑ j, a j ω * x j) = gaussianReal m v := by
      refine Measure.ext_of_charFun ?_; ext t
      have hchar_sum := congrFun
        (hindep_prod.charFun_map_fun_sum_eq_prod fun j ↦ (hlaw j).aemeasurable.mul_const _) t
      rw [hchar_sum, Finset.prod_apply]
      have hterm : ∀ j : Fin n, charFun (P.map (fun ω ↦ a j ω * x j)) t =
          Complex.exp (t * (μ j * x j) * Complex.I -
            ((σ j * x j) ^ 2 : ℝ) * t ^ 2 / 2) := fun j ↦ by
        let w : ℝ≥0 := ⟨σ j ^ 2, sq_nonneg _⟩
        have hlawj' : HasLaw (a j) (gaussianReal (μ j) w) P := hlaw j
        have hlawj := gaussianReal_mul_const hlawj' (x j)
        have hvj : ((NNReal.mk (x j ^ 2) (sq_nonneg _) * w : ℝ≥0) : ℝ) =
            (σ j * x j) ^ 2 := by
          rw [NNReal.coe_mul, NNReal.coe_mk]
          change x j ^ 2 * σ j ^ 2 = (σ j * x j) ^ 2
          ring
        rw [hlawj.map_eq, charFun_gaussianReal, hvj]
        congr 1; push_cast; ring
      simp_rw [hterm, ← Complex.exp_sum, charFun_gaussianReal]
      have hv_coe : (v : ℝ) = ∑ j, (σ j * x j) ^ 2 := rfl
      rw [hv_coe]
      congr 1; dsimp only [m]; push_cast
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_div,
        ← Finset.sum_mul]
    have hprob : P.real {ω | ∑ j, a j ω * x j ≤ b} =
        cdf (gaussianReal 0 1) ((b - m) / √(v : ℝ)) := by
      have hpre : {ω | ∑ j, a j ω * x j ≤ b} =
          (fun ω ↦ ∑ j, a j ω * x j) ⁻¹' Set.Iic b := rfl
      rw [hpre, ← map_measureReal_apply_of_aemeasurable hmeas_sum measurableSet_Iic, hmap_eq,
        ← cdf_eq_real, TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one m hv b]
    rw [hprob, ← Measure.quantile_le_iff _ h1 h2, le_div_iff₀ (by rwa [hsqrt_v]), hsqrt_v]
    dsimp only [m]
    constructor <;> intro h <;> linarith

/-- Equivalence between the deterministic protection constraint `μᵀ x + c ‖D x‖₂ ≤ b`
(for `c ≥ 0`) and membership in the Lorentz second-order cone `ProperCone.secondOrderCone`. -/
theorem weightedDetConstraint_mem_secondOrderCone_iff {n : ℕ} (μ σ x : Fin n → ℝ)
    {c b : ℝ} (hc : 0 ≤ c) :
    ∑ j, μ j * x j + c * ‖WithLp.toLp 2 (fun j ↦ σ j * x j)‖ ≤ b ↔
      WithLp.toLp 2 (b - ∑ j, μ j * x j, c • WithLp.toLp 2 (fun j ↦ σ j * x j)) ∈
        ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin n)) := by
  rw [ProperCone.mem_secondOrderCone_iff, WithLp.toLp_snd, WithLp.toLp_fst, norm_smul,
    Real.norm_of_nonneg hc]
  constructor <;> intro h <;> linarith

end GaussianSOC

/-! ### Weighted Triangular-Array Central Limit Theorem -/

section WeightedCLT

/-- **Weighted central limit theorem**: for independent row entries `a k j` with means `μ k j`
and positive variances `(σ k j)²`, if the standardized weighted triangular array satisfies
`IsLindebergArray`, then `(∑ j, x k j * (a k j ω - μ k j)) / ‖D_k x_k‖₂` converges in
distribution to `N(0, 1)`. -/
theorem tendstoInDistribution_weightedSum_of_isLindeberg {Ω : ℕ → Type*}
    [∀ k, MeasurableSpace (Ω k)] {P : (k : ℕ) → Measure (Ω k)}
    [∀ k, IsProbabilityMeasure (P k)] {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {n : ℕ → ℕ} {a : (k : ℕ) → Fin (n k) → Ω k → ℝ}
    {μ σ x : (k : ℕ) → Fin (n k) → ℝ} {Z : Ω' → ℝ} (hindep : ∀ k, iIndepFun (a k) (P k))
    (hσ : ∀ k j, 0 < σ k j) (hx : ∀ k, x k ≠ 0) (hmem : ∀ k j, MemLp (a k j) 2 (P k))
    (hmean : ∀ k j, ∫ ω, a k j ω ∂P k = μ k j)
    (hvar : ∀ k j, ∫ ω, (a k j ω - μ k j) ^ 2 ∂P k = σ k j ^ 2)
    (hlind : IsLindebergArray (fun k j ω ↦
      if hj : j < n k then
        x k ⟨j, hj⟩ * (a k ⟨j, hj⟩ ω - μ k ⟨j, hj⟩) /
          ‖WithLp.toLp 2 (fun i ↦ σ k i * x k i)‖
      else 0) n P)
    (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun k ω ↦ (∑ j, x k j * (a k j ω - μ k j)) /
        ‖WithLp.toLp 2 (fun j ↦ σ k j * x k j)‖)
      atTop Z P P' := by
  let X : (k : ℕ) → ℕ → Ω k → ℝ := fun k j ω ↦
    if hj : j < n k then
      x k ⟨j, hj⟩ * (a k ⟨j, hj⟩ ω - μ k ⟨j, hj⟩) /
        ‖WithLp.toLp 2 (fun i ↦ σ k i * x k i)‖
    else 0
  have hindep_X : ∀ k, iIndepFun ((Finset.range (n k)).restrict (X k)) (P k) := fun k ↦ by
    let g : Finset.range (n k) → Fin (n k) := fun j ↦ ⟨j.1, Finset.mem_range.mp j.2⟩
    have hg : Function.Injective g := fun j₁ j₂ h ↦ Subtype.ext (congrArg Fin.val h)
    have hpre : iIndepFun (fun j ↦ a k (g j)) (P k) := iIndepFun.precomp hg (hindep k)
    let φ : Finset.range (n k) → ℝ → ℝ := fun j y ↦
      x k (g j) * (y - μ k (g j)) / ‖WithLp.toLp 2 (fun i ↦ σ k i * x k i)‖
    refine (hpre.comp φ fun _ ↦ by fun_prop).congr fun j ↦ ae_of_all _ fun ω ↦ ?_
    have hj : (j : ℕ) < n k := Finset.mem_range.mp j.2
    simp [X, φ, g, hj]
  have hmean_X : ∀ k, ∀ j < n k, ∫ ω, X k j ω ∂P k = 0 := fun k j hj ↦ by
    simp only [X, hj, ↓reduceDIte]
    have hint : Integrable (a k ⟨j, hj⟩) (P k) := (hmem k ⟨j, hj⟩).integrable one_le_two
    have hrew : (fun ω ↦ x k ⟨j, hj⟩ * (a k ⟨j, hj⟩ ω - μ k ⟨j, hj⟩) /
          ‖WithLp.toLp 2 (fun i ↦ σ k i * x k i)‖) =
        fun ω ↦ (x k ⟨j, hj⟩ / ‖WithLp.toLp 2 (fun i ↦ σ k i * x k i)‖) *
          (a k ⟨j, hj⟩ ω - μ k ⟨j, hj⟩) := by
      ext ω; ring
    rw [hrew, integral_const_mul, integral_sub hint (integrable_const _),
      integral_const, probReal_univ, smul_eq_mul, one_mul, hmean k ⟨j, hj⟩, sub_self, mul_zero]
  have hvar_X :
      Tendsto (fun k ↦ ∑ j ∈ Finset.range (n k), ∫ ω, X k j ω ^ 2 ∂P k)
        atTop (𝓝 ((1 : ℝ≥0) : ℝ)) := by
    refine tendsto_const_nhds.congr fun k ↦ ?_
    symm
    have hD_pos : 0 < diagEuclideanNorm (σ k) (x k) := diagEuclideanNorm_pos (hσ k) (hx k)
    have hD_sq : diagEuclideanNorm (σ k) (x k) ^ 2 = ∑ i, (σ k i * x k i) ^ 2 :=
      diagEuclideanNorm_sq (σ k) (x k)
    have hterm : ∑ j ∈ Finset.range (n k), ∫ ω, X k j ω ^ 2 ∂P k =
        ∑ j : Fin (n k), (x k j / diagEuclideanNorm (σ k) (x k)) ^ 2 *
          ∫ ω, (a k j ω - μ k j) ^ 2 ∂P k := by
      rw [← Fin.sum_univ_eq_sum_range (fun j ↦ ∫ ω, X k j ω ^ 2 ∂P k)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [X, j.2, ↓reduceDIte]
      have hrew : (fun ω ↦ (x k j * (a k j ω - μ k j) /
            ‖WithLp.toLp 2 (fun i ↦ σ k i * x k i)‖) ^ 2) =
          fun ω ↦ (x k j / diagEuclideanNorm (σ k) (x k)) ^ 2 *
            (a k j ω - μ k j) ^ 2 := by
        ext ω; rw [diagEuclideanNorm_apply]; ring
      rw [hrew, integral_const_mul]
    rw [hterm]
    have hsum : (∑ j : Fin (n k), (x k j / diagEuclideanNorm (σ k) (x k)) ^ 2 *
        ∫ ω, (a k j ω - μ k j) ^ 2 ∂P k) =
        (∑ j : Fin (n k), (σ k j * x k j) ^ 2) / diagEuclideanNorm (σ k) (x k) ^ 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hvar k j]; ring
    rw [hsum, ← hD_sq, div_self (sq_pos_of_pos hD_pos).ne', NNReal.coe_one]
  have hsum_eq : (fun k ω ↦ ∑ j ∈ Finset.range (n k), X k j ω) =
      fun k ω ↦ (∑ j, x k j * (a k j ω - μ k j)) /
        ‖WithLp.toLp 2 (fun j ↦ σ k j * x k j)‖ := by
    ext k ω
    rw [← Fin.sum_univ_eq_sum_range (fun j ↦ X k j ω), Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [X, j.2, ↓reduceDIte]
  rw [← hsum_eq]
  exact hlind.tendstoInDistribution_sum hindep_X hmean_X hvar_X hZ

end WeightedCLT

end Papers.arxiv_2611_21944
