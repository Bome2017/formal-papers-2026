module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryosuke Kimura, Youhei Akimoto, "Beyond
   IGO-Flow: Toward Convergence Analysis of IGO in Continuous Spaces", arXiv:2606.17523,
   https://arxiv.org/abs/2606.17523. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_17523.CovarianceConvergence

import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# One-Step Covariance Increment, Worst-Case Contraction Factor, and Invariant Manifold

This module formalizes the one-step covariance increment matrix of the multivariate Gaussian
Information-Geometric Optimization (IGO) update on strongly convex quadratic objectives, its Loewner
and trace lower bounds, the worst-case one-step trace contraction factor across all positive
definite covariance states, and the invariance of the isotropic Hessian-adapted manifold
`(0, c • A⁻¹)` under the IGO trajectory under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_17523.covDelta`, `igoStep_snd_eq_add_covDelta`,
  `igoCov_succ_eq_add_covDelta`, `posSemidef_covDelta_add_smul`, `neg_smul_le_covDelta`,
  `trace_mul_igoCov_succ_eq`, `one_sub_mul_trace_le_trace_add_covDelta`, `trace_mul_pos`:
  one-step covariance increment `Δ_C(θ)`, matrix-order lower bound `-(τ • C) ≤ Δ_C(θ)`, and
  one-step trace lower bound `(1 - τ) Tr(A C) ≤ Tr(A C) + Tr(A Δ_C(θ))`.
* `Papers.arxiv_2606_17523.traceRatioSet`, `gammaFactor`, `nonempty_traceRatioSet`,
  `bddBelow_traceRatioSet`, `gammaFactor_le_one_add_div`, `gammaFactor_mul_trace_le_succ`,
  `one_sub_le_gammaFactor`, `gammaFactor_pos`, `gammaFactor_lt_one`: explicit trace-ratio set and
  worst-case trace contraction factor `γ`, establishing `0 < 1 - τ ≤ γ < 1` and the uniform
  per-step lower bound `γ * Tr(A C_t) ≤ Tr(A C_{t+1})`.
* `Papers.arxiv_2606_17523.weightedMean_zero`, `weightedMean_zero_smul_inv`,
  `exists_weightedCov_zero_smul_inv`, `igoMean_zero_init`, `igoMean_zero_smul_inv`,
  `exists_igoCov_zero_smul_inv`, `condNum_igoCov_zero_smul_inv`: central-symmetry vanishing of the
  truncation-weighted mean at `m = 0`, orthogonal invariance of the truncation-weighted covariance
  at `(0, c • A⁻¹)`, and exact preservation of `(0, c_t • A⁻¹)` with unit condition number
  `Cond(A C_t) = 1` for all iterations `t`.

## Source correspondence

* `camera_ready/convergence_m.tex` (lines 18–28): definition of the
  one-step covariance increment `Δ_C(θ)`, Loewner bound `Δ_C(θ) ⪰ -τ C`, trace recurrence
  `Tr(A C_{t+1}) = Tr(A C_t) + Tr(A Δ_C(θ_t))`, and lower bound `(1 - τ) Tr(A C_t)`.
* `camera_ready/convergence_m.tex` (`\label{eq:beta}`, lines 35–38
  and 200): worst-case trace ratio `γ = inf_{θ ∈ Θ} (1 + Tr(A Δ_C(θ)) / Tr(A C))`, lower bound
  `γ ≥ 1 - τ`, positivity `0 < γ` for `τ ∈ [0, 1)`, strict contraction `γ < 1`, and per-step bound
  `Tr(A C_{t+1}) ≥ γ Tr(A C_t)`.
* `camera_ready/convergence_m.tex` (lines 66–69): invariance of
  scalar multiples `c • A⁻¹` of the inverse Hessian at zero mean with unit condition number
  `Cond(A C_t) = 1`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace RealInnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator
  Nat NNReal ENNReal Topology

namespace Papers.arxiv_2606_17523

/-! ### One-step covariance increment and Loewner / trace bounds -/

section CovarianceIncrement
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- One-step covariance increment
`Δ_C(m, C) = τ C⋆ + τ (1 - τ) (m⋆ - m)(m⋆ - m)ᵀ - τ C` of the multivariate Gaussian IGO update. -/
def covDelta (A : Matrix ι ι ℝ) (q τ : ℝ) (m : EuclideanSpace ℝ ι) (C : Matrix ι ι ℝ) :
    Matrix ι ι ℝ :=
  τ • weightedCov A q m C +
    (τ * (1 - τ)) •
      Matrix.vecMulVec (weightedMean A q m C - m).ofLp (weightedMean A q m C - m).ofLp -
    τ • C

/-- Defining formula for `covDelta`. -/
theorem covDelta_def (A : Matrix ι ι ℝ) (q τ : ℝ) (m : EuclideanSpace ℝ ι) (C : Matrix ι ι ℝ) :
    covDelta A q τ m C =
      τ • weightedCov A q m C +
        (τ * (1 - τ)) •
          Matrix.vecMulVec (weightedMean A q m C - m).ofLp (weightedMean A q m C - m).ofLp -
        τ • C := by rfl

/-- The covariance component of `igoStep` decomposes as `C + covDelta A q τ m C`. -/
theorem igoStep_snd_eq_add_covDelta (A : Matrix ι ι ℝ) (q τ : ℝ) (m : EuclideanSpace ℝ ι)
    (C : Matrix ι ι ℝ) :
    (igoStep A q τ (m, C)).2 = C + covDelta A q τ m C := by
  rw [igoStep_snd, covDelta_def, sub_smul, one_smul]
  abel

/-- One-step additive decomposition `C_{t+1} = C_t + Δ_C(m_t, C_t)` along the Gaussian IGO
trajectory. -/
theorem igoCov_succ_eq_add_covDelta (A : Matrix ι ι ℝ) (q τ : ℝ) (m₀ : EuclideanSpace ℝ ι)
    (C₀ : Matrix ι ι ℝ) (t : ℕ) :
    igoCov A q τ m₀ C₀ (t + 1) =
      igoCov A q τ m₀ C₀ t + covDelta A q τ (igoMean A q τ m₀ C₀ t) (igoCov A q τ m₀ C₀ t) := by
  rw [igoCov_succ, covDelta_def, sub_smul, one_smul]
  abel

/-- For `0 ≤ q` and `τ ∈ [0, 1]`, the shifted covariance increment `covDelta A q τ m C + τ • C` is
positive semidefinite. -/
theorem posSemidef_covDelta_add_smul (A : Matrix ι ι ℝ) {q τ : ℝ} (hq : 0 ≤ q)
    (hτ : τ ∈ Set.Icc 0 1) (m : EuclideanSpace ℝ ι) (C : Matrix ι ι ℝ) :
    (covDelta A q τ m C + τ • C).PosSemidef := by
  rw [covDelta_def, sub_add_cancel]
  have h1 : (τ • weightedCov A q m C).PosSemidef :=
    (posSemidef_weightedCov A hq m C).smul hτ.1
  have hvec : (Matrix.vecMulVec (weightedMean A q m C - m).ofLp
      (weightedMean A q m C - m).ofLp).PosSemidef := by
    simpa using Matrix.posSemidef_vecMulVec_self_star (weightedMean A q m C - m).ofLp
  have h2 : ((τ * (1 - τ)) •
      Matrix.vecMulVec (weightedMean A q m C - m).ofLp
        (weightedMean A q m C - m).ofLp).PosSemidef :=
    hvec.smul (mul_nonneg hτ.1 (sub_nonneg.mpr hτ.2))
  exact h1.add h2

/-- Loewner lower bound `-(τ • C) ≤ covDelta A q τ m C` in `MatrixOrder` for `0 ≤ q` and
`τ ∈ [0, 1]`. -/
theorem neg_smul_le_covDelta (A : Matrix ι ι ℝ) {q τ : ℝ} (hq : 0 ≤ q)
    (hτ : τ ∈ Set.Icc 0 1) (m : EuclideanSpace ℝ ι) (C : Matrix ι ι ℝ) :
    -(τ • C) ≤ covDelta A q τ m C := by
  rw [Matrix.le_iff, sub_neg_eq_add]
  exact posSemidef_covDelta_add_smul A hq hτ m C

/-- Exact one-step trace identity `Tr(A C_{t+1}) = Tr(A C_t) + Tr(A Δ_C(m_t, C_t))` along the
Gaussian IGO trajectory. -/
theorem trace_mul_igoCov_succ_eq (A : Matrix ι ι ℝ) (q τ : ℝ) (m₀ : EuclideanSpace ℝ ι)
    (C₀ : Matrix ι ι ℝ) (t : ℕ) :
    (A * igoCov A q τ m₀ C₀ (t + 1)).trace =
      (A * igoCov A q τ m₀ C₀ t).trace +
        (A * covDelta A q τ (igoMean A q τ m₀ C₀ t) (igoCov A q τ m₀ C₀ t)).trace := by
  rw [igoCov_succ_eq_add_covDelta, Matrix.mul_add, Matrix.trace_add]

/-- For positive semidefinite `A`, `0 ≤ q`, and `τ ∈ [0, 1]`, the updated Hessian-weighted trace is
at least `(1 - τ) * Tr(A C)`. -/
theorem one_sub_mul_trace_le_trace_add_covDelta {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    {q τ : ℝ} (hq : 0 ≤ q) (hτ : τ ∈ Set.Icc 0 1) (m : EuclideanSpace ℝ ι) (C : Matrix ι ι ℝ) :
    (1 - τ) * (A * C).trace ≤ (A * C).trace + (A * covDelta A q τ m C).trace := by
  let D : Matrix ι ι ℝ := covDelta A q τ m C + τ • C
  have hD : D.PosSemidef := posSemidef_covDelta_add_smul A hq hτ m C
  have htr_nonneg : 0 ≤ (A * D).trace := by
    rw [← trace_scaledCov hA]
    exact (posSemidef_scaledCov (A := A) hD).trace_nonneg
  have htr_eq : (A * D).trace = (A * covDelta A q τ m C).trace + τ * (A * C).trace := by
    dsimp only [D]
    rw [Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  linarith

omit [DecidableEq ι] in
/-- For positive definite `A` and `C` on a nonempty index type, `Tr(A C) > 0`. -/
theorem trace_mul_pos [Nonempty ι] {A C : Matrix ι ι ℝ} (hA : A.PosDef) (hC : C.PosDef) :
    0 < (A * C).trace := by
  classical
  exact (lambdaMax_pos hA hC).trans_le (lambdaMax_le_trace_mul hA.posSemidef hC.posSemidef)

end CovarianceIncrement

/-! ### Worst-case trace contraction factor `γ` -/

section GammaFactor
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Set of one-step trace ratios `1 + Tr(A Δ_C(m, C)) / Tr(A C)` over all Gaussian parameter pairs
`(m, C)` with positive definite covariance `C`. -/
def traceRatioSet (A : Matrix ι ι ℝ) (q τ : ℝ) : Set ℝ :=
  {r : ℝ | ∃ (m : EuclideanSpace ℝ ι) (C : Matrix ι ι ℝ),
    C.PosDef ∧ r = 1 + (A * covDelta A q τ m C).trace / (A * C).trace}

/-- Defining formula for `traceRatioSet`. -/
theorem traceRatioSet_def (A : Matrix ι ι ℝ) (q τ : ℝ) :
    traceRatioSet A q τ =
      {r : ℝ | ∃ (m : EuclideanSpace ℝ ι) (C : Matrix ι ι ℝ),
        C.PosDef ∧ r = 1 + (A * covDelta A q τ m C).trace / (A * C).trace} := by rfl

/-- Membership characterization for `traceRatioSet`. -/
@[simp, grind =]
theorem mem_traceRatioSet {A : Matrix ι ι ℝ} {q τ r : ℝ} :
    r ∈ traceRatioSet A q τ ↔
      ∃ (m : EuclideanSpace ℝ ι) (C : Matrix ι ι ℝ),
        C.PosDef ∧ r = 1 + (A * covDelta A q τ m C).trace / (A * C).trace := by rfl

/-- Worst-case one-step trace contraction factor
`γ = sInf (traceRatioSet A q τ) = inf_{(m, C) ∈ Θ} (1 + Tr(A Δ_C(m, C)) / Tr(A C))`. -/
def gammaFactor (A : Matrix ι ι ℝ) (q τ : ℝ) : ℝ :=
  sInf (traceRatioSet A q τ)

/-- Defining formula for `gammaFactor`. -/
theorem gammaFactor_def (A : Matrix ι ι ℝ) (q τ : ℝ) :
    gammaFactor A q τ = sInf (traceRatioSet A q τ) := by rfl

/-- The set `traceRatioSet A q τ` is always nonempty, witnessed by `(m, C) = (0, 1)`. -/
theorem nonempty_traceRatioSet (A : Matrix ι ι ℝ) (q τ : ℝ) :
    (traceRatioSet A q τ).Nonempty :=
  ⟨_, 0, 1, Matrix.PosDef.one, rfl⟩

private lemma one_sub_mem_lowerBounds_traceRatioSet [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A.PosDef) {q τ : ℝ} (hq : 0 ≤ q) (hτ : τ ∈ Set.Icc 0 1) :
    1 - τ ∈ lowerBounds (traceRatioSet A q τ) := by
  rintro r ⟨m, C, hC, rfl⟩
  have htr_pos : 0 < (A * C).trace := trace_mul_pos hA hC
  have hle := one_sub_mul_trace_le_trace_add_covDelta hA.posSemidef hq hτ m C
  have hdiv : 1 - τ ≤ ((A * C).trace + (A * covDelta A q τ m C).trace) / (A * C).trace :=
    (le_div_iff₀ htr_pos).mpr hle
  rwa [add_div, div_self htr_pos.ne'] at hdiv

/-- On a nonempty space with positive definite `A`, `0 ≤ q`, and `τ ∈ [0, 1]`, the set
`traceRatioSet A q τ` is bounded below (by `1 - τ`). -/
theorem bddBelow_traceRatioSet [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.PosDef)
    {q τ : ℝ} (hq : 0 ≤ q) (hτ : τ ∈ Set.Icc 0 1) :
    BddBelow (traceRatioSet A q τ) :=
  ⟨1 - τ, one_sub_mem_lowerBounds_traceRatioSet hA hq hτ⟩

/-- Every positive definite covariance state `(m, C)` has one-step trace ratio bounded below by
`gammaFactor A q τ`. -/
theorem gammaFactor_le_one_add_div [Nonempty ι] {A C : Matrix ι ι ℝ} (hA : A.PosDef)
    (hC : C.PosDef) {q τ : ℝ} (hq : 0 ≤ q) (hτ : τ ∈ Set.Icc 0 1) (m : EuclideanSpace ℝ ι) :
    gammaFactor A q τ ≤ 1 + (A * covDelta A q τ m C).trace / (A * C).trace :=
  csInf_le (bddBelow_traceRatioSet hA hq hτ) ⟨m, C, hC, rfl⟩

/-- Uniform one-step trace lower bound `γ * Tr(A C_t) ≤ Tr(A C_{t+1})` along every Gaussian IGO
trajectory. -/
theorem gammaFactor_mul_trace_le_succ [Nonempty ι] {A C₀ : Matrix ι ι ℝ} (hA : A.PosDef)
    (hC₀ : C₀.PosDef) (m₀ : EuclideanSpace ℝ ι) {q τ : ℝ} (hq : q ∈ Set.Ioo 0 1)
    (hτ : τ ∈ Set.Ioc 0 1) (t : ℕ) :
    gammaFactor A q τ * (A * igoCov A q τ m₀ C₀ t).trace ≤
      (A * igoCov A q τ m₀ C₀ (t + 1)).trace := by
  let m_t := igoMean A q τ m₀ C₀ t
  let C_t := igoCov A q τ m₀ C₀ t
  have hC_t : C_t.PosDef := posDef_igoCov hA hC₀ m₀ hq hτ t
  have htr_pos : 0 < (A * C_t).trace := trace_mul_pos hA hC_t
  have hle := gammaFactor_le_one_add_div hA hC_t hq.1.le ⟨hτ.1.le, hτ.2⟩ m_t
  have hmul : gammaFactor A q τ * (A * C_t).trace ≤
      (1 + (A * covDelta A q τ m_t C_t).trace / (A * C_t).trace) * (A * C_t).trace :=
    mul_le_mul_of_nonneg_right hle htr_pos.le
  have hsimp : (1 + (A * covDelta A q τ m_t C_t).trace / (A * C_t).trace) * (A * C_t).trace =
      (A * C_t).trace + (A * covDelta A q τ m_t C_t).trace := by
    rw [add_mul, one_mul, div_mul_cancel₀ _ htr_pos.ne']
  rw [trace_mul_igoCov_succ_eq]
  exact hmul.trans_eq hsimp

/-- Universal lower bound `1 - τ ≤ gammaFactor A q τ` for positive definite `A`, `0 ≤ q`, and
`τ ∈ [0, 1]`. -/
theorem one_sub_le_gammaFactor [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.PosDef)
    {q τ : ℝ} (hq : 0 ≤ q) (hτ : τ ∈ Set.Icc 0 1) :
    1 - τ ≤ gammaFactor A q τ :=
  le_csInf (nonempty_traceRatioSet A q τ) (one_sub_mem_lowerBounds_traceRatioSet hA hq hτ)

/-- Strict positivity `0 < gammaFactor A q τ` for positive definite `A`, `0 ≤ q`, and
`τ ∈ [0, 1)`. -/
theorem gammaFactor_pos [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.PosDef)
    {q τ : ℝ} (hq : 0 ≤ q) (hτ : τ ∈ Set.Ico 0 1) :
    0 < gammaFactor A q τ :=
  (sub_pos.mpr hτ.2).trans_le (one_sub_le_gammaFactor hA hq ⟨hτ.1, hτ.2.le⟩)

/-- Strict upper bound `gammaFactor A q τ < 1` for positive definite `A`, `q ∈ (0, 1)`, and
`τ ∈ (0, 1]`, witnessed by strict expected-objective progress from `(m₀, C₀) = (0, 1)`. -/
theorem gammaFactor_lt_one [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.PosDef)
    {q τ : ℝ} (hq : q ∈ Set.Ioo 0 1) (hτ : τ ∈ Set.Ioc 0 1) :
    gammaFactor A q τ < 1 := by
  let m₀ : EuclideanSpace ℝ ι := 0
  let C₀ : Matrix ι ι ℝ := 1
  have hC₀ : C₀.PosDef := Matrix.PosDef.one
  have hC₁ : (igoCov A q τ m₀ C₀ 1).PosDef := posDef_igoCov hA hC₀ m₀ hq hτ 1
  have hV₀ : expectedObj A (igoDist A q τ m₀ C₀ 0) = (A * C₀).trace := by
    rw [igoDist_def, igoMean_zero, igoCov_zero,
      expectedObj_multivariateGaussian hA.isHermitian hC₀.posSemidef m₀]
    simp [m₀]
  have hV₁_ge : (A * igoCov A q τ m₀ C₀ 1).trace ≤ expectedObj A (igoDist A q τ m₀ C₀ 1) := by
    rw [igoDist_def, expectedObj_multivariateGaussian hA.isHermitian hC₁.posSemidef]
    linarith [quadObj_nonneg hA.posSemidef (igoMean A q τ m₀ C₀ 1)]
  have hμ₂_pos : 0 < centralObjMoment A (igoDist A q τ m₀ C₀ 0) 2 := by
    rw [igoDist_def, igoMean_zero, igoCov_zero]
    exact centralObjMoment_two_pos hA hC₀ m₀
  have hμ₄_nonneg : 0 ≤ centralObjMoment A (igoDist A q τ m₀ C₀ 0) 4 := by
    rw [centralObjMoment_def]
    exact integral_nonneg fun _ ↦ by positivity
  have hdrop_pos : 0 < τ * (1 - q) *
      Real.sqrt (1 / (centralObjMoment A (igoDist A q τ m₀ C₀ 0) 4 /
        (centralObjMoment A (igoDist A q τ m₀ C₀ 0) 2) ^ 2 + 3)) *
      Real.sqrt (centralObjMoment A (igoDist A q τ m₀ C₀ 0) 2) := by
    have hτ_pos : 0 < τ := hτ.1
    have hq_pos : 0 < 1 - q := sub_pos.mpr hq.2
    have hrad_pos : 0 < 1 / (centralObjMoment A (igoDist A q τ m₀ C₀ 0) 4 /
        (centralObjMoment A (igoDist A q τ m₀ C₀ 0) 2) ^ 2 + 3) := by positivity
    exact mul_pos (mul_pos (mul_pos hτ_pos hq_pos) (Real.sqrt_pos.mpr hrad_pos))
      (Real.sqrt_pos.mpr hμ₂_pos)
  have hstep := expectedObj_igoDist_succ_le hA hC₀ m₀ hq hτ 0
  have htr_succ := trace_mul_igoCov_succ_eq A q τ m₀ C₀ 0
  rw [igoMean_zero, igoCov_zero] at htr_succ
  have hdelta_neg : (A * covDelta A q τ m₀ C₀).trace < 0 := by
    linarith [hV₀, hV₁_ge, hdrop_pos, hstep, htr_succ]
  have htr₀_pos : 0 < (A * C₀).trace := trace_mul_pos hA hC₀
  have hdiv_neg : (A * covDelta A q τ m₀ C₀).trace / (A * C₀).trace < 0 :=
    div_neg_of_neg_of_pos hdelta_neg htr₀_pos
  exact (gammaFactor_le_one_add_div hA hC₀ hq.1.le ⟨hτ.1.le, hτ.2⟩ m₀).trans_lt (by linarith)

end GammaFactor

/-! ### Invariant scaled-inverse covariance manifold `(0, c₀ • A⁻¹)` -/

section InvariantManifold
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma quadObj_neg (A : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    quadObj A (-x) = quadObj A x := by
  rw [quadObj_def, map_neg, inner_neg_left, inner_neg_right, neg_neg, ← quadObj_def]

private lemma truncWeight_zero_mean_neg (A : Matrix ι ι ℝ) (q : ℝ) (C : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) :
    truncWeight (ProbabilityTheory.multivariateGaussian 0 C) (quadObj A) q (-x) =
      truncWeight (ProbabilityTheory.multivariateGaussian 0 C) (quadObj A) q x := by
  let P := ProbabilityTheory.multivariateGaussian 0 C
  rw [truncWeight_def, truncWeight_def, truncInd_def, truncInd_def]
  congr 1
  by_cases hx : quadObj A x ≤ quantileThreshold P (quadObj A) q
  · have hnx : quadObj A (-x) ≤ quantileThreshold P (quadObj A) q := by rwa [quadObj_neg]
    rw [indicator_of_mem hnx, indicator_of_mem hx]; rfl
  · have hnx : ¬ quadObj A (-x) ≤ quantileThreshold P (quadObj A) q := by rwa [quadObj_neg]
    rw [indicator_of_notMem hnx, indicator_of_notMem hx]

private lemma measurable_truncWeight_local (A : Matrix ι ι ℝ) (q : ℝ)
    (m : EuclideanSpace ℝ ι) (C : Matrix ι ι ℝ) :
    Measurable (truncWeight (ProbabilityTheory.multivariateGaussian m C) (quadObj A) q) := by
  have hs : MeasurableSet {y : EuclideanSpace ℝ ι | quadObj A y ≤
      quantileThreshold (ProbabilityTheory.multivariateGaussian m C) (quadObj A) q} :=
    measurable_quadObj A measurableSet_Iic
  have h : truncWeight (ProbabilityTheory.multivariateGaussian m C) (quadObj A) q =
      fun x ↦ q⁻¹ * {y | quadObj A y ≤
        quantileThreshold (ProbabilityTheory.multivariateGaussian m C) (quadObj A) q}.indicator
        (1 : EuclideanSpace ℝ ι → ℝ) x := by
    ext x; rw [truncWeight_def, truncInd_def]
  rw [h]
  exact measurable_const.mul ((measurable_const : Measurable (1 : EuclideanSpace ℝ ι → ℝ)).indicator
    hs)

private lemma abs_truncWeight_le_local (A : Matrix ι ι ℝ) (q : ℝ) (m : EuclideanSpace ℝ ι)
    (C : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    |truncWeight (ProbabilityTheory.multivariateGaussian m C) (quadObj A) q x| ≤ |q⁻¹| := by
  rw [truncWeight_def, truncInd_def, abs_mul]
  by_cases hx : quadObj A x ≤
      quantileThreshold (ProbabilityTheory.multivariateGaussian m C) (quadObj A) q
  · rw [indicator_of_mem hx, Pi.one_apply, abs_one, mul_one]
  · rw [indicator_of_notMem hx, abs_zero, mul_zero]; exact abs_nonneg _

omit [DecidableEq ι] in
private lemma integral_stdGaussian_comp_lie {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι) {g : EuclideanSpace ℝ ι → E}
    (hg : AEStronglyMeasurable g (stdGaussian (EuclideanSpace ℝ ι))) :
    ∫ z, g (U z) ∂(stdGaussian (EuclideanSpace ℝ ι)) =
      ∫ z, g z ∂(stdGaussian (EuclideanSpace ℝ ι)) := by
  have hmap := ProbabilityTheory.stdGaussian_map U
  have hg' : AEStronglyMeasurable g ((stdGaussian (EuclideanSpace ℝ ι)).map U) := by
    rwa [hmap]
  rw [← integral_map U.continuous.measurable.aemeasurable hg', hmap]

/-- By central symmetry of `N(0, C)` and evenness of `x ↦ xᵀ A x`, the truncation-weighted mean
`weightedMean A q 0 C` vanishes for every matrix `A`, quantile parameter `q`, and covariance
parameter `C`. -/
theorem weightedMean_zero (A : Matrix ι ι ℝ) (q : ℝ) (C : Matrix ι ι ℝ) :
    weightedMean A q 0 C = 0 := by
  let P := ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ ι) C
  let γ := stdGaussian (EuclideanSpace ℝ ι)
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt C)
  have hP : P = γ.map L := TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt C
  let F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι :=
    fun x ↦ truncWeight P (quadObj A) q x • x
  have hF_meas : Measurable F := (measurable_truncWeight_local A q 0 C).smul measurable_id
  rw [weightedMean_def]
  change ∫ x, F x ∂P = 0
  rw [hP, integral_map L.measurable.aemeasurable hF_meas.aestronglyMeasurable]
  let g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun z ↦ F (L z)
  have hg_meas : Measurable g := hF_meas.comp L.measurable
  have hsym :=
    integral_stdGaussian_comp_lie (LinearIsometryEquiv.neg ℝ) hg_meas.aestronglyMeasurable
  have hg_neg : (fun z ↦ g (LinearIsometryEquiv.neg ℝ z)) = fun z ↦ -g z := by
    ext z : 1
    change truncWeight P (quadObj A) q (L (-z)) • L (-z) =
      -(truncWeight P (quadObj A) q (L z) • L z)
    rw [map_neg, smul_neg]
    dsimp only [P]
    rw [truncWeight_zero_mean_neg]
  rw [hg_neg, integral_neg] at hsym
  ext i
  have hi := congrArg (fun v : EuclideanSpace ℝ ι ↦ v i) hsym
  simp only [PiLp.neg_apply, PiLp.zero_apply] at hi ⊢
  linarith

/-- Specialization of `weightedMean_zero` to scaled inverse-Hessian covariances `c • A⁻¹`. -/
theorem weightedMean_zero_smul_inv (A : Matrix ι ι ℝ) (q c : ℝ) :
    weightedMean A q 0 (c • A⁻¹) = 0 :=
  weightedMean_zero A q (c • A⁻¹)

/-- Starting from `m₀ = 0`, the Gaussian IGO mean `igoMean A q τ 0 C₀ t` remains at `0` for all
iterations `t : ℕ`. -/
theorem igoMean_zero_init (A : Matrix ι ι ℝ) (q τ : ℝ) (C₀ : Matrix ι ι ℝ) :
    ∀ t : ℕ, igoMean A q τ 0 C₀ t = 0 := by
  intro t
  induction t with
  | zero => exact igoMean_zero A q τ 0 C₀
  | succ t ih =>
    rw [igoMean_succ, ih, weightedMean_zero, smul_zero, smul_zero, add_zero]

/-- Starting from `(0, c₀ • A⁻¹)`, the Gaussian IGO mean `igoMean A q τ 0 (c₀ • A⁻¹) t` remains at
`0` for all iterations `t : ℕ`. -/
theorem igoMean_zero_smul_inv (A : Matrix ι ι ℝ) (q τ c₀ : ℝ) :
    ∀ t : ℕ, igoMean A q τ 0 (c₀ • A⁻¹) t = 0 :=
  igoMean_zero_init A q τ (c₀ • A⁻¹)

private def flipSignLIE (i₀ : ι) : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι :=
  LinearIsometryEquiv.mk
    { toFun := fun z ↦ WithLp.toLp 2 (fun k ↦ if k = i₀ then -z.ofLp k else z.ofLp k)
      invFun := fun z ↦ WithLp.toLp 2 (fun k ↦ if k = i₀ then -z.ofLp k else z.ofLp k)
      map_add' := fun x y ↦ by ext k; by_cases hk : k = i₀ <;> simp [hk]; ring
      map_smul' := fun r x ↦ by ext k; by_cases hk : k = i₀ <;> simp [hk]
      left_inv := fun x ↦ by ext k; by_cases hk : k = i₀ <;> simp [hk]
      right_inv := fun x ↦ by ext k; by_cases hk : k = i₀ <;> simp [hk] }
    (fun z ↦ by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change ‖(if k = i₀ then -z.ofLp k else z.ofLp k)‖ ^ 2 = ‖z.ofLp k‖ ^ 2
      by_cases hk : k = i₀ <;> simp [hk])

private def permLIE (σ : ι ≃ ι) : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι :=
  LinearIsometryEquiv.mk
    { toFun := fun z ↦ WithLp.toLp 2 (fun k ↦ z.ofLp (σ k))
      invFun := fun z ↦ WithLp.toLp 2 (fun k ↦ z.ofLp (σ.symm k))
      map_add' := fun x y ↦ by ext k; simp
      map_smul' := fun r x ↦ by ext k; simp
      left_inv := fun x ↦ by ext k; simp
      right_inv := fun x ↦ by ext k; simp }
    (fun z ↦ by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      congr 1
      exact σ.sum_comp fun k ↦ ‖z.ofLp k‖ ^ 2)

private lemma posDef_smul_inv {A : Matrix ι ι ℝ} (hA : A.PosDef) {c : ℝ} (hc : 0 < c) :
    (c • A⁻¹).PosDef := by
  have h1 : (1 - CFC.sqrt A * (0 : Matrix ι ι ℝ) * CFC.sqrt A).PosDef := by
    simpa using Matrix.PosDef.one
  have hA_inv : A⁻¹.PosDef := by
    simpa using (hA.posDef_inv_sub_iff (0 : Matrix ι ι ℝ)).mpr h1
  exact hA_inv.smul hc

private lemma vecMulVec_toEuclideanCLM_sqrt {C : Matrix ι ι ℝ} (z : EuclideanSpace ℝ ι) :
    Matrix.vecMulVec (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt C) z).ofLp
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt C) z).ofLp =
      CFC.sqrt C * Matrix.vecMulVec z.ofLp z.ofLp * CFC.sqrt C := by
  have hS_sym : (CFC.sqrt C)ᵀ = CFC.sqrt C := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg C)).isHermitian.eq]
  ext i j
  simp only [Matrix.vecMulVec_apply, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
    Matrix.mul_apply]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hjl : CFC.sqrt C j l = CFC.sqrt C l j := congrFun (congrFun hS_sym l) j
  rw [hjl]
  ring

private def matrixEntryCLM_local (i j : ι) : Matrix ι ι ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private def sandwichCLM (S : Matrix ι ι ℝ) : Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ S * M * S
      map_add' := fun M₁ M₂ ↦ by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun r M ↦ by rw [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] }

private lemma opNorm_vecMulVec_le_local (z : EuclideanSpace ℝ ι) :
    ‖Matrix.vecMulVec z.ofLp z.ofLp‖ ≤ ‖z‖ ^ 2 := by
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg ‖z‖) fun w ↦ ?_
  have hact : Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (Matrix.vecMulVec z.ofLp z.ofLp) w =
      ⟪z, w⟫_ℝ • z := by
    ext r
    simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun s _ ↦ by ring
  rw [hact, norm_smul, Real.norm_eq_abs]
  calc |⟪z, w⟫_ℝ| * ‖z‖ ≤ (‖z‖ * ‖w‖) * ‖z‖ :=
        mul_le_mul_of_nonneg_right (abs_real_inner_le_norm z w) (norm_nonneg z)
    _ = ‖z‖ ^ 2 * ‖w‖ := by ring

private lemma integrable_bounded_smul_vecMulVec_stdGaussian
    {w : EuclideanSpace ℝ ι → ℝ} (hw_meas : Measurable w) {K : ℝ} (hK : 0 ≤ K)
    (hw_le : ∀ z, |w z| ≤ K) :
    Integrable (fun z : EuclideanSpace ℝ ι ↦ w z • Matrix.vecMulVec z.ofLp z.ofLp)
      (stdGaussian (EuclideanSpace ℝ ι)) := by
  let γ := stdGaussian (EuclideanSpace ℝ ι)
  have hnorm2 : Integrable (fun z : EuclideanSpace ℝ ι ↦ ‖z‖ ^ 2) γ := by
    simpa using (IsGaussian.memLp_id γ 2 (by simp)).integrable_norm_pow' (p := 2)
  have hcont : Continuous (fun z : EuclideanSpace ℝ ι ↦ Matrix.vecMulVec z.ofLp z.ofLp) := by
    refine continuous_pi fun r ↦ continuous_pi fun s ↦ ?_
    simp only [Matrix.vecMulVec_apply]
    fun_prop
  refine (hnorm2.const_mul K).mono' (hw_meas.aestronglyMeasurable.smul hcont.aestronglyMeasurable)
    (ae_of_all _ fun z ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul (hw_le z) (opNorm_vecMulVec_le_local z) (norm_nonneg _) hK

section NonemptyInvariantManifold
variable [Nonempty ι]

private lemma quadObj_sqrt_smul_inv {A : Matrix ι ι ℝ} (hA : A.PosDef) {c : ℝ} (hc : 0 < c)
    (z : EuclideanSpace ℝ ι) :
    quadObj A (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (c • A⁻¹)) z) = c * ‖z‖ ^ 2 := by
  let C : Matrix ι ι ℝ := c • A⁻¹
  have hC : C.PosDef := posDef_smul_inv hA hc
  have hB : (whitenedObj A C).IsHermitian := isHermitian_whitenedObj (C := C) hA.isHermitian
  have hdet : IsUnit A.det := isUnit_iff_ne_zero.mpr hA.det_pos.ne'
  have hmul : A * C = Matrix.diagonal (fun _ : ι ↦ c) := by
    dsimp only [C]
    rw [Matrix.mul_smul, Matrix.mul_nonsing_inv A hdet, ← Matrix.diagonal_one,
      ← Matrix.diagonal_smul, Pi.smul_def]
    simp
  have hspec : Set.range hB.eigenvalues = {c} := by
    rw [← hB.spectrum_real_eq_range_eigenvalues, spectrum_whitenedObj_eq_mul hC.posSemidef, hmul]
    ext r
    simp
  have heig : ∀ i : ι, hB.eigenvalues i = c :=
    fun i ↦ Set.mem_singleton_iff.mp (hspec ▸ Set.mem_range_self i)
  have hadd := quadObj_add_sqrt hA.isHermitian C 0 z
  rw [zero_add, quadObj_zero, map_zero, inner_zero_left, mul_zero, zero_add, zero_add] at hadd
  rw [hadd]
  let b := hB.eigenvectorBasis
  have hz : z = ∑ i, ⟪b i, z⟫_ℝ • b i := (b.sum_repr' z).symm
  have hqB : quadObj (whitenedObj A C) z = ∑ i, hB.eigenvalues i * ‖⟪b i, z⟫_ℝ‖ ^ 2 := by
    conv_lhs => rw [quadObj_def, hz]
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using
      hB.inner_toEuclideanLin_sum_smul_eigenvectorBasis (fun i ↦ ⟪b i, z⟫_ℝ)
  have hnorm : ‖z‖ ^ 2 = ∑ i, ‖⟪b i, z⟫_ℝ‖ ^ 2 := by
    simpa [Real.norm_eq_abs, sq_abs] using (b.sum_sq_inner_right z).symm
  rw [hqB, hnorm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [heig i]

/-- At `(0, c • A⁻¹)` with positive definite `A`, `0 < c`, and `q ∈ (0, 1)`, the
truncation-weighted covariance `weightedCov A q 0 (c • A⁻¹)` is a strictly positive scalar multiple
`α • A⁻¹` of `A⁻¹`. -/
theorem exists_weightedCov_zero_smul_inv {A : Matrix ι ι ℝ} (hA : A.PosDef) {c : ℝ} (hc : 0 < c)
    {q : ℝ} (hq : q ∈ Set.Ioo 0 1) :
    ∃ α : ℝ, 0 < α ∧ weightedCov A q 0 (c • A⁻¹) = α • A⁻¹ := by
  let C : Matrix ι ι ℝ := c • A⁻¹
  have hC : C.PosDef := posDef_smul_inv hA hc
  let P := ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ ι) C
  let γ := stdGaussian (EuclideanSpace ℝ ι)
  let S := CFC.sqrt C
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) S
  have hP : P = γ.map L := TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt C
  let w : EuclideanSpace ℝ ι → ℝ := fun z ↦ truncWeight P (quadObj A) q (L z)
  have hw_meas : Measurable w := (measurable_truncWeight_local A q 0 C).comp L.measurable
  have hw_le : ∀ z, |w z| ≤ |q⁻¹| := fun z ↦ abs_truncWeight_le_local A q 0 C (L z)
  have hw_orth : ∀ (U : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι) (z : EuclideanSpace ℝ ι),
      w (U z) = w z := fun U z ↦ by
    dsimp only [w]
    rw [truncWeight_def, truncWeight_def, truncInd_def, truncInd_def]
    have hq_eq : quadObj A (L (U z)) = quadObj A (L z) := by
      rw [quadObj_sqrt_smul_inv hA hc (U z), quadObj_sqrt_smul_inv hA hc z, U.norm_map]
    congr 1
    by_cases hz : quadObj A (L z) ≤ quantileThreshold P (quadObj A) q
    · have huz : quadObj A (L (U z)) ≤ quantileThreshold P (quadObj A) q := by rwa [hq_eq]
      rw [indicator_of_mem huz, indicator_of_mem hz]; rfl
    · have huz : ¬ quadObj A (L (U z)) ≤ quantileThreshold P (quadObj A) q := by rwa [hq_eq]
      rw [indicator_of_notMem huz, indicator_of_notMem hz]
  have hint_M : Integrable (fun z : EuclideanSpace ℝ ι ↦ w z • Matrix.vecMulVec z.ofLp z.ofLp) γ :=
    integrable_bounded_smul_vecMulVec_stdGaussian hw_meas (abs_nonneg q⁻¹) hw_le
  let M : Matrix ι ι ℝ := ∫ z, w z • Matrix.vecMulVec z.ofLp z.ofLp ∂γ
  have hM_entry : ∀ i j : ι, M i j = ∫ z, w z * (z.ofLp i * z.ofLp j) ∂γ := fun i j ↦ by
    change matrixEntryCLM_local i j (∫ z, w z • Matrix.vecMulVec z.ofLp z.ofLp ∂γ) = _
    exact ((matrixEntryCLM_local i j).integral_comp_comm hint_M).symm
  have hcov_eq_SMS : weightedCov A q 0 C = S * M * S := by
    let F : EuclideanSpace ℝ ι → Matrix ι ι ℝ :=
      fun x ↦ truncWeight P (quadObj A) q x • Matrix.vecMulVec x.ofLp x.ofLp
    have hF_meas : Measurable F := by
      refine (measurable_truncWeight_local A q 0 C).smul ?_
      refine measurable_pi_iff.mpr fun r ↦ measurable_pi_iff.mpr fun s ↦ ?_
      simp only [Matrix.vecMulVec_apply]
      fun_prop
    rw [weightedCov_def, weightedMean_zero A q C]
    simp only [sub_zero]
    change ∫ x, F x ∂P = S * M * S
    rw [hP, integral_map L.measurable.aemeasurable hF_meas.aestronglyMeasurable]
    have hpt : (fun z : EuclideanSpace ℝ ι ↦ F (L z)) =
        fun z ↦ sandwichCLM S (w z • Matrix.vecMulVec z.ofLp z.ofLp) := by
      ext z i j
      change (w z • Matrix.vecMulVec (L z).ofLp (L z).ofLp) i j =
        (S * (w z • Matrix.vecMulVec z.ofLp z.ofLp) * S) i j
      rw [vecMulVec_toEuclideanCLM_sqrt, Matrix.mul_smul, Matrix.smul_mul]
    rw [hpt]
    exact (sandwichCLM S).integral_comp_comm hint_M
  have hM_off : ∀ {i j : ι}, i ≠ j → M i j = 0 := fun {i j} hij ↦ by
    rw [hM_entry i j]
    let g : EuclideanSpace ℝ ι → ℝ := fun z ↦ w z * (z.ofLp i * z.ofLp j)
    have hg_meas : Measurable g := hw_meas.mul (by fun_prop)
    have hsym := integral_stdGaussian_comp_lie (flipSignLIE i) hg_meas.aestronglyMeasurable
    have hg_flip : (fun z ↦ g (flipSignLIE i z)) = fun z ↦ -g z := by
      ext z
      dsimp only [g]
      rw [hw_orth (flipSignLIE i) z]
      change w z * ((if i = i then -z.ofLp i else z.ofLp i) *
        (if j = i then -z.ofLp j else z.ofLp j)) = -(w z * (z.ofLp i * z.ofLp j))
      simp only [↓reduceIte, hij.symm]
      ring
    rw [hg_flip, integral_neg] at hsym
    linarith
  have hM_diag : ∀ i j : ι, M i i = M j j := fun i j ↦ by
    rw [hM_entry i i, hM_entry j j]
    let g : EuclideanSpace ℝ ι → ℝ := fun z ↦ w z * (z.ofLp i * z.ofLp i)
    have hg_meas : Measurable g := hw_meas.mul (by fun_prop)
    have hsym := integral_stdGaussian_comp_lie (permLIE (Equiv.swap i j))
      hg_meas.aestronglyMeasurable
    have hg_swap : (fun z ↦ g (permLIE (Equiv.swap i j) z)) =
        fun z ↦ w z * (z.ofLp j * z.ofLp j) := by
      ext z
      dsimp only [g]
      rw [hw_orth (permLIE (Equiv.swap i j)) z]
      change w z * (z.ofLp (Equiv.swap i j i) * z.ofLp (Equiv.swap i j i)) =
        w z * (z.ofLp j * z.ofLp j)
      rw [Equiv.swap_apply_left]
    rw [← hsym, hg_swap]
  let ⟨i₀⟩ := ‹Nonempty ι›
  let β : ℝ := M i₀ i₀
  have hM_scalar : M = β • (1 : Matrix ι ι ℝ) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      exact hM_diag i i₀
    · rw [Matrix.smul_apply, Matrix.one_apply_ne hij, smul_eq_mul, mul_zero]
      exact hM_off hij
  have hcov_smul : weightedCov A q 0 C = (β * c) • A⁻¹ := by
    rw [hcov_eq_SMS, hM_scalar, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      CFC.sqrt_mul_sqrt_self C hC.posSemidef.nonneg]
    dsimp only [C]
    rw [smul_smul]
  refine ⟨β * c, ?_, hcov_smul⟩
  have hcov_pd : (weightedCov A q 0 C).PosDef := posDef_weightedCov hA hC 0 hq
  have htr_pos : 0 < (A * weightedCov A q 0 C).trace := trace_mul_pos hA hcov_pd
  have hA_inv_pd : A⁻¹.PosDef := by simpa using posDef_smul_inv hA one_pos
  have htr_inv_pos : 0 < (A * A⁻¹).trace := trace_mul_pos hA hA_inv_pd
  rw [hcov_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] at htr_pos
  exact pos_of_mul_pos_left htr_pos htr_inv_pos.le

/-- Starting from `(0, c₀ • A⁻¹)` with positive definite `A`, `0 < c₀`, `q ∈ (0, 1)`, and
`τ ∈ (0, 1]`, the covariance matrix `igoCov A q τ 0 (c₀ • A⁻¹) t` remains a strictly positive
scalar multiple `c • A⁻¹` of `A⁻¹` at every iteration `t : ℕ`. -/
theorem exists_igoCov_zero_smul_inv {A : Matrix ι ι ℝ} (hA : A.PosDef) {c₀ : ℝ} (hc₀ : 0 < c₀)
    {q τ : ℝ} (hq : q ∈ Set.Ioo 0 1) (hτ : τ ∈ Set.Ioc 0 1) :
    ∀ t : ℕ, ∃ c : ℝ, 0 < c ∧ igoCov A q τ 0 (c₀ • A⁻¹) t = c • A⁻¹ := by
  intro t
  induction t with
  | zero => exact ⟨c₀, hc₀, igoCov_zero A q τ 0 (c₀ • A⁻¹)⟩
  | succ t ih =>
    obtain ⟨c, hc, hCt⟩ := ih
    obtain ⟨α, hα, hW⟩ := exists_weightedCov_zero_smul_inv hA hc hq
    refine ⟨(1 - τ) * c + τ * α, ?_, ?_⟩
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hτ.2) hc.le) (mul_pos hτ.1 hα)
    · rw [igoCov_succ, igoMean_zero_smul_inv, hCt, weightedMean_zero_smul_inv, sub_zero, hW]
      have hvec0 : Matrix.vecMulVec (0 : EuclideanSpace ℝ ι).ofLp
          (0 : EuclideanSpace ℝ ι).ofLp = 0 := by
        ext i j; simp
      rw [hvec0, smul_zero, add_zero, smul_smul, smul_smul, ← add_smul]

/-- Along the trajectory initialized at `(0, c₀ • A⁻¹)` with positive definite `A`, `0 < c₀`,
`q ∈ (0, 1)`, and `τ ∈ (0, 1]`, the spectral condition number `condNum A (igoCov ... t)` equals `1`
for every `t : ℕ`, establishing multi-dimensional anisotropic non-vacuity of the frequent
condition-number bound. -/
theorem condNum_igoCov_zero_smul_inv {A : Matrix ι ι ℝ} (hA : A.PosDef) {c₀ : ℝ} (hc₀ : 0 < c₀)
    {q τ : ℝ} (hq : q ∈ Set.Ioo 0 1) (hτ : τ ∈ Set.Ioc 0 1) :
    ∀ t : ℕ, condNum A (igoCov A q τ 0 (c₀ • A⁻¹) t) = 1 := by
  intro t
  obtain ⟨c, hc, hCt⟩ := exists_igoCov_zero_smul_inv hA hc₀ hq hτ t
  rw [hCt]
  exact condNum_smul_inv hA hc

end NonemptyInvariantManifold

end InvariantManifold

end Papers.arxiv_2606_17523
