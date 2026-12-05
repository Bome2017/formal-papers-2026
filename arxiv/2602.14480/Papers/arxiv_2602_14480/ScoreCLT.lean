module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meixia Lin, Ziyang Zeng, Yangjing Zhang,
   "Graph-Guided Fused Regularization for Single- and Multi-Task Regression on Spatiotemporal Data",
   arXiv:2602.14480 (2026-02-16), https://arxiv.org/abs/2602.14480v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4 (licensed
   under Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2602_14480/README.md.
-/

public import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
public import Papers.arxiv_2602_14480.Model

import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Design Regularity and Joint Score-Fluctuation Central Limit Theorem

This module formalizes the first part of Section 3 (`\label{sec: consistency}`, lines 307–340
of `GGFL_arxiv.tex`) of `arXiv:2602.14480v1`: prefix predictors,
the empirical Gram operator `ℳ_n = (1 / n) 𝒳_n^* 𝒳_n`, positive definite self-adjoint operators
and their continuous linear automorphisms, the i.i.d. noise and regular-design assumptions,
eventual injectivity of `predOp`, synthetic responses, normalized score fluctuations, the
limiting Kronecker covariance `Σ_ε ⊗ₖ M` (`eq: cov`), and the joint multivariate Gaussian
central limit theorem via Lindeberg–Feller without extra leverage assumptions.

## Main declarations

* **Prefix design & Gram operator**: `prefixPredictors`, `empGramOp`,
  `inner_empGramOp_eq`, `empGramOp_nonneg`, `IsPosDefSelfAdjOp`,
  `exists_pos_mul_norm_sq_le_inner_of_isPosDef`, `posDefEquiv`.
* **Assumptions & operator convergence**: `IsIIDNoise`, `posSemidef_of_isIIDNoise`,
  `IsDesignRegular`, `empGramOpDiff`, `tendsto_empGramOpDiff_zero`,
  `abs_inner_empGramOp_sub_le`, `eventually_injective_predOp_of_isDesignRegular`.
* **Synthetic responses & joint CLT (`eq: cov`)**: `synthResponses`,
  `aemeasurable_synthResponses`, `scoreFluctuation`, `designGramMatrix`,
  `limitCovMatrix`, `posSemidef_limitCovMatrix`,
  `tendstoInDistribution_scoreFluctuation`,
  `tendstoInDistribution_scoreFluctuation_slice`, `covariance_limitGaussian_eq`.

## Source correspondence

Corresponds to `GGFL_arxiv.tex`, Section `\label{sec: consistency}`:
* `\label{assu: iid}`: `IsIIDNoise`, `posSemidef_of_isIIDNoise`.
* `\label{assu: regularity}`: `empGramOp`, `IsPosDefSelfAdjOp`, `IsDesignRegular`,
  `eventually_injective_predOp_of_isDesignRegular`.
* `\label{eq: cov}`: `scoreFluctuation`, `limitCovMatrix`,
  `tendstoInDistribution_scoreFluctuation`,
  `tendstoInDistribution_scoreFluctuation_slice`, `covariance_limitGaussian_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_14480

open scoped Matrix.Norms.Frobenius Papers.arxiv_2602_14480 ENNReal NNReal InnerProductSpace
  Topology
open Filter MeasureTheory ProbabilityTheory

/-! ### 1. Prefix Predictors, Empirical Gram Operator, and Positivity -/

/-- First `n` predictor matrices `X 0, ..., X (n - 1)` viewed on `Fin n`. -/
def prefixPredictors {t s : ℕ} (X : ℕ → Matrix (Fin t) (Fin s) ℝ) (n : ℕ) :
    Fin n → Matrix (Fin t) (Fin s) ℝ := fun k ↦ X k.1

/-- Definitional expansion of `prefixPredictors`. -/
theorem prefixPredictors_def {t s : ℕ} (X : ℕ → Matrix (Fin t) (Fin s) ℝ) (n : ℕ) :
    prefixPredictors X n = fun k ↦ X k.1 := rfl

/-- Evaluation of `prefixPredictors X n` at `k : Fin n` equals `X k.1`. -/
@[simp, grind =]
theorem prefixPredictors_apply {t s : ℕ} (X : ℕ → Matrix (Fin t) (Fin s) ℝ) (n : ℕ)
    (k : Fin n) : prefixPredictors X n k = X k.1 := rfl

/-- Empirical predictor covariance (Gram) operator `ℳ_n = (1 / n) • 𝒳ₙ^* 𝒳ₙ`. -/
noncomputable def empGramOp {t s : ℕ} (X : ℕ → Matrix (Fin t) (Fin s) ℝ) (n : ℕ) :
    Matrix (Fin t) (Fin s) ℝ →L[ℝ] Matrix (Fin t) (Fin s) ℝ :=
  (1 / (n : ℝ)) • ((predOp (prefixPredictors X n)).adjoint ∘L predOp (prefixPredictors X n))

/-- Definitional expansion of `empGramOp`. -/
theorem empGramOp_def {t s : ℕ} (X : ℕ → Matrix (Fin t) (Fin s) ℝ) (n : ℕ) :
    empGramOp X n = (1 / (n : ℝ)) •
      ((predOp (prefixPredictors X n)).adjoint ∘L predOp (prefixPredictors X n)) := rfl

/-- Action of `empGramOp X n` on a matrix `θ`. -/
theorem empGramOp_apply {t s : ℕ} (X : ℕ → Matrix (Fin t) (Fin s) ℝ) (n : ℕ)
    (θ : Matrix (Fin t) (Fin s) ℝ) :
    empGramOp X n θ = (1 / (n : ℝ)) • ∑ k : Fin n, ⟪X k.1, θ⟫_ℝ • X k.1 := by
  change (1 / (n : ℝ)) • (((predOp (prefixPredictors X n)).adjoint ∘L
    predOp (prefixPredictors X n)) θ) = _
  rw [predOp_adjoint_comp_apply]; simp_rw [prefixPredictors_apply]

/-- Inner-product expression for `empGramOp X n` as an empirical sum over `k : Fin n`. -/
theorem inner_empGramOp_eq_sum {t s : ℕ} (X : ℕ → Matrix (Fin t) (Fin s) ℝ) (n : ℕ)
    (θ₁ θ₂ : Matrix (Fin t) (Fin s) ℝ) :
    ⟪θ₁, empGramOp X n θ₂⟫_ℝ =
      (1 / (n : ℝ)) * ∑ k : Fin n, ⟪X k.1, θ₁⟫_ℝ * ⟪X k.1, θ₂⟫_ℝ := by
  rw [empGramOp_apply, real_inner_smul_right]
  simp_rw [inner_sum, real_inner_smul_right, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [real_inner_comm θ₁ (X k.1)]; ring

/-- Self-adjointness of `empGramOp X n` with respect to the Frobenius inner product. -/
theorem inner_empGramOp_eq {t s : ℕ} (X : ℕ → Matrix (Fin t) (Fin s) ℝ) (n : ℕ)
    (θ₁ θ₂ : Matrix (Fin t) (Fin s) ℝ) :
    ⟪empGramOp X n θ₁, θ₂⟫_ℝ = ⟪θ₁, empGramOp X n θ₂⟫_ℝ := by
  rw [real_inner_comm, inner_empGramOp_eq_sum, inner_empGramOp_eq_sum]
  exact congr_arg _ (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)

/-- Quadratic form `⟪θ, empGramOp X n θ⟫_ℝ = (1 / n) * ‖predOp (prefixPredictors X n) θ‖²`. -/
theorem inner_self_empGramOp_eq {t s : ℕ} (X : ℕ → Matrix (Fin t) (Fin s) ℝ) (n : ℕ)
    (θ : Matrix (Fin t) (Fin s) ℝ) :
    ⟪θ, empGramOp X n θ⟫_ℝ = (1 / (n : ℝ)) * ‖predOp (prefixPredictors X n) θ‖ ^ 2 := by
  rw [inner_empGramOp_eq_sum, EuclideanSpace.real_norm_sq_eq]
  refine congr_arg _ (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [predOp_apply, prefixPredictors_apply, sq]

/-- Nonnegativity of the quadratic form of `empGramOp X n`. -/
theorem empGramOp_nonneg {t s : ℕ} (X : ℕ → Matrix (Fin t) (Fin s) ℝ) (n : ℕ)
    (θ : Matrix (Fin t) (Fin s) ℝ) : 0 ≤ ⟪θ, empGramOp X n θ⟫_ℝ := by
  rw [inner_self_empGramOp_eq]; positivity

/-- A continuous linear endomorphism `M : E →L[ℝ] E` is self-adjoint and positive definite. -/
def IsPosDefSelfAdjOp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (M : E →L[ℝ] E) : Prop :=
  (∀ x y : E, ⟪M x, y⟫_ℝ = ⟪x, M y⟫_ℝ) ∧ ∀ x : E, x ≠ 0 → 0 < ⟪x, M x⟫_ℝ

/-- Definitional expansion of `IsPosDefSelfAdjOp`. -/
theorem isPosDefSelfAdjOp_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (M : E →L[ℝ] E) :
    IsPosDefSelfAdjOp M =
      ((∀ x y : E, ⟪M x, y⟫_ℝ = ⟪x, M y⟫_ℝ) ∧ ∀ x : E, x ≠ 0 → 0 < ⟪x, M x⟫_ℝ) := rfl

/-- Characterization of `IsPosDefSelfAdjOp`. -/
@[simp, grind =]
theorem isPosDefSelfAdjOp_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M : E →L[ℝ] E} :
    IsPosDefSelfAdjOp M ↔
      (∀ x y : E, ⟪M x, y⟫_ℝ = ⟪x, M y⟫_ℝ) ∧ ∀ x : E, x ≠ 0 → 0 < ⟪x, M x⟫_ℝ := Iff.rfl

/-- Lower quadratic coercivity `∃ c > 0, ∀ θ, c * ‖θ‖^2 ≤ ⟪θ, M θ⟫_ℝ` for any self-adjoint
positive definite operator `M` on `Matrix (Fin t) (Fin s) ℝ`. -/
theorem exists_pos_mul_norm_sq_le_inner_of_isPosDef {t s : ℕ}
    {M : Matrix (Fin t) (Fin s) ℝ →L[ℝ] Matrix (Fin t) (Fin s) ℝ}
    (hM : IsPosDefSelfAdjOp M) :
    ∃ c : ℝ, 0 < c ∧ ∀ θ : Matrix (Fin t) (Fin s) ℝ, c * ‖θ‖ ^ 2 ≤ ⟪θ, M θ⟫_ℝ := by
  by_cases hdim : Nonempty (Fin t × Fin s)
  · rcases hdim with ⟨⟨i₀, j₀⟩⟩
    let e := tensorVecEquiv t s 1
    let f : EuclideanSpace ℝ (Fin 1 × Fin t × Fin s) → ℝ :=
      fun v ↦ ⟪(e.symm v) 0, M ((e.symm v) 0)⟫_ℝ
    have hproj : Continuous fun v : EuclideanSpace ℝ (Fin 1 × Fin t × Fin s) ↦ (e.symm v) 0 :=
      (PiLp.continuous_apply 2 _ 0).comp e.symm.continuous
    obtain ⟨v₀, hv₀S, hv₀_min⟩ :=
      (isCompact_sphere (0 : EuclideanSpace ℝ (Fin 1 × Fin t × Fin s)) 1).exists_isMinOn
        ⟨EuclideanSpace.single (0, i₀, j₀) 1, by simp⟩
        (Continuous.inner (𝕜 := ℝ) hproj (M.continuous.comp hproj)).continuousOn
    have hv₀_ne : (e.symm v₀) 0 ≠ 0 := fun hz ↦ one_ne_zero (by
      have h0 : ‖e.symm v₀‖ = 0 := by rw [PiLp.norm_eq_of_L2, Fin.sum_univ_one, hz]; simp
      rwa [e.symm.norm_map, mem_sphere_zero_iff_norm.mp hv₀S] at h0)
    refine ⟨f v₀, (isPosDefSelfAdjOp_iff.mp hM).2 _ hv₀_ne, fun θ ↦ ?_⟩
    by_cases hθ : θ = 0
    · simp [hθ]
    · have hθ_pos : 0 < ‖θ‖ := norm_pos_iff.mpr hθ
      let v : EuclideanSpace ℝ (Fin 1 × Fin t × Fin s) := e (WithLp.toLp 2 fun _ ↦ ‖θ‖⁻¹ • θ)
      have hv_norm : ‖v‖ = 1 := by
        rw [e.norm_map, PiLp.norm_eq_of_L2, Fin.sum_univ_one]
        simp [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hθ_pos.le), hθ_pos.ne']
      have hfv : f v = (‖θ‖⁻¹) ^ 2 * ⟪θ, M θ⟫_ℝ := by
        have hv0 : (e.symm v) 0 = ‖θ‖⁻¹ • θ := by simp [v]
        simp only [f, hv0, map_smul, real_inner_smul_left, real_inner_smul_right]; ring
      have hle : f v₀ ≤ (‖θ‖⁻¹) ^ 2 * ⟪θ, M θ⟫_ℝ :=
        hfv ▸ hv₀_min (mem_sphere_zero_iff_norm.mpr hv_norm)
      calc f v₀ * ‖θ‖ ^ 2 ≤ ((‖θ‖⁻¹) ^ 2 * ⟪θ, M θ⟫_ℝ) * ‖θ‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hle (sq_nonneg ‖θ‖)
        _ = ⟪θ, M θ⟫_ℝ := by field_simp [hθ_pos.ne']
  · refine ⟨1, one_pos, fun θ ↦ ?_⟩
    have hempty : IsEmpty (Fin t × Fin s) := not_nonempty_iff.mp hdim
    have hθ_eq : θ = 0 := by ext i j; exact False.elim (hempty.false (i, j))
    simp [hθ_eq]

/-- Continuous linear automorphism induced by a self-adjoint positive definite operator `M`,
providing `M⁻¹` as `(posDefEquiv hM).symm`. -/
noncomputable def posDefEquiv {t s : ℕ}
    {M : Matrix (Fin t) (Fin s) ℝ →L[ℝ] Matrix (Fin t) (Fin s) ℝ}
    (hM : IsPosDefSelfAdjOp M) :
    Matrix (Fin t) (Fin s) ℝ ≃L[ℝ] Matrix (Fin t) (Fin s) ℝ :=
  have hinj : Function.Injective M.toLinearMap := (injective_iff_map_eq_zero _).mpr fun θ hθ ↦
    by_contra fun hne ↦ by
      have hpos : 0 < ⟪θ, M θ⟫_ℝ := (isPosDefSelfAdjOp_iff.mp hM).2 θ hne
      have hMθ : M θ = 0 := hθ
      rw [hMθ, inner_zero_right] at hpos; exact lt_irrefl 0 hpos
  let e := LinearEquiv.ofBijective M.toLinearMap ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  { toLinearEquiv := e, continuous_toFun := M.continuous,
    continuous_invFun := e.symm.toLinearMap.continuous_of_finiteDimensional }

/-- Coercion of `posDefEquiv hM` to a continuous linear map is `M`. -/
@[simp] theorem coe_posDefEquiv {t s : ℕ}
    {M : Matrix (Fin t) (Fin s) ℝ →L[ℝ] Matrix (Fin t) (Fin s) ℝ} (hM : IsPosDefSelfAdjOp M) :
    (posDefEquiv hM : Matrix (Fin t) (Fin s) ℝ →L[ℝ] Matrix (Fin t) (Fin s) ℝ) = M :=
  ContinuousLinearMap.ext fun _ ↦ rfl

/-- Applying `posDefEquiv hM` to `θ` returns `M θ`. -/
@[simp, grind =] theorem posDefEquiv_apply {t s : ℕ}
    {M : Matrix (Fin t) (Fin s) ℝ →L[ℝ] Matrix (Fin t) (Fin s) ℝ} (hM : IsPosDefSelfAdjOp M)
    (θ : Matrix (Fin t) (Fin s) ℝ) : posDefEquiv hM θ = M θ := rfl

/-- Applying `(posDefEquiv hM).symm` to `M θ` returns `θ`. -/
@[simp] theorem posDefEquiv_symm_apply_self {t s : ℕ}
    {M : Matrix (Fin t) (Fin s) ℝ →L[ℝ] Matrix (Fin t) (Fin s) ℝ} (hM : IsPosDefSelfAdjOp M)
    (θ : Matrix (Fin t) (Fin s) ℝ) : (posDefEquiv hM).symm (M θ) = θ :=
  (posDefEquiv hM).symm_apply_apply θ

/-- Applying `M` to `(posDefEquiv hM).symm θ` returns `θ`. -/
@[simp] theorem apply_posDefEquiv_symm {t s : ℕ}
    {M : Matrix (Fin t) (Fin s) ℝ →L[ℝ] Matrix (Fin t) (Fin s) ℝ} (hM : IsPosDefSelfAdjOp M)
    (θ : Matrix (Fin t) (Fin s) ℝ) : M ((posDefEquiv hM).symm θ) = θ :=
  (posDefEquiv hM).apply_symm_apply θ

/-- Symmetry of `(posDefEquiv hM).symm` with respect to the Frobenius inner product. -/
theorem inner_posDefEquiv_symm_eq {t s : ℕ}
    {M : Matrix (Fin t) (Fin s) ℝ →L[ℝ] Matrix (Fin t) (Fin s) ℝ} (hM : IsPosDefSelfAdjOp M)
    (x y : Matrix (Fin t) (Fin s) ℝ) :
    ⟪(posDefEquiv hM).symm x, y⟫_ℝ = ⟪x, (posDefEquiv hM).symm y⟫_ℝ := by
  let u := (posDefEquiv hM).symm x; let v := (posDefEquiv hM).symm y
  calc ⟪u, y⟫_ℝ = ⟪u, M v⟫_ℝ := by rw [apply_posDefEquiv_symm hM y]
    _ = ⟪M u, v⟫_ℝ := ((isPosDefSelfAdjOp_iff.mp hM).1 u v).symm
    _ = ⟪x, v⟫_ℝ := by rw [apply_posDefEquiv_symm hM x]

/-- Nonnegativity of the quadratic form of `(posDefEquiv hM).symm`. -/
theorem inner_posDefEquiv_symm_nonneg {t s : ℕ}
    {M : Matrix (Fin t) (Fin s) ℝ →L[ℝ] Matrix (Fin t) (Fin s) ℝ} (hM : IsPosDefSelfAdjOp M)
    (x : Matrix (Fin t) (Fin s) ℝ) : 0 ≤ ⟪x, (posDefEquiv hM).symm x⟫_ℝ := by
  let u := (posDefEquiv hM).symm x
  change 0 ≤ ⟪x, u⟫_ℝ
  calc 0 ≤ ⟪u, M u⟫_ℝ := by by_cases hu : u = 0 <;>
        [simp [hu]; exact ((isPosDefSelfAdjOp_iff.mp hM).2 u hu).le]
    _ = ⟪M u, u⟫_ℝ := ((isPosDefSelfAdjOp_iff.mp hM).1 u u).symm
    _ = ⟪x, u⟫_ℝ := by rw [apply_posDefEquiv_symm hM x]

/-! ### 2. Assumptions 1 & 2, Score Fluctuation, and Joint Multivariate CLT -/

/-- Assumption 1 (`assu: iid`): `{ε k}` is an i.i.d. sequence of square-integrable mean-zero random
vectors in `EuclideanSpace ℝ (Fin m)` with second-moment matrix `Sigma_eps`. -/
def IsIIDNoise {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P₀ : Measure Ω)
    (ε : ℕ → Ω → EuclideanSpace ℝ (Fin m)) (Sigma_eps : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  iIndepFun ε P₀ ∧ (∀ k : ℕ, IdentDistrib (ε k) (ε 0) P₀ P₀) ∧ MemLp (ε 0) 2 P₀ ∧
    (∫ ω, ε 0 ω ∂P₀ = 0) ∧ ∀ r r' : Fin m, (∫ ω, ε 0 ω r * ε 0 ω r' ∂P₀) = Sigma_eps r r'

/-- Definitional expansion of `IsIIDNoise`. -/
theorem isIIDNoise_def {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P₀ : Measure Ω)
    (ε : ℕ → Ω → EuclideanSpace ℝ (Fin m)) (Sigma_eps : Matrix (Fin m) (Fin m) ℝ) :
    IsIIDNoise P₀ ε Sigma_eps = (iIndepFun ε P₀ ∧ (∀ k : ℕ, IdentDistrib (ε k) (ε 0) P₀ P₀) ∧
      MemLp (ε 0) 2 P₀ ∧ (∫ ω, ε 0 ω ∂P₀ = 0) ∧
      ∀ r r' : Fin m, (∫ ω, ε 0 ω r * ε 0 ω r' ∂P₀) = Sigma_eps r r') := rfl

/-- Characterization of `IsIIDNoise`. -/
@[simp, grind =] theorem isIIDNoise_iff {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P₀ : Measure Ω}
    {ε : ℕ → Ω → EuclideanSpace ℝ (Fin m)} {Sigma_eps : Matrix (Fin m) (Fin m) ℝ} :
    IsIIDNoise P₀ ε Sigma_eps ↔ iIndepFun ε P₀ ∧ (∀ k : ℕ, IdentDistrib (ε k) (ε 0) P₀ P₀) ∧
      MemLp (ε 0) 2 P₀ ∧ (∫ ω, ε 0 ω ∂P₀ = 0) ∧
      ∀ r r' : Fin m, (∫ ω, ε 0 ω r * ε 0 ω r' ∂P₀) = Sigma_eps r r' := Iff.rfl

/-- Under `IsIIDNoise`, `Sigma_eps` is symmetric positive semidefinite. -/
theorem posSemidef_of_isIIDNoise {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P₀ : Measure Ω}
    {ε : ℕ → Ω → EuclideanSpace ℝ (Fin m)} {Sigma_eps : Matrix (Fin m) (Fin m) ℝ}
    (hε : IsIIDNoise P₀ ε Sigma_eps) : Sigma_eps.PosSemidef := by
  have hP₀ : IsProbabilityMeasure P₀ := hε.1.isProbabilityMeasure
  have hpsd := posSemidef_covMatrix_map hε.2.2.1
  have hcoord_zero (r : Fin m) : ∫ ω, ε 0 ω r ∂P₀ = 0 := by
    have hev := (EuclideanSpace.proj (𝕜 := ℝ) r).integral_comp_comm
      (hε.2.2.1.integrable one_le_two)
    change ∫ ω, (EuclideanSpace.proj (𝕜 := ℝ) r) (ε 0 ω) ∂P₀ = 0
    rw [hev, hε.2.2.2.1, map_zero]
  have heq : TauCeti.covMatrix (P₀.map (ε 0)) = Sigma_eps := by
    ext r r'
    rw [covMatrix_map_apply hε.2.2.1 r r', covariance, hcoord_zero r, hcoord_zero r']
    simp only [sub_zero, hε.2.2.2.2 r r']
  rwa [heq] at hpsd

/-- Assumption 2 (`assu: regularity`): `M` is self-adjoint positive definite and `empGramOp X n → M`
as `n → ∞`. -/
def IsDesignRegular {t s : ℕ} (X : ℕ → Matrix (Fin t) (Fin s) ℝ)
    (M : Matrix (Fin t) (Fin s) ℝ →L[ℝ] Matrix (Fin t) (Fin s) ℝ) : Prop :=
  IsPosDefSelfAdjOp M ∧ Tendsto (fun n : ℕ ↦ empGramOp X n) atTop (𝓝 M)

/-- Definitional expansion of `IsDesignRegular`. -/
theorem isDesignRegular_def {t s : ℕ} (X : ℕ → Matrix (Fin t) (Fin s) ℝ)
    (M : Matrix (Fin t) (Fin s) ℝ →L[ℝ] Matrix (Fin t) (Fin s) ℝ) :
    IsDesignRegular X M =
      (IsPosDefSelfAdjOp M ∧ Tendsto (fun n : ℕ ↦ empGramOp X n) atTop (𝓝 M)) := rfl

/-- Characterization of `IsDesignRegular`. -/
@[simp, grind =] theorem isDesignRegular_iff {t s : ℕ} {X : ℕ → Matrix (Fin t) (Fin s) ℝ}
    {M : Matrix (Fin t) (Fin s) ℝ →L[ℝ] Matrix (Fin t) (Fin s) ℝ} :
    IsDesignRegular X M ↔
      IsPosDefSelfAdjOp M ∧ Tendsto (fun n : ℕ ↦ empGramOp X n) atTop (𝓝 M) := Iff.rfl

private lemma inner_single_one_left {t s : ℕ} (i : Fin t) (j : Fin s)
    (A : Matrix (Fin t) (Fin s) ℝ) : ⟪Matrix.single i j (1 : ℝ), A⟫_ℝ = A i j := by
  classical
  rw [Matrix.frobenius_real_inner_eq_sum_mul, Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp [Matrix.single_apply_same]
    · intro j' _ hj'; simp [Matrix.single_apply_of_col_ne i i hj'.symm]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · intro i' _ hi'
    exact Finset.sum_eq_zero fun j' _ ↦ by simp [Matrix.single_apply_of_row_ne hi'.symm j j']
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma matrix_eq_sum_smul_single {t s : ℕ} (A : Matrix (Fin t) (Fin s) ℝ) :
    A = ∑ p : Fin t × Fin s, A p.1 p.2 • Matrix.single p.1 p.2 (1 : ℝ) := by
  classical
  ext i j; simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (i, j)]
  · simp
  · intro p _ hp
    simp [Matrix.single_apply_of_ne p.1 p.2 (1 : ℝ) i j fun ⟨h1, h2⟩ ↦ hp (Prod.ext h1 h2)]
  · intro hmem; exact absurd (Finset.mem_univ (i, j)) hmem

/-- Basiswise Frobenius discrepancy `∑_{(i,j)} ‖ℳ_n(E_{ij}) - M(E_{ij})‖`. -/
noncomputable def empGramOpDiff {t s : ℕ} (X : ℕ → Matrix (Fin t) (Fin s) ℝ)
    (M : Matrix (Fin t) (Fin s) ℝ →L[ℝ] Matrix (Fin t) (Fin s) ℝ) (n : ℕ) : ℝ :=
  ∑ p : Fin t × Fin s, ‖empGramOp X n (Matrix.single p.1 p.2 1) - M (Matrix.single p.1 p.2 1)‖

/-- Definitional expansion of `empGramOpDiff`. -/
theorem empGramOpDiff_def {t s : ℕ} (X : ℕ → Matrix (Fin t) (Fin s) ℝ)
    (M : Matrix (Fin t) (Fin s) ℝ →L[ℝ] Matrix (Fin t) (Fin s) ℝ) (n : ℕ) :
    empGramOpDiff X M n = ∑ p : Fin t × Fin s,
      ‖empGramOp X n (Matrix.single p.1 p.2 1) - M (Matrix.single p.1 p.2 1)‖ := rfl

/-- Under `IsDesignRegular X M`, `empGramOpDiff X M n → 0` as `n → ∞`. -/
theorem tendsto_empGramOpDiff_zero {t s : ℕ} {X : ℕ → Matrix (Fin t) (Fin s) ℝ}
    {M : Matrix (Fin t) (Fin s) ℝ →L[ℝ] Matrix (Fin t) (Fin s) ℝ}
    (hX : IsDesignRegular X M) : Tendsto (empGramOpDiff X M) atTop (𝓝 0) := by
  have hsum : Tendsto (empGramOpDiff X M) atTop
      (𝓝 (∑ p : Fin t × Fin s, ‖M (Matrix.single p.1 p.2 1) - M (Matrix.single p.1 p.2 1)‖)) :=
    tendsto_finsetSum Finset.univ fun p _ ↦
      (((continuous_eval_const (Matrix.single p.1 p.2 (1 : ℝ))).sub
        continuous_const).norm.tendsto M).comp hX.2
  simpa only [sub_self, norm_zero, Finset.sum_const_zero] using hsum

/-- Quadratic operator-error bound via `empGramOpDiff`. -/
theorem abs_inner_empGramOp_sub_le {t s : ℕ} (X : ℕ → Matrix (Fin t) (Fin s) ℝ)
    (M : Matrix (Fin t) (Fin s) ℝ →L[ℝ] Matrix (Fin t) (Fin s) ℝ) (n : ℕ)
    (θ₁ θ₂ : Matrix (Fin t) (Fin s) ℝ) :
    |⟪θ₁, empGramOp X n θ₂ - M θ₂⟫_ℝ| ≤ empGramOpDiff X M n * ‖θ₁‖ * ‖θ₂‖ := by
  have hdecomp : empGramOp X n θ₂ - M θ₂ = ∑ p : Fin t × Fin s,
      θ₂ p.1 p.2 • (empGramOp X n (Matrix.single p.1 p.2 1) - M (Matrix.single p.1 p.2 1)) := by
    conv_lhs => rw [matrix_eq_sum_smul_single θ₂]
    simp_rw [map_sum, map_smul, ← Finset.sum_sub_distrib, smul_sub]
  have hnorm : ‖empGramOp X n θ₂ - M θ₂‖ ≤ empGramOpDiff X M n * ‖θ₂‖ := by
    rw [hdecomp]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun p _ ↦ ?_).trans_eq
      (by rw [← Finset.mul_sum, mul_comm]; rfl))
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (Matrix.norm_apply_le_frobenius_norm θ₂ p.1 p.2)
      (norm_nonneg _)
  calc |⟪θ₁, empGramOp X n θ₂ - M θ₂⟫_ℝ| ≤ ‖θ₁‖ * ‖empGramOp X n θ₂ - M θ₂‖ :=
        abs_real_inner_le_norm _ _
    _ ≤ ‖θ₁‖ * (empGramOpDiff X M n * ‖θ₂‖) := mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)
    _ = empGramOpDiff X M n * ‖θ₁‖ * ‖θ₂‖ := by ring

/-- Under `IsDesignRegular`, `predOp (prefixPredictors X n)` is injective for large `n`. -/
theorem eventually_injective_predOp_of_isDesignRegular {t s : ℕ}
    {X : ℕ → Matrix (Fin t) (Fin s) ℝ}
    {M : Matrix (Fin t) (Fin s) ℝ →L[ℝ] Matrix (Fin t) (Fin s) ℝ}
    (hX : IsDesignRegular X M) :
    ∀ᶠ n : ℕ in atTop, Function.Injective (predOp (prefixPredictors X n)) := by
  obtain ⟨c, hc_pos, hbound⟩ := exists_pos_mul_norm_sq_le_inner_of_isPosDef hX.1
  have hsmall := (tendsto_order.mp (tendsto_empGramOpDiff_zero hX)).2 (c / 2) (half_pos hc_pos)
  filter_upwards [hsmall, eventually_ge_atTop 1] with n hn hn1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  refine injective_predOp_of_coercive (prefixPredictors X n) ⟨(n : ℝ) * (c / 2), by positivity,
    fun θ ↦ ?_⟩
  have hdiff : |⟪θ, empGramOp X n θ - M θ⟫_ℝ| ≤ (c / 2) * ‖θ‖ ^ 2 :=
    (abs_inner_empGramOp_sub_le X M n θ θ).trans (by
      rw [mul_assoc, ← sq]; exact mul_le_mul_of_nonneg_right hn.le (sq_nonneg _))
  have hMnθ : (c / 2) * ‖θ‖ ^ 2 ≤ ⟪θ, empGramOp X n θ⟫_ℝ := by
    have hsub : ⟪θ, M θ⟫_ℝ - ⟪θ, empGramOp X n θ⟫_ℝ ≤ |⟪θ, empGramOp X n θ - M θ⟫_ℝ| := by
      rw [← inner_sub_right, ← neg_sub (empGramOp X n θ) (M θ), inner_neg_right]; exact neg_le_abs _
    linarith [hbound θ]
  rw [inner_self_empGramOp_eq] at hMnθ
  have hmul := mul_le_mul_of_nonneg_left hMnθ hn_pos.le
  calc (n : ℝ) * (c / 2) * ‖θ‖ ^ 2 = (n : ℝ) * ((c / 2) * ‖θ‖ ^ 2) := by ring
    _ ≤ (n : ℝ) * ((1 / (n : ℝ)) * ‖predOp (prefixPredictors X n) θ‖ ^ 2) := hmul
    _ = ‖predOp (prefixPredictors X n) θ‖ ^ 2 := by field_simp [hn_pos.ne']

/-- Synthetic multi-task response vectors `y_n^{(r)} = [⟪X_k, Θ^{(r)}⟫ + ε_k^{(r)}]_{k < n}`. -/
noncomputable def synthResponses {t s m : ℕ} {Ω : Type*} (X : ℕ → Matrix (Fin t) (Fin s) ℝ)
    (Θ : MultiTensor t s m) (ε : ℕ → Ω → EuclideanSpace ℝ (Fin m)) (n : ℕ) (ω : Ω) :
    Fin m → EuclideanSpace ℝ (Fin n) :=
  fun r ↦ WithLp.toLp 2 (fun k : Fin n ↦ ⟪X k.1, Θ r⟫_ℝ + ε k.1 ω r)

/-- Definitional expansion of `synthResponses`. -/
theorem synthResponses_def {t s m : ℕ} {Ω : Type*} (X : ℕ → Matrix (Fin t) (Fin s) ℝ)
    (Θ : MultiTensor t s m) (ε : ℕ → Ω → EuclideanSpace ℝ (Fin m)) (n : ℕ) (ω : Ω) :
    synthResponses X Θ ε n ω =
      fun r ↦ WithLp.toLp 2 (fun k : Fin n ↦ ⟪X k.1, Θ r⟫_ℝ + ε k.1 ω r) := rfl

/-- Entrywise evaluation of `synthResponses`. -/
@[simp, grind =] theorem synthResponses_apply {t s m : ℕ} {Ω : Type*}
    (X : ℕ → Matrix (Fin t) (Fin s) ℝ) (Θ : MultiTensor t s m)
    (ε : ℕ → Ω → EuclideanSpace ℝ (Fin m)) (n : ℕ) (ω : Ω) (r : Fin m) (k : Fin n) :
    synthResponses X Θ ε n ω r k = ⟪X k.1, Θ r⟫_ℝ + ε k.1 ω r := rfl

/-- Almost-everywhere measurability of `synthResponses`. -/
theorem aemeasurable_synthResponses {t s m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P₀ : Measure Ω} (X : ℕ → Matrix (Fin t) (Fin s) ℝ) (Θ : MultiTensor t s m)
    {ε : ℕ → Ω → EuclideanSpace ℝ (Fin m)} (hε : ∀ k, AEMeasurable (ε k) P₀) (n : ℕ) :
    AEMeasurable (fun ω ↦ synthResponses X Θ ε n ω) P₀ :=
  aemeasurable_pi_iff.mpr fun r ↦ (WithLp.measurable_toLp 2 (Fin n → ℝ)).comp_aemeasurable
    (aemeasurable_pi_iff.mpr fun k ↦ AEMeasurable.const_add
      ((EuclideanSpace.proj (𝕜 := ℝ) r).measurable.comp_aemeasurable (hε k.1)) _)

/-- Normalized score fluctuation tensor `Ξ_n^{(r)} = (√n)⁻¹ • ∑_{k < n} ε_k^{(r)} • X_k`. -/
noncomputable def scoreFluctuation {t s m : ℕ} {Ω : Type*}
    (X : ℕ → Matrix (Fin t) (Fin s) ℝ) (ε : ℕ → Ω → EuclideanSpace ℝ (Fin m))
    (n : ℕ) (ω : Ω) : MultiTensor t s m :=
  WithLp.toLp 2 (fun r : Fin m ↦ (√(n : ℝ))⁻¹ • ∑ k : Fin n, ε k.1 ω r • X k.1)

/-- Definitional expansion of `scoreFluctuation`. -/
theorem scoreFluctuation_def {t s m : ℕ} {Ω : Type*}
    (X : ℕ → Matrix (Fin t) (Fin s) ℝ) (ε : ℕ → Ω → EuclideanSpace ℝ (Fin m))
    (n : ℕ) (ω : Ω) :
    scoreFluctuation X ε n ω =
      WithLp.toLp 2 (fun r : Fin m ↦ (√(n : ℝ))⁻¹ • ∑ k : Fin n, ε k.1 ω r • X k.1) := rfl

/-- Slice evaluation of `scoreFluctuation`. -/
@[simp, grind =] theorem scoreFluctuation_apply {t s m : ℕ} {Ω : Type*}
    (X : ℕ → Matrix (Fin t) (Fin s) ℝ) (ε : ℕ → Ω → EuclideanSpace ℝ (Fin m))
    (n : ℕ) (ω : Ω) (r : Fin m) :
    scoreFluctuation X ε n ω r = (√(n : ℝ))⁻¹ • ∑ k : Fin n, ε k.1 ω r • X k.1 := rfl

/-- Matrix representation of `M` on `Matrix (Fin t) (Fin s) ℝ` in the standard basis. -/
noncomputable def designGramMatrix {t s : ℕ}
    (M : Matrix (Fin t) (Fin s) ℝ →L[ℝ] Matrix (Fin t) (Fin s) ℝ) :
    Matrix (Fin t × Fin s) (Fin t × Fin s) ℝ :=
  Matrix.of fun p q ↦ ⟪Matrix.single p.1 p.2 1, M (Matrix.single q.1 q.2 1)⟫_ℝ

/-- Definitional expansion of `designGramMatrix`. -/
theorem designGramMatrix_def {t s : ℕ}
    (M : Matrix (Fin t) (Fin s) ℝ →L[ℝ] Matrix (Fin t) (Fin s) ℝ) :
    designGramMatrix M =
      Matrix.of fun p q ↦ ⟪Matrix.single p.1 p.2 1, M (Matrix.single q.1 q.2 1)⟫_ℝ := rfl

/-- Entrywise evaluation of `designGramMatrix`. -/
@[simp, grind =] theorem designGramMatrix_apply {t s : ℕ}
    (M : Matrix (Fin t) (Fin s) ℝ →L[ℝ] Matrix (Fin t) (Fin s) ℝ) (p q : Fin t × Fin s) :
    designGramMatrix M p q = ⟪Matrix.single p.1 p.2 1, M (Matrix.single q.1 q.2 1)⟫_ℝ := rfl

private lemma posSemidef_designGramMatrix {t s : ℕ}
    {M : Matrix (Fin t) (Fin s) ℝ →L[ℝ] Matrix (Fin t) (Fin s) ℝ}
    (hM : IsPosDefSelfAdjOp M) : (designGramMatrix M).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨(by ext p q; simp only [Matrix.conjTranspose_apply, star_trivial, designGramMatrix_apply]
              exact (real_inner_comm _ _).trans ((isPosDefSelfAdjOp_iff.mp hM).1 _ _)), fun x ↦ ?_⟩
  let θ : Matrix (Fin t) (Fin s) ℝ := ∑ p : Fin t × Fin s, x p • Matrix.single p.1 p.2 1
  have hquad : star x ⬝ᵥ (designGramMatrix M).mulVec x = ⟪θ, M θ⟫_ℝ := by
    simp only [θ, map_sum, map_smul, inner_sum, sum_inner, real_inner_smul_left,
      real_inner_smul_right, dotProduct, Matrix.mulVec, star_trivial, designGramMatrix_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ ↦ by ring
  rw [hquad]; by_cases hθ : θ = 0 <;> [simp [hθ]; exact ((isPosDefSelfAdjOp_iff.mp hM).2 θ hθ).le]

open scoped Kronecker in
/-- Limiting Gaussian covariance matrix `Σ_ε ⊗ₖ M_mat` matching `\label{eq: cov}`. -/
noncomputable def limitCovMatrix {t s m : ℕ} (Sigma_eps : Matrix (Fin m) (Fin m) ℝ)
    (M : Matrix (Fin t) (Fin s) ℝ →L[ℝ] Matrix (Fin t) (Fin s) ℝ) :
    Matrix (Fin m × Fin t × Fin s) (Fin m × Fin t × Fin s) ℝ :=
  Sigma_eps ⊗ₖ designGramMatrix M

open scoped Kronecker in
/-- Definitional expansion of `limitCovMatrix`. -/
theorem limitCovMatrix_def {t s m : ℕ} (Sigma_eps : Matrix (Fin m) (Fin m) ℝ)
    (M : Matrix (Fin t) (Fin s) ℝ →L[ℝ] Matrix (Fin t) (Fin s) ℝ) :
    limitCovMatrix Sigma_eps M = Sigma_eps ⊗ₖ designGramMatrix M := rfl

/-- Entrywise evaluation of `limitCovMatrix` matching `\label{eq: cov}`. -/
@[simp, grind =] theorem limitCovMatrix_apply {t s m : ℕ} (Sigma_eps : Matrix (Fin m) (Fin m) ℝ)
    (M : Matrix (Fin t) (Fin s) ℝ →L[ℝ] Matrix (Fin t) (Fin s) ℝ)
    (r r' : Fin m) (i i' : Fin t) (j j' : Fin s) :
    limitCovMatrix Sigma_eps M (r, i, j) (r', i', j') =
      Sigma_eps r r' * ⟪Matrix.single i j 1, M (Matrix.single i' j' 1)⟫_ℝ := rfl

/-- Positive semidefiniteness of `limitCovMatrix Sigma_eps M`. -/
theorem posSemidef_limitCovMatrix {t s m : ℕ} {Sigma_eps : Matrix (Fin m) (Fin m) ℝ}
    {M : Matrix (Fin t) (Fin s) ℝ →L[ℝ] Matrix (Fin t) (Fin s) ℝ}
    (hSigma : Sigma_eps.PosSemidef) (hM : IsPosDefSelfAdjOp M) :
    (limitCovMatrix Sigma_eps M).PosSemidef :=
  hSigma.kronecker (posSemidef_designGramMatrix hM)

private lemma trace_empGramOp_eq_avg_norm_sq {t s : ℕ} (X : ℕ → Matrix (Fin t) (Fin s) ℝ)
    {n : ℕ} (_ : 1 ≤ n) :
    (∑ i : Fin t, ∑ j : Fin s,
        ⟪Matrix.single i j (1 : ℝ), empGramOp X n (Matrix.single i j 1)⟫_ℝ) =
      (1 / (n : ℝ)) * ∑ k ∈ Finset.range n, ‖X k‖ ^ 2 := by
  rw [← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
  simp_rw [inner_empGramOp_eq_sum, Finset.mul_sum, ← sq]
  rw [Finset.sum_comm]
  calc ∑ x : Fin s, ∑ y : Fin t, ∑ k : Fin n, 1 / (n : ℝ) * ⟪X k.1, Matrix.single y x 1⟫_ℝ ^ 2
      = ∑ x : Fin s, ∑ k : Fin n, ∑ y : Fin t,
          1 / (n : ℝ) * ⟪X k.1, Matrix.single y x 1⟫_ℝ ^ 2 :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ k : Fin n, ∑ x : Fin s, ∑ y : Fin t,
          1 / (n : ℝ) * ⟪X k.1, Matrix.single y x 1⟫_ℝ ^ 2 := Finset.sum_comm
    _ = ∑ k : Fin n, 1 / (n : ℝ) * ‖X k.1‖ ^ 2 := Finset.sum_congr rfl fun k _ ↦ by
        simp_rw [← Finset.mul_sum]; congr 1
        rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul, Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
          rw [real_inner_comm, inner_single_one_left, sq]

private lemma tendsto_norm_sq_div_succ_zero_of_isDesignRegular {t s : ℕ}
    {X : ℕ → Matrix (Fin t) (Fin s) ℝ}
    {M : Matrix (Fin t) (Fin s) ℝ →L[ℝ] Matrix (Fin t) (Fin s) ℝ}
    (hX : IsDesignRegular X M) :
    Tendsto (fun n : ℕ ↦ ‖X n‖ ^ 2 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
  let T : ℕ → ℝ := fun n ↦ ∑ i : Fin t, ∑ j : Fin s,
    ⟪Matrix.single i j (1 : ℝ), empGramOp X n (Matrix.single i j 1)⟫_ℝ
  have hT : Tendsto T atTop (𝓝 (∑ i : Fin t, ∑ j : Fin s,
      ⟪Matrix.single i j (1 : ℝ), M (Matrix.single i j 1)⟫_ℝ)) :=
    tendsto_finsetSum Finset.univ fun i _ ↦ tendsto_finsetSum Finset.univ fun j _ ↦
      ((continuous_const.inner (continuous_eval_const (Matrix.single i j (1 : ℝ)))).tendsto
        M).comp hX.2
  have hdiv : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
    have h1 : (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) = fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 1) := by
      ext n; have : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      field_simp [this.ne']; ring
    rw [h1]; simpa only [sub_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
  have hdiff : Tendsto (fun n : ℕ ↦ T (n + 1) - ((n : ℝ) / ((n : ℝ) + 1)) * T n) atTop (𝓝 0) := by
    simpa only [Function.comp_def, one_mul, sub_self] using
      (hT.comp (tendsto_add_atTop_nat 1)).sub (hdiv.mul hT)
  refine hdiff.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hT1 : T (n + 1) = (1 / ((n : ℝ) + 1)) * ∑ k ∈ Finset.range (n + 1), ‖X k‖ ^ 2 := by
    simpa only [T, Nat.cast_add, Nat.cast_one] using
      trace_empGramOp_eq_avg_norm_sq X (n := n + 1) (by omega)
  rw [hT1, show T n = (1 / (n : ℝ)) * ∑ k ∈ Finset.range n, ‖X k‖ ^ 2 from
    trace_empGramOp_eq_avg_norm_sq X hn, Finset.sum_range_succ]
  field_simp [hnpos.ne', hn1pos.ne']; ring

private lemma eventually_forall_norm_sq_div_le_of_isDesignRegular {t s : ℕ}
    {X : ℕ → Matrix (Fin t) (Fin s) ℝ}
    {M : Matrix (Fin t) (Fin s) ℝ →L[ℝ] Matrix (Fin t) (Fin s) ℝ}
    (hX : IsDesignRegular X M) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ k < n, ‖X k‖ ^ 2 / (n : ℝ) ≤ η := by
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    ((tendsto_norm_sq_div_succ_zero_of_isDesignRegular hX).eventually (Metric.ball_mem_nhds 0 hη))
  let B : ℝ := ∑ k ∈ Finset.range K, ‖X k‖ ^ 2
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    ((tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).eventually
      (Metric.ball_mem_nhds (0 : ℝ) hη))
  refine eventually_atTop.mpr ⟨max K (max N₁ 1), fun n hn k hk ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n :=
    Nat.cast_pos.mpr ((le_max_right N₁ 1).trans ((le_max_right K _).trans hn))
  by_cases hkK : k < K
  · have hBN : B / (n : ℝ) < η := by
      have hb : |B / (n : ℝ) - 0| < η := by
        simpa only [Metric.mem_ball, Real.dist_eq] using
          hN₁ n ((le_max_left N₁ 1).trans ((le_max_right K _).trans hn))
      rwa [sub_zero, abs_of_nonneg (div_nonneg hB_nn hn_pos.le)] at hb
    exact (div_le_div_of_nonneg_right (Finset.single_le_sum (f := fun j ↦ ‖X j‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_range.mpr hkK)) hn_pos.le).trans hBN.le
  · have hk_lt : ‖X k‖ ^ 2 / ((k : ℝ) + 1) < η := by
      simpa only [Metric.mem_ball, Real.dist_eq, sub_zero,
        abs_of_nonneg (div_nonneg (sq_nonneg _) (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1))] using
        hK k (Nat.le_of_not_lt hkK)
    exact (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity : (0 : ℝ) < (k : ℝ) + 1)
      (by exact_mod_cast Nat.succ_le_of_lt hk)).trans hk_lt.le

private lemma vec_summand_norm_sq {t s m : ℕ} {Ω : Type*}
    (X : ℕ → Matrix (Fin t) (Fin s) ℝ) (ε : ℕ → Ω → EuclideanSpace ℝ (Fin m))
    {n : ℕ} (hn : 1 ≤ n) (k : ℕ) (ω : Ω) :
    ‖(√(n : ℝ))⁻¹ • tensorVecEquiv t s m
        (WithLp.toLp 2 (fun r : Fin m ↦ ε k ω r • X k))‖ ^ 2 =
      (‖X k‖ ^ 2 / (n : ℝ)) * ‖ε k ω‖ ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow,
    inv_pow, Real.sq_sqrt hn_pos.le, (tensorVecEquiv t s m).norm_map, PiLp.norm_sq_eq_of_L2,
    EuclideanSpace.real_norm_sq_eq]
  simp_rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← Finset.sum_mul]; ring

private lemma tendsto_tail_norm_sq_zero {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P₀ : Measure Ω}
    {ε : ℕ → Ω → EuclideanSpace ℝ (Fin m)} (hLp : MemLp (ε 0) 2 P₀) :
    Tendsto (fun R : ℕ ↦ ∫ z in {z : EuclideanSpace ℝ (Fin m) | (R : ℝ) < ‖z‖},
      ‖z‖ ^ 2 ∂(P₀.map (ε 0))) atTop (𝓝 0) := by
  let μ₀ := P₀.map (ε 0)
  have hsq_μ₀ : Integrable (fun z : EuclideanSpace ℝ (Fin m) ↦ ‖z‖ ^ 2) μ₀ :=
    (integrable_map_measure (by fun_prop) hLp.aemeasurable).mpr hLp.norm.integrable_sq
  have hmeas_R (R : ℕ) : MeasurableSet {z : EuclideanSpace ℝ (Fin m) | (R : ℝ) < ‖z‖} :=
    (isOpen_lt continuous_const continuous_norm).measurableSet
  have hrew : (fun R : ℕ ↦ ∫ z in {z : EuclideanSpace ℝ (Fin m) | (R : ℝ) < ‖z‖}, ‖z‖ ^ 2 ∂μ₀) =
      fun R : ℕ ↦ ∫ z, {z : EuclideanSpace ℝ (Fin m) | (R : ℝ) < ‖z‖}.indicator
        (fun y ↦ ‖y‖ ^ 2) z ∂μ₀ := funext fun R ↦ (integral_indicator (hmeas_R R)).symm
  rw [hrew]
  have ht := tendsto_integral_of_dominated_convergence (fun z : EuclideanSpace ℝ (Fin m) ↦ ‖z‖ ^ 2)
    (fun R ↦ ((continuous_pow 2).comp continuous_norm).aestronglyMeasurable.indicator (hmeas_R R))
    hsq_μ₀ (fun R ↦ .of_forall fun z ↦ by
      by_cases hz : (R : ℝ) < ‖z‖ <;>
        [rw [Set.indicator_of_mem (s := {y : EuclideanSpace ℝ (Fin m) | (R : ℝ) < ‖y‖}) hz];
         rw [Set.indicator_of_notMem (s := {y : EuclideanSpace ℝ (Fin m) | (R : ℝ) < ‖y‖}) hz,
          norm_zero]]
      · dsimp only [Function.comp_def]; rw [Real.norm_of_nonneg (sq_nonneg _)]
      · exact sq_nonneg _)
    (.of_forall fun z ↦ (tendsto_const_nhds (x := (0 : ℝ))).congr' <| by
      filter_upwards [eventually_gt_atTop ⌊‖z‖⌋₊] with R hR
      have hnot : ¬ (R : ℝ) < ‖z‖ := not_lt.mpr <|
        (Nat.lt_floor_add_one ‖z‖).le.trans (by exact_mod_cast Nat.succ_le_of_lt hR)
      exact (Set.indicator_of_notMem (s := {y : EuclideanSpace ℝ (Fin m) | (R : ℝ) < ‖y‖})
        (f := fun y ↦ ‖y‖ ^ 2) hnot).symm)
  rwa [integral_zero] at ht

/-- Joint multivariate Gaussian central limit theorem for the vectorized score fluctuation
`tensorVecEquiv t s m (scoreFluctuation X ε n ω)` under Assumptions 1 and 2 (`eq: cov`). -/
theorem tendstoInDistribution_scoreFluctuation {t s m : ℕ} {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P₀ : Measure Ω} [IsProbabilityMeasure P₀]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℕ → Matrix (Fin t) (Fin s) ℝ} {ε : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
    {Sigma_eps : Matrix (Fin m) (Fin m) ℝ}
    {M : Matrix (Fin t) (Fin s) ℝ →L[ℝ] Matrix (Fin t) (Fin s) ℝ}
    {Ξ : Ω' → EuclideanSpace ℝ (Fin m × Fin t × Fin s)}
    (hε : IsIIDNoise P₀ ε Sigma_eps) (hX : IsDesignRegular X M)
    (hΞ : HasLaw Ξ (multivariateGaussian 0 (limitCovMatrix Sigma_eps M)) P') :
    TendstoInDistribution (fun n ω ↦ tensorVecEquiv t s m (scoreFluctuation X ε n ω))
      atTop Ξ (fun _ ↦ P₀) P' := by
  let Y : ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin m × Fin t × Fin s) := fun n k ω ↦
    (√(n : ℝ))⁻¹ • tensorVecEquiv t s m (WithLp.toLp 2 (fun r : Fin m ↦ ε k ω r • X k))
  let T_lin (n k : ℕ) : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m × Fin t × Fin s) :=
    ({ toFun := fun u ↦ (√(n : ℝ))⁻¹ • tensorVecEquiv t s m (WithLp.toLp 2 fun r ↦ u r • X k)
       map_add' := fun u₁ u₂ ↦ by ext ⟨r, i, j⟩; simp [add_smul, PiLp.add_apply]; ring
       map_smul' := fun c u ↦ by ext ⟨r, i, j⟩; simp; ring } :
      EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m × Fin t × Fin s)).toContinuousLinearMap
  have hε_mem (k : ℕ) : MemLp (ε k) 2 P₀ := (hε.2.1 k).memLp_iff.mpr hε.2.2.1
  have hLp : ∀ n, ∀ k < n, MemLp (Y n k) 2 P₀ := fun n k _ ↦ (T_lin n k).comp_memLp' (hε_mem k)
  have hindep : ∀ n, iIndepFun ((Finset.range n).restrict (Y n)) P₀ := fun n ↦
    (hε.1.restrict (Finset.range n)).comp (fun k u ↦ T_lin n k.1 u)
      fun k ↦ (T_lin n k.1).continuous.measurable
  have hmean : ∀ n, ∀ k < n, ∫ ω, Y n k ω ∂P₀ = 0 := fun n k _ ↦ by
    change ∫ ω, T_lin n k (ε k ω) ∂P₀ = 0
    rw [(T_lin n k).integral_comp_comm ((hε_mem k).integrable one_le_two),
      (hε.2.1 k).integral_eq, hε.2.2.2.1, map_zero]
  have hcov : ∀ a b : Fin m × Fin t × Fin s,
      Tendsto (fun n ↦ ∑ k ∈ Finset.range n, ∫ ω, Y n k ω a * Y n k ω b ∂P₀)
        atTop (𝓝 (limitCovMatrix Sigma_eps M a b)) := by
    rintro ⟨r, i, j⟩ ⟨r', i', j'⟩
    have heval : Tendsto (fun n ↦ Sigma_eps r r' *
        ⟪Matrix.single i j (1 : ℝ), empGramOp X n (Matrix.single i' j' 1)⟫_ℝ) atTop
        (𝓝 (limitCovMatrix Sigma_eps M (r, i, j) (r', i', j'))) :=
      (((continuous_const.mul (continuous_const.inner
        (continuous_eval_const (Matrix.single i' j' (1 : ℝ))))).tendsto M).comp hX.2)
    refine heval.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hterm (k : ℕ) : (∫ ω, Y n k ω (r, i, j) * Y n k ω (r', i', j') ∂P₀) =
        (1 / (n : ℝ)) * (X k i j * X k i' j') * Sigma_eps r r' := by
      have hpt (ω : Ω) : Y n k ω (r, i, j) * Y n k ω (r', i', j') =
          ((1 / (n : ℝ)) * (X k i j * X k i' j')) * (ε k ω r * ε k ω r') := by
        simp only [Y, PiLp.smul_apply, smul_eq_mul, tensorVecEquiv_apply, Matrix.smul_apply]
        have hsq : (√(n : ℝ))⁻¹ * (√(n : ℝ))⁻¹ = 1 / (n : ℝ) := by
          rw [← sq, inv_pow, Real.sq_sqrt hnpos.le, one_div]
        calc (√(n : ℝ))⁻¹ * (ε k ω r * X k i j) * ((√(n : ℝ))⁻¹ * (ε k ω r' * X k i' j'))
            = ((√(n : ℝ))⁻¹ * (√(n : ℝ))⁻¹) * (X k i j * X k i' j') * (ε k ω r * ε k ω r') := by
              ring
          _ = 1 / (n : ℝ) * (X k i j * X k i' j') * (ε k ω r * ε k ω r') := by rw [hsq]
      simp_rw [hpt, integral_const_mul]
      have hid := ((hε.2.1 k).comp (u := fun z : EuclideanSpace ℝ (Fin m) ↦ z r * z r')
        (by fun_prop)).integral_eq
      dsimp only [Function.comp_def] at hid; rw [hid, hε.2.2.2.2 r r']
    rw [Finset.sum_congr rfl fun k _ ↦ hterm k, inner_empGramOp_eq_sum]
    have h1 (k : Fin n) : ⟪X k.1, Matrix.single i j (1 : ℝ)⟫_ℝ = X k.1 i j := by
      rw [real_inner_comm, inner_single_one_left]
    have h2 (k : Fin n) : ⟪X k.1, Matrix.single i' j' (1 : ℝ)⟫_ℝ = X k.1 i' j' := by
      rw [real_inner_comm, inner_single_one_left]
    simp_rw [h1, h2, ← Fin.sum_univ_eq_sum_range, ← Finset.sum_mul, ← Finset.mul_sum]; ring
  have hlind : ∀ ε₀ : ℝ, 0 < ε₀ →
      Tendsto (fun n ↦ ∑ k ∈ Finset.range n,
        ∫ ω in {ω | ε₀ < ‖Y n k ω‖}, ‖Y n k ω‖ ^ 2 ∂P₀) atTop (𝓝 0) := by
    intro ε₀ hε₀; rw [Metric.tendsto_nhds]; intro η hη
    let T : ℕ → ℝ := fun n ↦ ∑ i : Fin t, ∑ j : Fin s,
      ⟪Matrix.single i j (1 : ℝ), empGramOp X n (Matrix.single i j 1)⟫_ℝ
    let T_inf : ℝ := ∑ i : Fin t, ∑ j : Fin s,
      ⟪Matrix.single i j (1 : ℝ), M (Matrix.single i j 1)⟫_ℝ
    have hT : Tendsto T atTop (𝓝 T_inf) := tendsto_finsetSum Finset.univ fun i _ ↦
      tendsto_finsetSum Finset.univ fun j _ ↦ ((continuous_const.inner
        (continuous_eval_const (Matrix.single i j (1 : ℝ)))).tendsto M).comp hX.2
    have hT_inf_nn : 0 ≤ T_inf := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by
      by_cases hs : Matrix.single i j (1 : ℝ) = 0 <;>
        [simp [hs]; exact ((isPosDefSelfAdjOp_iff.mp hX.1).2 _ hs).le]
    have hT_ub := ((tendsto_order.mp hT).2 (T_inf + 1) (by linarith)).mono fun _ h ↦ h.le
    let cut : ℝ := η / (2 * (T_inf + 1))
    have hcut_pos : 0 < cut := by positivity
    obtain ⟨R, hR_lt, hR_pos⟩ := (((tendsto_order.mp
      (tendsto_tail_norm_sq_zero hε.2.2.1)).2 cut hcut_pos).and (eventually_gt_atTop 0)).exists
    have hR_real : (0 : ℝ) < R := Nat.cast_pos.mpr hR_pos
    filter_upwards [eventually_ge_atTop 1, hT_ub,
      eventually_forall_norm_sq_div_le_of_isDesignRegular hX
        (sq_pos_of_pos (div_pos hε₀ hR_real))] with n hn hTn hmaxn
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range n, ∫ ω in {ω | ε₀ < ‖Y n k ω‖}, ‖Y n k ω‖ ^ 2 ∂P₀ :=
      Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hsum_nn]
    have hterm_le : ∀ k ∈ Finset.range n,
        ∫ ω in {ω | ε₀ < ‖Y n k ω‖}, ‖Y n k ω‖ ^ 2 ∂P₀ ≤ (‖X k‖ ^ 2 / (n : ℝ)) *
          ∫ z in {z : EuclideanSpace ℝ (Fin m) | (R : ℝ) < ‖z‖}, ‖z‖ ^ 2 ∂(P₀.map (ε 0)) :=
      fun k hk ↦ by
        have hsub : {ω : Ω | ε₀ < ‖Y n k ω‖} ⊆ {ω : Ω | (R : ℝ) < ‖ε k ω‖} := fun ω hω ↦ by
          simp only [Set.mem_ofPred_eq] at hω ⊢
          have hlt_sq : ε₀ ^ 2 < (‖X k‖ ^ 2 / (n : ℝ)) * ‖ε k ω‖ ^ 2 := by
            rw [← vec_summand_norm_sq X ε hn k ω]; exact pow_lt_pow_left₀ hω hε₀.le two_ne_zero
          have hle_sq := mul_le_mul_of_nonneg_right
            (hmaxn k (Finset.mem_range.mp hk)) (sq_nonneg ‖ε k ω‖)
          have hdiv : ε₀ ^ 2 = (ε₀ / (R : ℝ)) ^ 2 * (R : ℝ) ^ 2 := by field_simp [hR_real.ne']
          have hR_lt_sq : (R : ℝ) ^ 2 < ‖ε k ω‖ ^ 2 :=
            lt_of_mul_lt_mul_left (hdiv ▸ hlt_sq.trans_le hle_sq) (sq_nonneg _)
          by_contra hnot; linarith [pow_le_pow_left₀ (norm_nonneg _) (not_lt.mp hnot) 2]
        rw [show (fun ω ↦ ‖Y n k ω‖ ^ 2) = fun ω ↦ (‖X k‖ ^ 2 / (n : ℝ)) * ‖ε k ω‖ ^ 2 from
          funext fun ω ↦ vec_summand_norm_sq X ε hn k ω]
        simp_rw [integral_const_mul]
        refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (sq_nonneg _) (Nat.cast_nonneg n))
        refine (setIntegral_mono_set (hε_mem k).norm.integrable_sq.integrableOn
          (.of_forall fun _ ↦ sq_nonneg _) (.of_forall hsub)).trans_eq ?_
        rw [← (hε.2.1 k).map_eq]
        exact (setIntegral_map (isOpen_lt continuous_const continuous_norm).measurableSet
          ((continuous_pow 2).comp continuous_norm).aestronglyMeasurable
          (hε_mem k).aemeasurable).symm
    have hT_eq : (∑ k ∈ Finset.range n, ‖X k‖ ^ 2 / (n : ℝ)) = T n := by
      dsimp only [T]; rw [trace_empGramOp_eq_avg_norm_sq X hn, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hsum_le := (Finset.sum_le_sum hterm_le).trans_eq (Finset.sum_mul _ _ _).symm
    rw [hT_eq] at hsum_le
    have hprod := mul_le_mul hTn hR_lt.le (integral_nonneg fun _ ↦ sq_nonneg _) (by linarith)
    have hhalf : (T_inf + 1) * cut = η / 2 := by
      dsimp only [cut]; field_simp [show T_inf + 1 ≠ 0 by linarith]
    linarith [half_lt_self hη]
  have hclt := tendstoInDistribution_sum_multivariateGaussian_of_lindeberg
    (posSemidef_limitCovMatrix (posSemidef_of_isIIDNoise hε) hX.1) hLp hindep hmean hlind hcov hΞ
  have hsum_eq : (fun n ω ↦ ∑ k ∈ Finset.range n, Y n k ω) =
      fun n ω ↦ tensorVecEquiv t s m (scoreFluctuation X ε n ω) := by
    ext n ω ⟨r, i, j⟩
    have hcoord : (∑ k ∈ Finset.range n, Y n k ω) (r, i, j) =
        ∑ k ∈ Finset.range n, Y n k ω (r, i, j) :=
      map_sum (EuclideanSpace.proj (𝕜 := ℝ) (r, i, j)) _ _
    rw [hcoord]
    simp only [Y, PiLp.smul_apply, smul_eq_mul, tensorVecEquiv_apply, Matrix.smul_apply,
      scoreFluctuation_apply, Matrix.sum_apply]
    rw [← Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
  rwa [hsum_eq] at hclt

/-- Slice-wise convergence in distribution of `scoreFluctuation X ε n ω r`. -/
theorem tendstoInDistribution_scoreFluctuation_slice {t s m : ℕ} {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P₀ : Measure Ω} [IsProbabilityMeasure P₀]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℕ → Matrix (Fin t) (Fin s) ℝ} {ε : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
    {Sigma_eps : Matrix (Fin m) (Fin m) ℝ}
    {M : Matrix (Fin t) (Fin s) ℝ →L[ℝ] Matrix (Fin t) (Fin s) ℝ}
    {Ξ : Ω' → EuclideanSpace ℝ (Fin m × Fin t × Fin s)}
    (hε : IsIIDNoise P₀ ε Sigma_eps) (hX : IsDesignRegular X M)
    (hΞ : HasLaw Ξ (multivariateGaussian 0 (limitCovMatrix Sigma_eps M)) P') (r : Fin m) :
    TendstoInDistribution (fun n ω ↦ scoreFluctuation X ε n ω r)
      atTop (fun ω' ↦ (tensorVecEquiv t s m).symm (Ξ ω') r) (fun _ ↦ P₀) P' := by
  let proj : EuclideanSpace ℝ (Fin m × Fin t × Fin s) → Matrix (Fin t) (Fin s) ℝ :=
    fun v ↦ ((tensorVecEquiv t s m).symm v) r
  have hproj_cont : Continuous proj :=
    (PiLp.continuous_apply 2 _ r).comp (tensorVecEquiv t s m).symm.continuous
  simpa only [Function.comp_def, proj, (tensorVecEquiv t s m).symm_apply_apply] using
    (tendstoInDistribution_scoreFluctuation hε hX hΞ).continuous_comp hproj_cont

/-- Exact entrywise covariance identity `\label{eq: cov}` for the limiting Gaussian `Ξ`. -/
theorem covariance_limitGaussian_eq {t s m : ℕ} {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} {Sigma_eps : Matrix (Fin m) (Fin m) ℝ}
    {M : Matrix (Fin t) (Fin s) ℝ →L[ℝ] Matrix (Fin t) (Fin s) ℝ}
    {Ξ : Ω' → EuclideanSpace ℝ (Fin m × Fin t × Fin s)}
    (hSigma : Sigma_eps.PosSemidef) (hM : IsPosDefSelfAdjOp M)
    (hΞ : HasLaw Ξ (multivariateGaussian 0 (limitCovMatrix Sigma_eps M)) P')
    (r r' : Fin m) (i i' : Fin t) (j j' : Fin s) :
    cov[fun ω' ↦ ((tensorVecEquiv t s m).symm (Ξ ω')) r i j,
        fun ω' ↦ ((tensorVecEquiv t s m).symm (Ξ ω')) r' i' j'; P'] =
      Sigma_eps r r' * ⟪Matrix.single i j 1, M (Matrix.single i' j' 1)⟫_ℝ := by
  have hS : (limitCovMatrix Sigma_eps M).PosSemidef := posSemidef_limitCovMatrix hSigma hM
  have hLp_id : MemLp id 2 (multivariateGaussian 0 (limitCovMatrix Sigma_eps M)) :=
    IsGaussian.memLp_two_id
  have hLp_Ξ : MemLp Ξ 2 P' :=
    (memLp_map_measure_iff aestronglyMeasurable_id hΞ.aemeasurable).mp (by rwa [hΞ.map_eq])
  have hcov_apply := covMatrix_map_apply hLp_Ξ (r, i, j) (r', i', j')
  rw [hΞ.map_eq, TauCeti.Probability.covMatrix_multivariateGaussian 0 hS] at hcov_apply
  simpa only [tensorVecEquiv_symm_apply, limitCovMatrix_apply] using hcov_apply.symm

end Papers.arxiv_2602_14480
