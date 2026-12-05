module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hien Duy Nguyen, Kei Hirose, "Consistency
   of the Bayesian Information Criterion for Model Selection in Exploratory Factor Analysis",
   arXiv:2604.07998, https://arxiv.org/abs/2604.07998. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Definitions for Exploratory Factor Analysis Model Selection Consistency

This module defines the covariance classes, Gaussian quasi-likelihood, profiled likelihood,
population Kullback–Leibler criterion, pseudo-true covariance sets and order, misspecification
assumptions `(M1)`–`(M3)`, penalized model-selection rule, penalty conditions `(P1)`–`(P3)`,
and standard information-criterion complexity assignments from
Nguyen and Hirose (`arXiv:2604.07998`, Sections 2–3).

## Main declarations

- `Papers.arxiv_2604_07998.loewnerLe`, `Papers.arxiv_2604_07998.loewnerLt`: Loewner partial
  and strict matrix orders.
- `Papers.arxiv_2604_07998.ErrorCovType`, `Papers.arxiv_2604_07998.FactorModelSpec`,
  `Papers.arxiv_2604_07998.FactorClassParams`, `Papers.arxiv_2604_07998.loadingClass`,
  `Papers.arxiv_2604_07998.errorCovClass`, `Papers.arxiv_2604_07998.covClass`,
  `Papers.arxiv_2604_07998.unionCovClass`: structured factor-analysis covariance classes.
- `Papers.arxiv_2604_07998.sampleMean`, `Papers.arxiv_2604_07998.sampleCov`,
  `Papers.arxiv_2604_07998.gaussianLogLik`, `Papers.arxiv_2604_07998.profiledLogLik`,
  `Papers.arxiv_2604_07998.maxProfiledLogLik`: sample statistics and Gaussian quasi-likelihood.
- `Papers.arxiv_2604_07998.popFullRisk`, `Papers.arxiv_2604_07998.popCriterion`,
  `Papers.arxiv_2604_07998.pseudoTrueValue`, `Papers.arxiv_2604_07998.pseudoTrueSet`,
  `Papers.arxiv_2604_07998.maxPseudoTrueValue`, `Papers.arxiv_2604_07998.optimalModelSet`,
  `Papers.arxiv_2604_07998.pseudoTrueOrder`, `Papers.arxiv_2604_07998.minimalOptimalModelSet`:
  population risk and pseudo-true order targets.
- `Papers.arxiv_2604_07998.MisspecAssumptions`, `Papers.arxiv_2604_07998.penalizedScore`,
  `Papers.arxiv_2604_07998.selectedModels`, `Papers.arxiv_2604_07998.selectedModel`,
  `Papers.arxiv_2604_07998.selectedOrder`, `Papers.arxiv_2604_07998.optimalBenchmark`,
  `Papers.arxiv_2604_07998.minOptimalPenalty`, `Papers.arxiv_2604_07998.PenaltyConditions`:
  regularity conditions and penalized selection rule.
- `Papers.arxiv_2604_07998.denseComplexity`, `Papers.arxiv_2604_07998.rawSupportComplexity`,
  `Papers.arxiv_2604_07998.bicPenalty`, `Papers.arxiv_2604_07998.caicPenalty`,
  `Papers.arxiv_2604_07998.hbicPenalty`, `Papers.arxiv_2604_07998.scloveBicPenalty`,
  `Papers.arxiv_2604_07998.powerLogPenalty`, `Papers.arxiv_2604_07998.aicPenalty`,
  `Papers.arxiv_2604_07998.hqPenalty`, `Papers.arxiv_2604_07998.SeparablePenaltyRates`:
  conventional complexity weights, penalties, and separable penalty growth conditions.

## Source correspondence

- Section 2.1 (`sec:notation`): `loewnerLe`, `loewnerLt`.
- Section 2.2: `ErrorCovType`, `FactorModelSpec`, `FactorClassParams`, `loadingClass`,
  `errorCovClass`, `covClass`, `unionCovClass`.
- Section 2.3: `sampleMean`, `sampleCov`, `gaussianLogLik`, `profiledLogLik`,
  `maxProfiledLogLik`.
- Section 2.4 (`def:pseudo`): `popFullRisk`, `popCriterion`, `pseudoTrueValue`,
  `pseudoTrueSet`, `maxPseudoTrueValue`, `optimalModelSet`, `pseudoTrueOrder`,
  `minimalOptimalModelSet`.
- Section 2.5 (`ass:miss`): `MisspecAssumptions`.
- Section 3 (`sec:main`, `subsec:penalties`): `penalizedScore`, `selectedModels`,
  `selectedModel`, `selectedOrder`, `optimalBenchmark`, `minOptimalPenalty`, `PenaltyConditions`,
  `denseComplexity`, `rawSupportComplexity`, `bicPenalty`, `caicPenalty`, `hbicPenalty`,
  `scloveBicPenalty`, `powerLogPenalty`, `aicPenalty`, `hqPenalty`, `SeparablePenaltyRates`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2604_07998

/-! ### 1. Loewner Ordering on Real Square Matrices -/

section Loewner

variable {n : Type*}

/-- Loewner positive semidefinite order `A ⪯ B`, defined as `(B - A).PosSemidef`. -/
def loewnerLe (A B : Matrix n n ℝ) : Prop :=
  (B - A).PosSemidef

/-- Loewner positive definite order `A ≺ B`, defined as `(B - A).PosDef`. -/
def loewnerLt (A B : Matrix n n ℝ) : Prop :=
  (B - A).PosDef

lemma loewnerLe_def (A B : Matrix n n ℝ) :
    loewnerLe A B ↔ (B - A).PosSemidef := by
  unfold loewnerLe
  rfl

lemma loewnerLt_def (A B : Matrix n n ℝ) :
    loewnerLt A B ↔ (B - A).PosDef := by
  unfold loewnerLt
  rfl

@[simp]
lemma loewnerLe_refl [Finite n] (A : Matrix n n ℝ) : loewnerLe A A := by
  cases nonempty_fintype n
  rw [loewnerLe_def, sub_self]
  exact Matrix.PosSemidef.zero

lemma loewnerLe_trans [Finite n] {A B C : Matrix n n ℝ} (hAB : loewnerLe A B)
    (hBC : loewnerLe B C) :
    loewnerLe A C := by
  cases nonempty_fintype n
  rw [loewnerLe_def] at hAB hBC ⊢
  rw [show C - A = (C - B) + (B - A) by abel]
  exact hBC.add hAB

lemma loewnerLe_of_loewnerLt {A B : Matrix n n ℝ} (hAB : loewnerLt A B) :
    loewnerLe A B := by
  rw [loewnerLt_def] at hAB
  rw [loewnerLe_def]
  exact hAB.posSemidef

end Loewner

/-! ### 2. Structured Factor-Analysis Covariance Classes -/

/-- Error-covariance structure type: diagonal (`diag`) or spherical (`sph`). -/
inductive ErrorCovType where
  | diag : ErrorCovType
  | sph : ErrorCovType
  deriving DecidableEq, Repr

/-- Specification of a single candidate structured factor-analysis model `k`: factor order
`q ≤ q_max`, entry support pattern `support ⊆ Fin p × Fin q`, and error-covariance type
`errType ∈ {diag, sph}`. -/
structure FactorModelSpec (p q_max : ℕ) where
  /-- Number of latent factors `q_k`. -/
  q : ℕ
  /-- Upper bound `q_k ≤ q_max`. -/
  hq : q ≤ q_max
  /-- Allowed nonzero entry indices `E_k ⊆ [p] × [q_k]`. -/
  support : Set (Fin p × Fin q)
  /-- Diagonal or spherical error-covariance structure `τ_k`. -/
  errType : ErrorCovType

/-- Uniform compactness and ellipticity bounds `0 < ψ_min < ψ_max` and `0 ≤ M` defining the
candidate factor-analysis covariance classes. -/
structure FactorClassParams where
  /-- Lower bound `ψ_min > 0` on error variances. -/
  psiMin : ℝ
  /-- Upper bound `ψ_max > ψ_min` on error variances. -/
  psiMax : ℝ
  /-- Frobenius-norm bound `M ≥ 0` on loading matrices. -/
  loadingBound : ℝ
  /-- Positivity `0 < ψ_min`. -/
  hpsiMin : 0 < psiMin
  /-- Strict ordering `ψ_min < ψ_max`. -/
  hpsiLt : psiMin < psiMax
  /-- Nonnegativity `0 ≤ M`. -/
  hM : 0 ≤ loadingBound

/-- Constrained loading matrix class
`ℒ_k = {Λ ∈ ℝ^{p × q_k} : Λ_{jh} = 0 for (j, h) ∉ E_k, ‖Λ‖_F ≤ M}`. -/
def loadingClass {p q_max : ℕ} (params : FactorClassParams)
    (spec : FactorModelSpec p q_max) : Set (Matrix (Fin p) (Fin spec.q) ℝ) :=
  {L | (∀ j h, (j, h) ∉ spec.support → L j h = 0) ∧ ‖L‖ ≤ params.loadingBound}

@[simp]
lemma mem_loadingClass_iff {p q_max : ℕ} {params : FactorClassParams}
    {spec : FactorModelSpec p q_max} {L : Matrix (Fin p) (Fin spec.q) ℝ} :
    L ∈ loadingClass params spec ↔
      (∀ j h, (j, h) ∉ spec.support → L j h = 0) ∧ ‖L‖ ≤ params.loadingBound := by
  unfold loadingClass
  rfl

lemma zero_mem_loadingClass {p q_max : ℕ} (params : FactorClassParams)
    (spec : FactorModelSpec p q_max) :
    (0 : Matrix (Fin p) (Fin spec.q) ℝ) ∈ loadingClass params spec := by
  simp [params.hM]

lemma loadingClass_nonempty {p q_max : ℕ} (params : FactorClassParams)
    (spec : FactorModelSpec p q_max) :
    (loadingClass params spec).Nonempty :=
  ⟨0, zero_mem_loadingClass params spec⟩

/-- Error-covariance class `𝒫_diag` or `𝒫_sph` attached to `τ ∈ {diag, sph}`. -/
def errorCovClass (p : ℕ) (params : FactorClassParams) :
    ErrorCovType → Set (Matrix (Fin p) (Fin p) ℝ)
  | .diag => {Ψ | ∃ ψ : Fin p → ℝ, (∀ j, params.psiMin ≤ ψ j ∧ ψ j ≤ params.psiMax) ∧
      Ψ = Matrix.diagonal ψ}
  | .sph => {Ψ | ∃ ψ : ℝ, params.psiMin ≤ ψ ∧ ψ ≤ params.psiMax ∧
      Ψ = ψ • (1 : Matrix (Fin p) (Fin p) ℝ)}

lemma mem_errorCovClass_diag_iff {p : ℕ} {params : FactorClassParams}
    {Ψ : Matrix (Fin p) (Fin p) ℝ} :
    Ψ ∈ errorCovClass p params .diag ↔
      ∃ ψ : Fin p → ℝ, (∀ j, params.psiMin ≤ ψ j ∧ ψ j ≤ params.psiMax) ∧
        Ψ = Matrix.diagonal ψ := by
  unfold errorCovClass
  rfl

lemma mem_errorCovClass_sph_iff {p : ℕ} {params : FactorClassParams}
    {Ψ : Matrix (Fin p) (Fin p) ℝ} :
    Ψ ∈ errorCovClass p params .sph ↔
      ∃ ψ : ℝ, params.psiMin ≤ ψ ∧ ψ ≤ params.psiMax ∧
        Ψ = ψ • (1 : Matrix (Fin p) (Fin p) ℝ) := by
  unfold errorCovClass
  rfl

lemma psiMin_smul_one_mem_errorCovClass (p : ℕ) (params : FactorClassParams)
    (τ : ErrorCovType) :
    params.psiMin • (1 : Matrix (Fin p) (Fin p) ℝ) ∈ errorCovClass p params τ := by
  cases τ with
  | diag =>
    rw [mem_errorCovClass_diag_iff]
    refine ⟨fun _ ↦ params.psiMin, fun _ ↦ ⟨le_rfl, params.hpsiLt.le⟩, ?_⟩
    ext i j
    by_cases hij : i = j <;> simp [hij]
  | sph =>
    rw [mem_errorCovClass_sph_iff]
    exact ⟨params.psiMin, le_rfl, params.hpsiLt.le, rfl⟩

lemma errorCovClass_nonempty (p : ℕ) (params : FactorClassParams) (τ : ErrorCovType) :
    (errorCovClass p params τ).Nonempty :=
  ⟨params.psiMin • (1 : Matrix (Fin p) (Fin p) ℝ),
    psiMin_smul_one_mem_errorCovClass p params τ⟩

/-- Factor-analysis covariance class
`ℱ_k = {Σ = Λ * Λᵀ + Ψ : Λ ∈ ℒ_k, Ψ ∈ 𝒫_{τ_k}}`. -/
def covClass {p q_max : ℕ} (params : FactorClassParams)
    (spec : FactorModelSpec p q_max) : Set (Matrix (Fin p) (Fin p) ℝ) :=
  {S | ∃ L ∈ loadingClass params spec, ∃ Ψ ∈ errorCovClass p params spec.errType,
    S = L * Lᵀ + Ψ}

lemma mem_covClass_iff {p q_max : ℕ} {params : FactorClassParams}
    {spec : FactorModelSpec p q_max} {S : Matrix (Fin p) (Fin p) ℝ} :
    S ∈ covClass params spec ↔
      ∃ L ∈ loadingClass params spec, ∃ Ψ ∈ errorCovClass p params spec.errType,
        S = L * Lᵀ + Ψ := by
  unfold covClass
  rfl

lemma covClass_nonempty {p q_max : ℕ} (params : FactorClassParams)
    (spec : FactorModelSpec p q_max) :
    (covClass params spec).Nonempty := by
  obtain ⟨Ψ, hΨ⟩ := errorCovClass_nonempty p params spec.errType
  refine ⟨Ψ, ?_⟩
  rw [mem_covClass_iff]
  refine ⟨0, zero_mem_loadingClass params spec, Ψ, hΨ, ?_⟩
  simp

/-- Finite union `𝒦 = ⋃_{k ∈ Fin m} ℱ_k` of all candidate covariance classes. -/
def unionCovClass {p q_max m : ℕ} (params : FactorClassParams)
    (models : Fin m → FactorModelSpec p q_max) : Set (Matrix (Fin p) (Fin p) ℝ) :=
  ⋃ k : Fin m, covClass params (models k)

lemma mem_unionCovClass_iff {p q_max m : ℕ} {params : FactorClassParams}
    {models : Fin m → FactorModelSpec p q_max} {S : Matrix (Fin p) (Fin p) ℝ} :
    S ∈ unionCovClass params models ↔ ∃ k : Fin m, S ∈ covClass params (models k) := by
  unfold unionCovClass
  exact Set.mem_iUnion

lemma covClass_subset_unionCovClass {p q_max m : ℕ} (params : FactorClassParams)
    (models : Fin m → FactorModelSpec p q_max) (k : Fin m) :
    covClass params (models k) ⊆ unionCovClass params models := by
  unfold unionCovClass
  exact Set.subset_iUnion (fun j ↦ covClass params (models j)) k

/-! ### 3. Sample Statistics and Gaussian Quasi-Likelihood -/

/-- Sample mean `X̄_n = n⁻¹ ∑_{t < n} X_t` in `EuclideanSpace ℝ (Fin p)`. -/
noncomputable def sampleMean {Ω : Type*} {p : ℕ}
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin p)) (n : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin p) :=
  ((n : ℝ)⁻¹) • ∑ t ∈ Finset.range n, X t ω

lemma sampleMean_def {Ω : Type*} {p : ℕ}
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin p)) (n : ℕ) (ω : Ω) :
    sampleMean X n ω = ((n : ℝ)⁻¹) • ∑ t ∈ Finset.range n, X t ω := by
  unfold sampleMean
  rfl

/-- Sample covariance matrix
`S_n = n⁻¹ ∑_{t < n} (X_t - X̄_n) (X_t - X̄_n)ᵀ`. -/
noncomputable def sampleCov {Ω : Type*} {p : ℕ}
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin p)) (n : ℕ) (ω : Ω) :
    Matrix (Fin p) (Fin p) ℝ :=
  ((n : ℝ)⁻¹) • ∑ t ∈ Finset.range n,
    Matrix.vecMulVec (X t ω - sampleMean X n ω).ofLp (X t ω - sampleMean X n ω).ofLp

lemma sampleCov_def {Ω : Type*} {p : ℕ}
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin p)) (n : ℕ) (ω : Ω) :
    sampleCov X n ω = ((n : ℝ)⁻¹) • ∑ t ∈ Finset.range n,
      Matrix.vecMulVec (X t ω - sampleMean X n ω).ofLp (X t ω - sampleMean X n ω).ofLp := by
  unfold sampleCov
  rfl

/-- Gaussian log-likelihood (up to `-n p log(2π) / 2`):
`ℓ_n(μ, Σ) = -(n / 2) log det Σ - (1 / 2) ∑_{t < n} (X_t - μ)ᵀ Σ⁻¹ (X_t - μ)`. -/
noncomputable def gaussianLogLik {Ω : Type*} {p : ℕ}
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin p)) (n : ℕ) (ω : Ω)
    (μ : EuclideanSpace ℝ (Fin p)) (S : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  -((n : ℝ) / 2) * Real.log S.det -
    (1 / 2) * ∑ t ∈ Finset.range n,
      dotProduct (X t ω - μ).ofLp (S⁻¹ *ᵥ (X t ω - μ).ofLp)

lemma gaussianLogLik_def {Ω : Type*} {p : ℕ}
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin p)) (n : ℕ) (ω : Ω)
    (μ : EuclideanSpace ℝ (Fin p)) (S : Matrix (Fin p) (Fin p) ℝ) :
    gaussianLogLik X n ω μ S =
      -((n : ℝ) / 2) * Real.log S.det -
        (1 / 2) * ∑ t ∈ Finset.range n,
          dotProduct (X t ω - μ).ofLp (S⁻¹ *ᵥ (X t ω - μ).ofLp) := by
  unfold gaussianLogLik
  rfl

/-- Profiled Gaussian log-likelihood
`ℓ̃_n(Σ) = -(n / 2) {log det Σ + tr(S_n Σ⁻¹)}`. -/
noncomputable def profiledLogLik {Ω : Type*} {p : ℕ}
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin p)) (n : ℕ) (ω : Ω)
    (S : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  -((n : ℝ) / 2) * (Real.log S.det + (sampleCov X n ω * S⁻¹).trace)

lemma profiledLogLik_def {Ω : Type*} {p : ℕ}
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin p)) (n : ℕ) (ω : Ω)
    (S : Matrix (Fin p) (Fin p) ℝ) :
    profiledLogLik X n ω S =
      -((n : ℝ) / 2) * (Real.log S.det + (sampleCov X n ω * S⁻¹).trace) := by
  unfold profiledLogLik
  rfl

/-- Maximized profiled log-likelihood `T_{k,n} = sup_{Σ ∈ ℱ_k} ℓ̃_n(Σ)`. -/
noncomputable def maxProfiledLogLik {Ω : Type*} {p q_max m : ℕ}
    (params : FactorClassParams) (models : Fin m → FactorModelSpec p q_max)
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin p)) (k : Fin m) (n : ℕ) (ω : Ω) : ℝ :=
  sSup (profiledLogLik X n ω '' covClass params (models k))

lemma maxProfiledLogLik_def {Ω : Type*} {p q_max m : ℕ}
    (params : FactorClassParams) (models : Fin m → FactorModelSpec p q_max)
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin p)) (k : Fin m) (n : ℕ) (ω : Ω) :
    maxProfiledLogLik params models X k n ω =
      sSup (profiledLogLik X n ω '' covClass params (models k)) := by
  unfold maxProfiledLogLik
  rfl

/-! ### 4. Population Quantities and Pseudo-True Order -/

/-- Population full unknown-mean Gaussian quasi-likelihood risk
`Γ(μ, Σ) = -(1 / 2) {log det Σ + tr(Σ_0 Σ⁻¹) + (μ - μ_0)ᵀ Σ⁻¹ (μ - μ_0)}`. -/
noncomputable def popFullRisk {p : ℕ} (μ₀ : EuclideanSpace ℝ (Fin p))
    (S₀ : Matrix (Fin p) (Fin p) ℝ) (μ : EuclideanSpace ℝ (Fin p))
    (S : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  -(1 / 2) * (Real.log S.det + (S₀ * S⁻¹).trace +
    dotProduct (μ - μ₀).ofLp (S⁻¹ *ᵥ (μ - μ₀).ofLp))

lemma popFullRisk_def {p : ℕ} (μ₀ : EuclideanSpace ℝ (Fin p))
    (S₀ : Matrix (Fin p) (Fin p) ℝ) (μ : EuclideanSpace ℝ (Fin p))
    (S : Matrix (Fin p) (Fin p) ℝ) :
    popFullRisk μ₀ S₀ μ S =
      -(1 / 2) * (Real.log S.det + (S₀ * S⁻¹).trace +
        dotProduct (μ - μ₀).ofLp (S⁻¹ *ᵥ (μ - μ₀).ofLp)) := by
  unfold popFullRisk
  rfl

/-- Population Gaussian cross-entropy criterion
`Q(Σ) = -(1 / 2) {log det Σ + tr(Σ_0 Σ⁻¹)}`. -/
noncomputable def popCriterion {p : ℕ} (S₀ S : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  -(1 / 2) * (Real.log S.det + (S₀ * S⁻¹).trace)

lemma popCriterion_def {p : ℕ} (S₀ S : Matrix (Fin p) (Fin p) ℝ) :
    popCriterion S₀ S = -(1 / 2) * (Real.log S.det + (S₀ * S⁻¹).trace) := by
  unfold popCriterion
  rfl

/-- Pseudo-true optimal criterion value `V_k = sup_{Σ ∈ ℱ_k} Q(Σ)` for model `k`. -/
noncomputable def pseudoTrueValue {p q_max m : ℕ} (params : FactorClassParams)
    (models : Fin m → FactorModelSpec p q_max)
    (S₀ : Matrix (Fin p) (Fin p) ℝ) (k : Fin m) : ℝ :=
  sSup (popCriterion S₀ '' covClass params (models k))

lemma pseudoTrueValue_def {p q_max m : ℕ} (params : FactorClassParams)
    (models : Fin m → FactorModelSpec p q_max)
    (S₀ : Matrix (Fin p) (Fin p) ℝ) (k : Fin m) :
    pseudoTrueValue params models S₀ k =
      sSup (popCriterion S₀ '' covClass params (models k)) := by
  unfold pseudoTrueValue
  rfl

/-- Pseudo-true covariance set `𝒢_k = {Σ ∈ ℱ_k : Q(Σ) = V_k}` for model `k`. -/
def pseudoTrueSet {p q_max m : ℕ} (params : FactorClassParams)
    (models : Fin m → FactorModelSpec p q_max)
    (S₀ : Matrix (Fin p) (Fin p) ℝ) (k : Fin m) : Set (Matrix (Fin p) (Fin p) ℝ) :=
  {S ∈ covClass params (models k) | popCriterion S₀ S = pseudoTrueValue params models S₀ k}

@[simp]
lemma mem_pseudoTrueSet_iff {p q_max m : ℕ} {params : FactorClassParams}
    {models : Fin m → FactorModelSpec p q_max}
    {S₀ S : Matrix (Fin p) (Fin p) ℝ} {k : Fin m} :
    S ∈ pseudoTrueSet params models S₀ k ↔
      S ∈ covClass params (models k) ∧ popCriterion S₀ S = pseudoTrueValue params models S₀ k := by
  unfold pseudoTrueSet
  rfl

/-- Global maximum pseudo-true value `V_* = max_{k ∈ Fin m} V_k`. -/
noncomputable def maxPseudoTrueValue {p q_max m : ℕ} [NeZero m]
    (params : FactorClassParams) (models : Fin m → FactorModelSpec p q_max)
    (S₀ : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (pseudoTrueValue params models S₀)

lemma maxPseudoTrueValue_def {p q_max m : ℕ} [NeZero m]
    (params : FactorClassParams) (models : Fin m → FactorModelSpec p q_max)
    (S₀ : Matrix (Fin p) (Fin p) ℝ) :
    maxPseudoTrueValue params models S₀ =
      Finset.univ.sup' Finset.univ_nonempty (pseudoTrueValue params models S₀) := by
  unfold maxPseudoTrueValue
  rfl

lemma pseudoTrueValue_le_maxPseudoTrueValue {p q_max m : ℕ} [NeZero m]
    (params : FactorClassParams) (models : Fin m → FactorModelSpec p q_max)
    (S₀ : Matrix (Fin p) (Fin p) ℝ) (k : Fin m) :
    pseudoTrueValue params models S₀ k ≤ maxPseudoTrueValue params models S₀ := by
  rw [maxPseudoTrueValue_def]
  exact Finset.le_sup' (pseudoTrueValue params models S₀) (Finset.mem_univ k)

/-- Globally optimal model set `K_* = {k ∈ Fin m : V_k = V_*}`. -/
def optimalModelSet {p q_max m : ℕ} [NeZero m]
    (params : FactorClassParams) (models : Fin m → FactorModelSpec p q_max)
    (S₀ : Matrix (Fin p) (Fin p) ℝ) : Set (Fin m) :=
  {k | pseudoTrueValue params models S₀ k = maxPseudoTrueValue params models S₀}

@[simp]
lemma mem_optimalModelSet_iff {p q_max m : ℕ} [NeZero m]
    {params : FactorClassParams} {models : Fin m → FactorModelSpec p q_max}
    {S₀ : Matrix (Fin p) (Fin p) ℝ} {k : Fin m} :
    k ∈ optimalModelSet params models S₀ ↔
      pseudoTrueValue params models S₀ k = maxPseudoTrueValue params models S₀ := by
  unfold optimalModelSet
  rfl

lemma optimalModelSet_nonempty {p q_max m : ℕ} [NeZero m]
    (params : FactorClassParams) (models : Fin m → FactorModelSpec p q_max)
    (S₀ : Matrix (Fin p) (Fin p) ℝ) :
    (optimalModelSet params models S₀).Nonempty := by
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (pseudoTrueValue params models S₀)
  exact ⟨k, by rw [mem_optimalModelSet_iff, maxPseudoTrueValue_def]; exact hk.symm⟩

/-- Pseudo-true factor order `q_* = min {q_k : k ∈ K_*}`. -/
noncomputable def pseudoTrueOrder {p q_max m : ℕ} [NeZero m]
    (params : FactorClassParams) (models : Fin m → FactorModelSpec p q_max)
    (S₀ : Matrix (Fin p) (Fin p) ℝ) : ℕ := by
  classical
  have hne : (Finset.univ.filter (fun k ↦ k ∈ optimalModelSet params models S₀)).Nonempty := by
    obtain ⟨k, hk⟩ := optimalModelSet_nonempty params models S₀
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
  exact (Finset.univ.filter (fun k ↦ k ∈ optimalModelSet params models S₀)).inf' hne
    (fun k ↦ (models k).q)

lemma pseudoTrueOrder_le_of_mem_optimalModelSet {p q_max m : ℕ} [NeZero m]
    (params : FactorClassParams) (models : Fin m → FactorModelSpec p q_max)
    (S₀ : Matrix (Fin p) (Fin p) ℝ) {k : Fin m}
    (hk : k ∈ optimalModelSet params models S₀) :
    pseudoTrueOrder params models S₀ ≤ (models k).q := by
  classical
  unfold pseudoTrueOrder
  exact Finset.inf'_le (fun j ↦ (models j).q) (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)

/-- Minimal-order globally optimal model set `K_0 = {k ∈ K_* : q_k = q_*}`. -/
def minimalOptimalModelSet {p q_max m : ℕ} [NeZero m]
    (params : FactorClassParams) (models : Fin m → FactorModelSpec p q_max)
    (S₀ : Matrix (Fin p) (Fin p) ℝ) : Set (Fin m) :=
  {k ∈ optimalModelSet params models S₀ | (models k).q = pseudoTrueOrder params models S₀}

@[simp]
lemma mem_minimalOptimalModelSet_iff {p q_max m : ℕ} [NeZero m]
    {params : FactorClassParams} {models : Fin m → FactorModelSpec p q_max}
    {S₀ : Matrix (Fin p) (Fin p) ℝ} {k : Fin m} :
    k ∈ minimalOptimalModelSet params models S₀ ↔
      k ∈ optimalModelSet params models S₀ ∧ (models k).q = pseudoTrueOrder params models S₀ := by
  unfold minimalOptimalModelSet
  rfl

lemma minimalOptimalModelSet_nonempty {p q_max m : ℕ} [NeZero m]
    (params : FactorClassParams) (models : Fin m → FactorModelSpec p q_max)
    (S₀ : Matrix (Fin p) (Fin p) ℝ) :
    (minimalOptimalModelSet params models S₀).Nonempty := by
  classical
  have hne : (Finset.univ.filter (fun k ↦ k ∈ optimalModelSet params models S₀)).Nonempty := by
    obtain ⟨k, hk⟩ := optimalModelSet_nonempty params models S₀
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
  obtain ⟨k, hk, hqk⟩ := Finset.exists_mem_eq_inf' hne (fun j ↦ (models j).q)
  rw [Finset.mem_filter] at hk
  refine ⟨k, hk.2, ?_⟩
  simpa [pseudoTrueOrder] using hqk.symm

/-! ### 5. Misspecification Regularity Assumptions `(M1)`–`(M3)` -/

/-- Regularity assumptions `(M1)`–`(M3)` (Assumption `ass:miss` in `arXiv:2604.07998`) relative
to a common pseudo-true covariance set `Gstar`:
- `(M1)` IID observations with mean `μ₀`, positive-definite covariance `Σ₀`, and finite fourth
  moment `𝔼‖X_0‖⁴ < ∞`.
- `(M2)` `Gstar ⊆ 𝒦` is nonempty and compact and `𝒢_k = Gstar` for every `k ∈ K_*`.
- `(M3)` Local quadratic margin around `Gstar` for every `k ∈ K_*`. -/
structure MisspecAssumptions {Ω : Type*} [MeasurableSpace Ω] {p q_max m : ℕ} [NeZero m]
    [MeasurableSpace (EuclideanSpace ℝ (Fin p))]
    [OpensMeasurableSpace (EuclideanSpace ℝ (Fin p))]
    (P : Measure Ω) (X : ℕ → Ω → EuclideanSpace ℝ (Fin p))
    (μ₀ : EuclideanSpace ℝ (Fin p)) (S₀ : Matrix (Fin p) (Fin p) ℝ)
    (params : FactorClassParams) (models : Fin m → FactorModelSpec p q_max)
    (Gstar : Set (Matrix (Fin p) (Fin p) ℝ)) : Prop where
  /-- Probability measure condition on `P`. -/
  isProb : IsProbabilityMeasure P
  /-- Measurability of each observation vector `X_t`. -/
  meas : ∀ t : ℕ, Measurable (X t)
  /-- Mutual independence `(X_t)_{t ∈ ℕ}` under `P`. -/
  indep : ProbabilityTheory.iIndepFun X P
  /-- Identical distribution of `X_t` and `X_0` for all `t`. -/
  ident : ∀ t : ℕ, ProbabilityTheory.IdentDistrib (X t) (X 0) P P
  /-- Finite fourth moment `𝔼‖X_0‖⁴ < ∞`. -/
  fourthMoment : Integrable (fun ω ↦ ‖X 0 ω‖ ^ 4) P
  /-- Population mean `𝔼[X_0] = μ_0`. -/
  meanEq : ∫ ω, X 0 ω ∂P = μ₀
  /-- Positive definiteness `Σ_0 ∈ 𝕊_{++}^p`. -/
  covPosDef : S₀.PosDef
  /-- Population covariance `𝔼[(X_0 - μ_0)(X_0 - μ_0)ᵀ] = Σ_0`. -/
  covEq : ∀ i j : Fin p, ∫ ω, (X 0 ω i - μ₀ i) * (X 0 ω j - μ₀ j) ∂P = S₀ i j
  /-- Nonemptiness of `𝒢_*`. -/
  commonSet_nonempty : Gstar.Nonempty
  /-- Compactness of `𝒢_*`. -/
  commonSet_compact : IsCompact Gstar
  /-- Inclusion `𝒢_* ⊆ 𝒦`. -/
  commonSet_subset : Gstar ⊆ unionCovClass params models
  /-- Commonality `𝒢_k = 𝒢_*` for every globally optimal model `k ∈ K_*`. -/
  commonSet_eq : ∀ k ∈ optimalModelSet params models S₀,
    pseudoTrueSet params models S₀ k = Gstar
  /-- Local quadratic margin `Q(Σ) ≤ V_* - c_k dist(Σ, 𝒢_*)²` on `ℱ_k ∩ {dist(·, 𝒢_*) < η_k}`. -/
  quadMargin : ∀ k ∈ optimalModelSet params models S₀,
    ∃ c > 0, ∃ η > 0, ∀ S ∈ covClass params (models k),
      Metric.infDist S Gstar < η →
        popCriterion S₀ S ≤ maxPseudoTrueValue params models S₀ -
          c * Metric.infDist S Gstar ^ 2

/-! ### 6. Penalized Model Selection, Penalty Conditions `(P1)`–`(P3)`, and BIC Weights -/

/-- Penalized likelihood score `W_{k,n} = T_{k,n} - a_{k,n}`. -/
noncomputable def penalizedScore {Ω : Type*} {p q_max m : ℕ}
    (params : FactorClassParams) (models : Fin m → FactorModelSpec p q_max)
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin p)) (a : Fin m → ℕ → ℝ)
    (k : Fin m) (n : ℕ) (ω : Ω) : ℝ :=
  maxProfiledLogLik params models X k n ω - a k n

lemma penalizedScore_def {Ω : Type*} {p q_max m : ℕ}
    (params : FactorClassParams) (models : Fin m → FactorModelSpec p q_max)
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin p)) (a : Fin m → ℕ → ℝ)
    (k : Fin m) (n : ℕ) (ω : Ω) :
    penalizedScore params models X a k n ω =
      maxProfiledLogLik params models X k n ω - a k n := by
  unfold penalizedScore
  rfl

/-- Set of maximizing model indices `arg max_{k ∈ Fin m} W_{k,n}`. -/
noncomputable def selectedModels {Ω : Type*} {p q_max m : ℕ} [NeZero m]
    (params : FactorClassParams) (models : Fin m → FactorModelSpec p q_max)
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin p)) (a : Fin m → ℕ → ℝ)
    (n : ℕ) (ω : Ω) : Set (Fin m) :=
  {k | penalizedScore params models X a k n ω =
    Finset.univ.sup' Finset.univ_nonempty (fun j ↦ penalizedScore params models X a j n ω)}

lemma mem_selectedModels_iff {Ω : Type*} {p q_max m : ℕ} [NeZero m]
    {params : FactorClassParams} {models : Fin m → FactorModelSpec p q_max}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {a : Fin m → ℕ → ℝ}
    {n : ℕ} {ω : Ω} {k : Fin m} :
    k ∈ selectedModels params models X a n ω ↔
      penalizedScore params models X a k n ω =
        Finset.univ.sup' Finset.univ_nonempty (fun j ↦ penalizedScore params models X a j n ω) := by
  unfold selectedModels
  rfl

lemma selectedModels_nonempty {Ω : Type*} {p q_max m : ℕ} [NeZero m]
    (params : FactorClassParams) (models : Fin m → FactorModelSpec p q_max)
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin p)) (a : Fin m → ℕ → ℝ)
    (n : ℕ) (ω : Ω) :
    (selectedModels params models X a n ω).Nonempty := by
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun j ↦ penalizedScore params models X a j n ω)
  exact ⟨k, by rw [mem_selectedModels_iff]; exact hk.symm⟩

/-- Selected model index `K̂_n = min arg max_{k ∈ Fin m} W_{k,n}`. -/
noncomputable def selectedModel {Ω : Type*} {p q_max m : ℕ} [NeZero m]
    (params : FactorClassParams) (models : Fin m → FactorModelSpec p q_max)
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin p)) (a : Fin m → ℕ → ℝ)
    (n : ℕ) (ω : Ω) : Fin m := by
  classical
  have hne : (Finset.univ.filter (fun k ↦ k ∈ selectedModels params models X a n ω)).Nonempty := by
    obtain ⟨k, hk⟩ := selectedModels_nonempty params models X a n ω
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
  exact (Finset.univ.filter (fun k ↦ k ∈ selectedModels params models X a n ω)).min' hne

lemma selectedModel_mem_selectedModels {Ω : Type*} {p q_max m : ℕ} [NeZero m]
    (params : FactorClassParams) (models : Fin m → FactorModelSpec p q_max)
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin p)) (a : Fin m → ℕ → ℝ)
    (n : ℕ) (ω : Ω) :
    selectedModel params models X a n ω ∈ selectedModels params models X a n ω := by
  classical
  unfold selectedModel
  exact (Finset.mem_filter.mp (Finset.min'_mem _ _)).2

lemma selectedModel_le_of_mem_selectedModels {Ω : Type*} {p q_max m : ℕ} [NeZero m]
    (params : FactorClassParams) (models : Fin m → FactorModelSpec p q_max)
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin p)) (a : Fin m → ℕ → ℝ)
    (n : ℕ) (ω : Ω) {k : Fin m} (hk : k ∈ selectedModels params models X a n ω) :
    selectedModel params models X a n ω ≤ k := by
  classical
  unfold selectedModel
  exact Finset.min'_le _ k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)

/-- Selected factor order `q̂_n = q_{K̂_n}`. -/
noncomputable def selectedOrder {Ω : Type*} {p q_max m : ℕ} [NeZero m]
    (params : FactorClassParams) (models : Fin m → FactorModelSpec p q_max)
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin p)) (a : Fin m → ℕ → ℝ)
    (n : ℕ) (ω : Ω) : ℕ :=
  (models (selectedModel params models X a n ω)).q

lemma selectedOrder_def {Ω : Type*} {p q_max m : ℕ} [NeZero m]
    (params : FactorClassParams) (models : Fin m → FactorModelSpec p q_max)
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin p)) (a : Fin m → ℕ → ℝ)
    (n : ℕ) (ω : Ω) :
    selectedOrder params models X a n ω =
      (models (selectedModel params models X a n ω)).q := by
  unfold selectedOrder
  rfl

/-- Optimal empirical benchmark `U_n = sup_{Σ ∈ 𝒢_*} ℓ̃_n(Σ)`. -/
noncomputable def optimalBenchmark {Ω : Type*} {p : ℕ}
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin p))
    (Gstar : Set (Matrix (Fin p) (Fin p) ℝ)) (n : ℕ) (ω : Ω) : ℝ :=
  sSup (profiledLogLik X n ω '' Gstar)

lemma optimalBenchmark_def {Ω : Type*} {p : ℕ}
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin p))
    (Gstar : Set (Matrix (Fin p) (Fin p) ℝ)) (n : ℕ) (ω : Ω) :
    optimalBenchmark X Gstar n ω = sSup (profiledLogLik X n ω '' Gstar) := by
  unfold optimalBenchmark
  rfl

/-- Minimal penalty among minimal-order globally optimal models `a_n^* = min_{k ∈ K_0} a_{k,n}`. -/
noncomputable def minOptimalPenalty {p q_max m : ℕ} [NeZero m]
    (params : FactorClassParams) (models : Fin m → FactorModelSpec p q_max)
    (S₀ : Matrix (Fin p) (Fin p) ℝ) (a : Fin m → ℕ → ℝ) (n : ℕ) : ℝ := by
  classical
  have hne : (Finset.univ.filter
      (fun k ↦ k ∈ minimalOptimalModelSet params models S₀)).Nonempty := by
    obtain ⟨k, hk⟩ := minimalOptimalModelSet_nonempty params models S₀
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
  exact (Finset.univ.filter (fun k ↦ k ∈ minimalOptimalModelSet params models S₀)).inf' hne
    (fun k ↦ a k n)

lemma minOptimalPenalty_le_of_mem {p q_max m : ℕ} [NeZero m]
    (params : FactorClassParams) (models : Fin m → FactorModelSpec p q_max)
    (S₀ : Matrix (Fin p) (Fin p) ℝ) (a : Fin m → ℕ → ℝ) (n : ℕ) {k : Fin m}
    (hk : k ∈ minimalOptimalModelSet params models S₀) :
    minOptimalPenalty params models S₀ a n ≤ a k n := by
  classical
  unfold minOptimalPenalty
  exact Finset.inf'_le (fun j ↦ a j n) (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)

lemma exists_mem_minimalOptimalModelSet_eq_minOptimalPenalty {p q_max m : ℕ} [NeZero m]
    (params : FactorClassParams) (models : Fin m → FactorModelSpec p q_max)
    (S₀ : Matrix (Fin p) (Fin p) ℝ) (a : Fin m → ℕ → ℝ) (n : ℕ) :
    ∃ k ∈ minimalOptimalModelSet params models S₀,
      a k n = minOptimalPenalty params models S₀ a n := by
  classical
  have hne : (Finset.univ.filter
      (fun k ↦ k ∈ minimalOptimalModelSet params models S₀)).Nonempty := by
    obtain ⟨k, hk⟩ := minimalOptimalModelSet_nonempty params models S₀
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
  obtain ⟨k, hk, hmin⟩ := Finset.exists_mem_eq_inf' hne (fun j ↦ a j n)
  rw [Finset.mem_filter] at hk
  refine ⟨k, hk.2, ?_⟩
  simpa [minOptimalPenalty] using hmin.symm

/-- Penalty conditions `(P1)`–`(P3)` of Theorem `thm:main`:
- `(P1)` `a_{k,n} / n → 0` for every `k ∈ Fin m`.
- `(P2)` `a_{k,n} - a_n^* → ∞` for every exact overfit `k ∈ K_*` with `q_k > q_*`.
- `(P3)` `log (log n) / (a_{k,n} - a_n^*) → 0` for every exact overfit `k ∈ K_*` with
  `q_k > q_*`. -/
structure PenaltyConditions {p q_max m : ℕ} [NeZero m]
    (params : FactorClassParams) (models : Fin m → FactorModelSpec p q_max)
    (S₀ : Matrix (Fin p) (Fin p) ℝ) (a : Fin m → ℕ → ℝ) : Prop where
  /-- `(P1)`: `a_{k,n} = o(n)` for every `k ∈ Fin m`. -/
  sublinear : ∀ k : Fin m, Tendsto (fun n : ℕ ↦ a k n / (n : ℝ)) atTop (nhds 0)
  /-- `(P2)`: `a_{k,n} - a_n^* → ∞` for every `k ∈ K_*` with `q_k > q_*`. -/
  gapTendstoAtTop : ∀ k ∈ optimalModelSet params models S₀,
    pseudoTrueOrder params models S₀ < (models k).q →
      Tendsto (fun n : ℕ ↦ a k n - minOptimalPenalty params models S₀ a n) atTop atTop
  /-- `(P3)`: `log (log n) / (a_{k,n} - a_n^*) → 0` for every `k ∈ K_*` with `q_k > q_*`. -/
  logLogDominated : ∀ k ∈ optimalModelSet params models S₀,
    pseudoTrueOrder params models S₀ < (models k).q →
      Tendsto (fun n : ℕ ↦
        Real.log (Real.log (n : ℝ)) / (a k n - minOptimalPenalty params models S₀ a n))
        atTop (nhds 0)

/-! ### 7. Conventional Complexity Assignments and Information-Criterion Penalties -/

/-- Conventional dense exploratory covariance complexity weight
`d_{q,full,diag} = p q - q(q - 1)/2 + p` and `d_{q,full,sph} = p q - q(q - 1)/2 + 1`. -/
noncomputable def denseComplexity (p q : ℕ) : ErrorCovType → ℝ
  | .diag => (p * q : ℝ) - (q * (q - 1) : ℕ) / 2 + (p : ℝ)
  | .sph => (p * q : ℝ) - (q * (q - 1) : ℕ) / 2 + 1

@[simp]
lemma denseComplexity_diag (p q : ℕ) :
    denseComplexity p q .diag = (p * q : ℝ) - (q * (q - 1) : ℕ) / 2 + (p : ℝ) := by
  unfold denseComplexity
  rfl

@[simp]
lemma denseComplexity_sph (p q : ℕ) :
    denseComplexity p q .sph = (p * q : ℝ) - (q * (q - 1) : ℕ) / 2 + 1 := by
  unfold denseComplexity
  rfl

/-- Raw support-count covariance complexity weight
`d(q, E, diag) = |E| + p` and `d(q, E, sph) = |E| + 1`. -/
def rawSupportComplexity (p supportCard : ℕ) : ErrorCovType → ℝ
  | .diag => (supportCard : ℝ) + (p : ℝ)
  | .sph => (supportCard : ℝ) + 1

@[simp]
lemma rawSupportComplexity_diag (p supportCard : ℕ) :
    rawSupportComplexity p supportCard .diag = (supportCard : ℝ) + (p : ℝ) := by
  unfold rawSupportComplexity
  rfl

@[simp]
lemma rawSupportComplexity_sph (p supportCard : ℕ) :
    rawSupportComplexity p supportCard .sph = (supportCard : ℝ) + 1 := by
  unfold rawSupportComplexity
  rfl

/-- Standard BIC penalty `a_{k,n} = (1 / 2) d_k log n`. -/
noncomputable def bicPenalty {m : ℕ} (d : Fin m → ℝ) (k : Fin m) (n : ℕ) : ℝ :=
  (1 / 2) * d k * Real.log (n : ℝ)

lemma bicPenalty_def {m : ℕ} (d : Fin m → ℝ) (k : Fin m) (n : ℕ) :
    bicPenalty d k n = (1 / 2) * d k * Real.log (n : ℝ) := by
  unfold bicPenalty
  rfl

/-- Bozdogan's consistent AIC (CAIC) penalty `a_{k,n} = (1 / 2) d_k (log n + 1)`. -/
noncomputable def caicPenalty {m : ℕ} (d : Fin m → ℝ) (k : Fin m) (n : ℕ) : ℝ :=
  (1 / 2) * d k * (Real.log (n : ℝ) + 1)

lemma caicPenalty_def {m : ℕ} (d : Fin m → ℝ) (k : Fin m) (n : ℕ) :
    caicPenalty d k n = (1 / 2) * d k * (Real.log (n : ℝ) + 1) := by
  unfold caicPenalty
  rfl

/-- Haughton's BIC* (HBIC) penalty `a_{k,n} = (1 / 2) d_k log(n / (2π))`. -/
noncomputable def hbicPenalty {m : ℕ} (d : Fin m → ℝ) (k : Fin m) (n : ℕ) : ℝ :=
  (1 / 2) * d k * Real.log ((n : ℝ) / (2 * Real.pi))

lemma hbicPenalty_def {m : ℕ} (d : Fin m → ℝ) (k : Fin m) (n : ℕ) :
    hbicPenalty d k n = (1 / 2) * d k * Real.log ((n : ℝ) / (2 * Real.pi)) := by
  unfold hbicPenalty
  rfl

/-- Sclove's sample-size adjusted BIC penalty `a_{k,n} = (1 / 2) d_k log((n + 2) / 24)`. -/
noncomputable def scloveBicPenalty {m : ℕ} (d : Fin m → ℝ) (k : Fin m) (n : ℕ) : ℝ :=
  (1 / 2) * d k * Real.log (((n : ℝ) + 2) / 24)

lemma scloveBicPenalty_def {m : ℕ} (d : Fin m → ℝ) (k : Fin m) (n : ℕ) :
    scloveBicPenalty d k n = (1 / 2) * d k * Real.log (((n : ℝ) + 2) / 24) := by
  unfold scloveBicPenalty
  rfl

/-- Power-logarithmic penalty `a_{k,n} = d_k (log n)^α`. -/
noncomputable def powerLogPenalty {m : ℕ} (d : Fin m → ℝ) (α : ℝ) (k : Fin m) (n : ℕ) : ℝ :=
  d k * Real.log (n : ℝ) ^ α

lemma powerLogPenalty_def {m : ℕ} (d : Fin m → ℝ) (α : ℝ) (k : Fin m) (n : ℕ) :
    powerLogPenalty d α k n = d k * Real.log (n : ℝ) ^ α := by
  unfold powerLogPenalty
  rfl

/-- Akaike information criterion (AIC) penalty `a_{k,n} = d_k` (Sections 3.3 and 4.5). -/
def aicPenalty {m : ℕ} (d : Fin m → ℝ) (k : Fin m) (_n : ℕ) : ℝ :=
  d k

lemma aicPenalty_def {m : ℕ} (d : Fin m → ℝ) (k : Fin m) (n : ℕ) :
    aicPenalty d k n = d k := by
  unfold aicPenalty
  rfl

/-- Hannan–Quinn-type penalty `a_{k,n} = d_k log(log n)` (Section 3.3). -/
noncomputable def hqPenalty {m : ℕ} (d : Fin m → ℝ) (k : Fin m) (n : ℕ) : ℝ :=
  d k * Real.log (Real.log (n : ℝ))

lemma hqPenalty_def {m : ℕ} (d : Fin m → ℝ) (k : Fin m) (n : ℕ) :
    hqPenalty d k n = d k * Real.log (Real.log (n : ℝ)) := by
  unfold hqPenalty
  rfl

/-- Asymptotic growth conditions on a deterministic rate sequence `(b_n)_{n ≥ 1}` for separable
penalties `a_{k,n} = b_n c_k` (Corollary `cor:separable`):
`b_n → ∞`, `b_n / n → 0`, and `log(log n) / b_n → 0`. -/
structure SeparablePenaltyRates (b : ℕ → ℝ) : Prop where
  /-- Divergence `b_n → ∞`. -/
  tendstoAtTop : Tendsto b atTop atTop
  /-- Sublinearity `b_n = o(n)`. -/
  sublinear : Tendsto (fun n : ℕ ↦ b n / (n : ℝ)) atTop (nhds 0)
  /-- Domination of iterated logarithm `log(log n) / b_n → 0`. -/
  logLogDominated : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ)) / b n) atTop (nhds 0)

end Papers.arxiv_2604_07998
