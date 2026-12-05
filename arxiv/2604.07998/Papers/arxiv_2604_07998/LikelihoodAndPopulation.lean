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

public import PaperLib.Analysis.Matrix.LogDetDivergence.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Papers.arxiv_2604_07998.Defs

import PaperLib.Analysis.Matrix.HermitianInverse

/-!
# Profiled Likelihood, Population KL Criterion, Correct Specification, and Singular Geometry

This module formalizes Proposition `prop:profile` (exact profiling over the unknown mean vector),
Section 2.4 & Appendix A.2.1 (connection between the population criterion `Q(Σ)`, full risk
`Γ(μ, Σ)`, and Gaussian Kullback–Leibler / log-determinant divergence), Remarks `rem:correctspecial`
and `rem:M3auto` (automatic `(M2)` and `(M3)` under correct specification), and the Section 4.2
local singular geometry identities from Nguyen and Hirose (`arXiv:2604.07998`).

## Main declarations

- `Papers.arxiv_2604_07998.sum_sub_sampleMean_eq_zero`,
  `Papers.arxiv_2604_07998.sum_quadForm_inv_eq_add_mean`,
  `Papers.arxiv_2604_07998.sum_quadForm_inv_eq_mul_trace_sampleCov`,
  `Papers.arxiv_2604_07998.gaussianLogLik_sampleMean_eq_profiledLogLik`,
  `Papers.arxiv_2604_07998.gaussianLogLik_le_profiledLogLik`,
  `Papers.arxiv_2604_07998.gaussianLogLik_eq_profiledLogLik_iff`: Proposition `prop:profile`.
- `Papers.arxiv_2604_07998.popCriterion_eq_neg_half_logDetDiv`,
  `Papers.arxiv_2604_07998.popCriterion_le_self`,
  `Papers.arxiv_2604_07998.popCriterion_eq_self_iff`,
  `Papers.arxiv_2604_07998.popFullRisk_le_popCriterion`,
  `Papers.arxiv_2604_07998.popFullRisk_eq_popCriterion_iff`,
  `Papers.arxiv_2604_07998.integral_oneObsLogLik_eq_popFullRisk`: Section 2.4 & Appendix A.2.1.
- `Papers.arxiv_2604_07998.maxPseudoTrueValue_eq_of_mem_covClass`,
  `Papers.arxiv_2604_07998.pseudoTrueSet_eq_singleton_of_mem_covClass`,
  `Papers.arxiv_2604_07998.pseudoTrueOrder_eq_inf_of_exists_mem_covClass`,
  `Papers.arxiv_2604_07998.exists_quadMargin_at_self`:
  Remarks `rem:correctspecial` & `rem:M3auto`.
- `Papers.arxiv_2604_07998.factorPerturbation_sub`,
  `Papers.arxiv_2604_07998.diagonalRedundantFactor_eq`: Section 4.2 local singular geometry.

## Source correspondence

- Section 2.3 (`prop:profile`), Appendix A.1.2: `sum_sub_sampleMean_eq_zero`,
  `sum_quadForm_inv_eq_add_mean`, `sum_quadForm_inv_eq_mul_trace_sampleCov`,
  `gaussianLogLik_sampleMean_eq_profiledLogLik`, `gaussianLogLik_le_profiledLogLik`,
  `gaussianLogLik_eq_profiledLogLik_iff`.
- Section 2.4 (`rem:correctspecial`), Section 2.5 (`rem:M3auto`), Appendix A.2.1:
  `popCriterion_eq_neg_half_logDetDiv`, `popCriterion_le_self`, `popCriterion_eq_self_iff`,
  `popFullRisk_le_popCriterion`, `popFullRisk_eq_popCriterion_iff`,
  `integral_oneObsLogLik_eq_popFullRisk`, `maxPseudoTrueValue_eq_of_mem_covClass`,
  `pseudoTrueSet_eq_singleton_of_mem_covClass`, `pseudoTrueOrder_eq_inf_of_exists_mem_covClass`,
  `exists_quadMargin_at_self`.
- Section 4.2: `factorPerturbation_sub`, `diagonalRedundantFactor_eq`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2604_07998

/-! ### 1. Exact Mean Profiling (Proposition `prop:profile`) -/

section MeanProfiling

variable {Ω : Type*} {p : ℕ}

private lemma dotProduct_mulVec_symm {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.IsSymm)
    (u v : Fin p → ℝ) :
    dotProduct u (A *ᵥ v) = dotProduct v (A *ᵥ u) := by
  calc
    dotProduct u (A *ᵥ v) = dotProduct (u ᵥ* A) v := Matrix.dotProduct_mulVec u A v
    _ = dotProduct (Aᵀ *ᵥ u) v := by rw [Matrix.mulVec_transpose]
    _ = dotProduct (A *ᵥ u) v := by rw [hA.eq]
    _ = dotProduct v (A *ᵥ u) := dotProduct_comm _ _

private lemma dotProduct_mulVec_add_add {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.IsSymm)
    (u v : Fin p → ℝ) :
    dotProduct (u + v) (A *ᵥ (u + v)) =
      dotProduct u (A *ᵥ u) + 2 * dotProduct v (A *ᵥ u) + dotProduct v (A *ᵥ v) := by
  rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
    dotProduct_mulVec_symm hA u v]
  ring

private lemma dotProduct_mulVec_pos_of_posDef {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosDef)
    {v : Fin p → ℝ} (hv : v ≠ 0) :
    0 < dotProduct v (A *ᵥ v) := by
  simpa only [star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.mp hA).2 hv

private lemma dotProduct_mulVec_nonneg_of_posDef {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosDef)
    (v : Fin p → ℝ) :
    0 ≤ dotProduct v (A *ᵥ v) := by
  by_cases hv : v = 0
  · simp [hv]
  · exact (dotProduct_mulVec_pos_of_posDef hA hv).le

/-- The sum of deviations from the sample mean `∑_{t < n} (X_t - X̄_n)` vanishes for `n ≠ 0`. -/
theorem sum_sub_sampleMean_eq_zero (X : ℕ → Ω → EuclideanSpace ℝ (Fin p)) {n : ℕ} (hn : n ≠ 0)
    (ω : Ω) :
    ∑ t ∈ Finset.range n, (X t ω - sampleMean X n ω) = 0 := by
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    ← Nat.cast_smul_eq_nsmul ℝ, sampleMean_def, smul_smul, mul_inv_cancel₀ hnr, one_smul, sub_self]

/-- Quadratic expansion around the sample mean: for symmetric `S` and `n ≠ 0`,
`∑_{t < n} (X_t - μ)ᵀ S⁻¹ (X_t - μ) = ∑_{t < n} (X_t - X̄_n)ᵀ S⁻¹ (X_t - X̄_n) +
  n (μ - X̄_n)ᵀ S⁻¹ (μ - X̄_n)`. -/
theorem sum_quadForm_inv_eq_add_mean (X : ℕ → Ω → EuclideanSpace ℝ (Fin p)) {n : ℕ} (hn : n ≠ 0)
    (ω : Ω) (μ : EuclideanSpace ℝ (Fin p)) {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.IsSymm) :
    ∑ t ∈ Finset.range n, dotProduct (X t ω - μ).ofLp (S⁻¹ *ᵥ (X t ω - μ).ofLp) =
      ∑ t ∈ Finset.range n,
        dotProduct (X t ω - sampleMean X n ω).ofLp
          (S⁻¹ *ᵥ (X t ω - sampleMean X n ω).ofLp) +
      (n : ℝ) * dotProduct (sampleMean X n ω - μ).ofLp
        (S⁻¹ *ᵥ (sampleMean X n ω - μ).ofLp) := by
  have hinv_symm : S⁻¹.IsSymm := hS.inv
  have h_decomp : ∀ t : ℕ,
      (X t ω - μ).ofLp = (X t ω - sampleMean X n ω).ofLp + (sampleMean X n ω - μ).ofLp := by
    intro t
    have : X t ω - μ = (X t ω - sampleMean X n ω) + (sampleMean X n ω - μ) := by abel
    rw [this, WithLp.ofLp_add]
  simp_rw [h_decomp, dotProduct_mulVec_add_add hinv_symm, Finset.sum_add_distrib]
  have h_cross :
      ∑ t ∈ Finset.range n,
        2 * dotProduct (sampleMean X n ω - μ).ofLp
          (S⁻¹ *ᵥ (X t ω - sampleMean X n ω).ofLp) = 0 := by
    rw [← Finset.mul_sum]
    have hsum0 : ∑ t ∈ Finset.range n, (X t ω - sampleMean X n ω).ofLp = 0 := by
      have h0 := congrArg WithLp.ofLp (sum_sub_sampleMean_eq_zero X hn ω)
      simpa using h0
    have hdot :
        ∑ t ∈ Finset.range n,
          dotProduct (sampleMean X n ω - μ).ofLp
            (S⁻¹ *ᵥ (X t ω - sampleMean X n ω).ofLp) =
        dotProduct (sampleMean X n ω - μ).ofLp
          (S⁻¹ *ᵥ ∑ t ∈ Finset.range n, (X t ω - sampleMean X n ω).ofLp) := by
      rw [Matrix.mulVec_sum, dotProduct_sum]
    rw [hdot, hsum0, Matrix.mulVec_zero, dotProduct_zero, mul_zero]
  rw [h_cross, add_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Trace identity relating the sample-mean quadratic form to the sample covariance matrix:
`∑_{t < n} (X_t - X̄_n)ᵀ S⁻¹ (X_t - X̄_n) = n * tr(S_n S⁻¹)` for `n ≠ 0`. -/
theorem sum_quadForm_inv_eq_mul_trace_sampleCov (X : ℕ → Ω → EuclideanSpace ℝ (Fin p))
    {n : ℕ} (hn : n ≠ 0) (ω : Ω) (S : Matrix (Fin p) (Fin p) ℝ) :
    ∑ t ∈ Finset.range n,
      dotProduct (X t ω - sampleMean X n ω).ofLp
        (S⁻¹ *ᵥ (X t ω - sampleMean X n ω).ofLp) =
      (n : ℝ) * (sampleCov X n ω * S⁻¹).trace := by
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [sampleCov_def, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ hnr, one_mul, Matrix.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    dotProduct, Matrix.mulVec]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- At `μ = X̄_n` (`n ≠ 0`), `ℓ_n(X̄_n, Σ) = ℓ̃_n(Σ)`. -/
theorem gaussianLogLik_sampleMean_eq_profiledLogLik (X : ℕ → Ω → EuclideanSpace ℝ (Fin p))
    {n : ℕ} (hn : n ≠ 0) (ω : Ω) (S : Matrix (Fin p) (Fin p) ℝ) :
    gaussianLogLik X n ω (sampleMean X n ω) S = profiledLogLik X n ω S := by
  rw [gaussianLogLik_def, profiledLogLik_def, sum_quadForm_inv_eq_mul_trace_sampleCov X hn ω S]
  ring

/-- **Proposition `prop:profile` (upper bound)**: for every `S ∈ 𝕊_{++}^p` and `n ≥ 1`,
`ℓ_n(μ, S) ≤ ℓ̃_n(S)` for all `μ ∈ ℝ^p`. -/
theorem gaussianLogLik_le_profiledLogLik (X : ℕ → Ω → EuclideanSpace ℝ (Fin p))
    {n : ℕ} (hn : 1 ≤ n) (ω : Ω) (μ : EuclideanSpace ℝ (Fin p))
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) :
    gaussianLogLik X n ω μ S ≤ profiledLogLik X n ω S := by
  have hn0 : n ≠ 0 := by omega
  have hS_symm : S.IsSymm := hS.isHermitian
  have hS_inv_pos : S⁻¹.PosDef := Matrix.posDef_inv_iff.mpr hS
  rw [gaussianLogLik_def, sum_quadForm_inv_eq_add_mean X hn0 ω μ hS_symm,
    sum_quadForm_inv_eq_mul_trace_sampleCov X hn0 ω S, profiledLogLik_def]
  have h_quad_nn :
      0 ≤ (n : ℝ) * dotProduct (sampleMean X n ω - μ).ofLp
        (S⁻¹ *ᵥ (sampleMean X n ω - μ).ofLp) :=
    mul_nonneg (Nat.cast_nonneg n) (dotProduct_mulVec_nonneg_of_posDef hS_inv_pos _)
  linarith

/-- **Proposition `prop:profile` (uniqueness of maximizer)**: for every `S ∈ 𝕊_{++}^p` and `n ≥ 1`,
`ℓ_n(μ, S) = ℓ̃_n(S)` if and only if `μ = X̄_n`. -/
theorem gaussianLogLik_eq_profiledLogLik_iff (X : ℕ → Ω → EuclideanSpace ℝ (Fin p))
    {n : ℕ} (hn : 1 ≤ n) (ω : Ω) (μ : EuclideanSpace ℝ (Fin p))
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) :
    gaussianLogLik X n ω μ S = profiledLogLik X n ω S ↔ μ = sampleMean X n ω := by
  refine ⟨fun heq ↦ ?_, fun hμ ↦ hμ ▸ gaussianLogLik_sampleMean_eq_profiledLogLik X (by omega) ω S⟩
  have hn0 : n ≠ 0 := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hS_symm : S.IsSymm := hS.isHermitian
  have hS_inv_pos : S⁻¹.PosDef := Matrix.posDef_inv_iff.mpr hS
  rw [gaussianLogLik_def, sum_quadForm_inv_eq_add_mean X hn0 ω μ hS_symm,
    sum_quadForm_inv_eq_mul_trace_sampleCov X hn0 ω S, profiledLogLik_def] at heq
  have h_quad_zero :
      dotProduct (sampleMean X n ω - μ).ofLp (S⁻¹ *ᵥ (sampleMean X n ω - μ).ofLp) = 0 := by
    have hmul :
        (n : ℝ) * dotProduct (sampleMean X n ω - μ).ofLp
          (S⁻¹ *ᵥ (sampleMean X n ω - μ).ofLp) = 0 := by
      linarith
    exact (mul_eq_zero.mp hmul).resolve_left hn_pos.ne'
  have hv0 : (sampleMean X n ω - μ).ofLp = 0 := by
    by_contra hv
    exact (dotProduct_mulVec_pos_of_posDef hS_inv_pos hv).ne' h_quad_zero
  have hsub0 : sampleMean X n ω - μ = 0 := WithLp.ofLp_injective 2 hv0
  exact (sub_eq_zero.mp hsub0).symm

end MeanProfiling

/-! ### 2. Population Criterion, KL Divergence, and Correct Specification -/

section PopulationAndCorrectSpec

open PaperLib

variable {p : ℕ}

/-- Identity expressing the population criterion `Q(Σ)` in terms of `Matrix.logDetDiv Σ_0 Σ`:
`Q(Σ) = -(1 / 2) logDetDiv Σ_0 Σ - (1 / 2) (log det Σ_0 + p)`. -/
theorem popCriterion_eq_neg_half_logDetDiv {S₀ S : Matrix (Fin p) (Fin p) ℝ}
    (hS₀ : S₀.PosDef) (hS : S.PosDef) :
    popCriterion S₀ S =
      -(1 / 2) * Matrix.logDetDiv S₀ S - (1 / 2) * (Real.log S₀.det + (p : ℝ)) := by
  rw [popCriterion_def, PaperLib.Matrix.PosDef.logDetDiv_eq_sub_log_det hS₀ hS]
  simp only [RCLike.re_to_real, Fintype.card_fin]
  ring

/-- `Q(Σ) ≤ Q(Σ_0)` for every `Σ ∈ 𝕊_{++}^p`. -/
theorem popCriterion_le_self {S₀ S : Matrix (Fin p) (Fin p) ℝ}
    (hS₀ : S₀.PosDef) (hS : S.PosDef) :
    popCriterion S₀ S ≤ popCriterion S₀ S₀ := by
  rw [popCriterion_eq_neg_half_logDetDiv hS₀ hS, popCriterion_eq_neg_half_logDetDiv hS₀ hS₀,
    PaperLib.Matrix.PosDef.logDetDiv_self hS₀]
  have hnonneg : 0 ≤ Matrix.logDetDiv S₀ S := PaperLib.Matrix.PosDef.logDetDiv_nonneg hS₀ hS
  linarith

/-- `Q(Σ) = Q(Σ_0)` if and only if `Σ = Σ_0` for `Σ, Σ_0 ∈ 𝕊_{++}^p`. -/
theorem popCriterion_eq_self_iff {S₀ S : Matrix (Fin p) (Fin p) ℝ}
    (hS₀ : S₀.PosDef) (hS : S.PosDef) :
    popCriterion S₀ S = popCriterion S₀ S₀ ↔ S = S₀ := by
  rw [popCriterion_eq_neg_half_logDetDiv hS₀ hS, popCriterion_eq_neg_half_logDetDiv hS₀ hS₀,
    PaperLib.Matrix.PosDef.logDetDiv_self hS₀]
  constructor
  · intro h
    have h0 : Matrix.logDetDiv S₀ S = 0 := by linarith
    exact ((PaperLib.Matrix.PosDef.logDetDiv_eq_zero_iff hS₀ hS).mp h0).symm
  · rintro rfl
    simp [PaperLib.Matrix.PosDef.logDetDiv_self hS]

/-- Population full risk `Γ(μ, Σ) ≤ Q(Σ)` for every `Σ ∈ 𝕊_{++}^p` and `μ ∈ ℝ^p`. -/
theorem popFullRisk_le_popCriterion (μ₀ : EuclideanSpace ℝ (Fin p))
    {S₀ S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) (μ : EuclideanSpace ℝ (Fin p)) :
    popFullRisk μ₀ S₀ μ S ≤ popCriterion S₀ S := by
  rw [popFullRisk_def, popCriterion_def]
  have hnn : 0 ≤ dotProduct (μ - μ₀).ofLp (S⁻¹ *ᵥ (μ - μ₀).ofLp) :=
    dotProduct_mulVec_nonneg_of_posDef (Matrix.posDef_inv_iff.mpr hS) _
  linarith

/-- `Γ(μ, Σ) = Q(Σ)` if and only if `μ = μ_0` for `Σ ∈ 𝕊_{++}^p`. -/
theorem popFullRisk_eq_popCriterion_iff (μ₀ : EuclideanSpace ℝ (Fin p))
    {S₀ S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) (μ : EuclideanSpace ℝ (Fin p)) :
    popFullRisk μ₀ S₀ μ S = popCriterion S₀ S ↔ μ = μ₀ := by
  rw [popFullRisk_def, popCriterion_def]
  have hS_inv : S⁻¹.PosDef := Matrix.posDef_inv_iff.mpr hS
  constructor
  · intro heq
    have h0 : dotProduct (μ - μ₀).ofLp (S⁻¹ *ᵥ (μ - μ₀).ofLp) = 0 := by linarith
    have hv0 : (μ - μ₀).ofLp = 0 := by
      by_contra hv
      exact (dotProduct_mulVec_pos_of_posDef hS_inv hv).ne' h0
    exact sub_eq_zero.mp (WithLp.ofLp_injective 2 hv0)
  · rintro rfl
    simp

/-- Appendix A.2.1: Expected one-observation log-likelihood equals `Γ(μ, Σ)`. -/
theorem integral_oneObsLogLik_eq_popFullRisk {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace (EuclideanSpace ℝ (Fin p))] [OpensMeasurableSpace (EuclideanSpace ℝ (Fin p))]
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin p)} (hmeas : Measurable (X 0))
    (hL2 : Integrable (fun ω ↦ ‖X 0 ω‖ ^ 2) P)
    {μ₀ : EuclideanSpace ℝ (Fin p)} (hmean : ∫ ω, X 0 ω ∂P = μ₀)
    {S₀ : Matrix (Fin p) (Fin p) ℝ}
    (hcov : ∀ i j : Fin p, ∫ ω, (X 0 ω i - μ₀ i) * (X 0 ω j - μ₀ j) ∂P = S₀ i j)
    (μ : EuclideanSpace ℝ (Fin p)) (S : Matrix (Fin p) (Fin p) ℝ) :
    ∫ ω, gaussianLogLik X 1 ω μ S ∂P = popFullRisk μ₀ S₀ μ S := by
  have hcoord_cont : ∀ i : Fin p, Continuous (fun x : EuclideanSpace ℝ (Fin p) ↦ x i) :=
    fun i ↦ (continuous_apply i).comp (PiLp.continuous_ofLp 2 (fun _ : Fin p ↦ ℝ))
  have hcoord_L2 : ∀ i : Fin p, Integrable (fun ω ↦ (X 0 ω i) ^ 2) P := by
    intro i
    refine hL2.mono' (((hcoord_cont i).measurable.pow_const 2).comp_aemeasurable
      hmeas.aemeasurable).aestronglyMeasurable ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_sq]
    have hi : |X 0 ω i| ≤ ‖X 0 ω‖ := PiLp.norm_apply_le (X 0 ω) i
    calc
      (X 0 ω i) ^ 2 = |X 0 ω i| ^ 2 := (sq_abs _).symm
      _ ≤ ‖X 0 ω‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hi 2
  have hcoord_int : ∀ i : Fin p, Integrable (fun ω ↦ X 0 ω i) P := by
    intro i
    have hdom : Integrable (fun ω ↦ (X 0 ω i) ^ 2 + 1) P :=
      (hcoord_L2 i).add (integrable_const 1)
    refine hdom.mono'
      ((hcoord_cont i).measurable.comp_aemeasurable hmeas.aemeasurable).aestronglyMeasurable ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs]
    nlinarith [sq_nonneg (|X 0 ω i| - 1), sq_abs (X 0 ω i)]
  have hmean_coord : ∀ i : Fin p, ∫ ω, X 0 ω i ∂P = μ₀ i := by
    intro i
    let L : EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ :=
      { toLinearMap :=
          { toFun := fun x ↦ x i
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
        cont := hcoord_cont i }
    have hX_int : Integrable (X 0) P := by
      have hdom : Integrable (fun ω ↦ ‖X 0 ω‖ ^ 2 + 1) P := hL2.add (integrable_const 1)
      refine hdom.mono' hmeas.aestronglyMeasurable ?_
      filter_upwards with ω
      nlinarith [sq_nonneg (‖X 0 ω‖ - 1)]
    calc
      ∫ ω, X 0 ω i ∂P = ∫ ω, L (X 0 ω) ∂P := rfl
      _ = L (∫ ω, X 0 ω ∂P) := L.integral_comp_comm hX_int
      _ = μ₀ i := by rw [hmean]; rfl
  have hprod_int : ∀ i j : Fin p,
      Integrable (fun ω ↦ (X 0 ω i - μ₀ i) * (X 0 ω j - μ₀ j)) P := by
    intro i j
    have hYi : Integrable (fun ω ↦ (X 0 ω i - μ₀ i) ^ 2) P := by
      have h_eq : (fun ω ↦ (X 0 ω i - μ₀ i) ^ 2) =
          fun ω ↦ (X 0 ω i) ^ 2 - 2 * μ₀ i * X 0 ω i + μ₀ i ^ 2 := by
        ext ω; ring
      rw [h_eq]
      exact ((hcoord_L2 i).sub ((hcoord_int i).const_mul _)).add (integrable_const _)
    have hYj : Integrable (fun ω ↦ (X 0 ω j - μ₀ j) ^ 2) P := by
      have h_eq : (fun ω ↦ (X 0 ω j - μ₀ j) ^ 2) =
          fun ω ↦ (X 0 ω j) ^ 2 - 2 * μ₀ j * X 0 ω j + μ₀ j ^ 2 := by
        ext ω; ring
      rw [h_eq]
      exact ((hcoord_L2 j).sub ((hcoord_int j).const_mul _)).add (integrable_const _)
    have hmeas_ij : AEStronglyMeasurable
        (fun ω ↦ (X 0 ω i - μ₀ i) * (X 0 ω j - μ₀ j)) P :=
      ((((hcoord_cont i).sub continuous_const).measurable.comp_aemeasurable
          hmeas.aemeasurable).mul
        (((hcoord_cont j).sub continuous_const).measurable.comp_aemeasurable
          hmeas.aemeasurable)).aestronglyMeasurable
    refine (hYi.add hYj).mono' hmeas_ij ?_
    filter_upwards with ω
    rw [Pi.add_apply, Real.norm_eq_abs, abs_mul]
    nlinarith [sq_nonneg (|X 0 ω i - μ₀ i| - |X 0 ω j - μ₀ j|),
      sq_abs (X 0 ω i - μ₀ i), sq_abs (X 0 ω j - μ₀ j)]
  have h_term_int : ∀ i j : Fin p,
      Integrable (fun ω ↦ (X 0 ω - μ).ofLp i * (S⁻¹ i j * (X 0 ω - μ).ofLp j)) P := by
    intro i j
    have h_eq : (fun ω ↦ (X 0 ω - μ).ofLp i * (S⁻¹ i j * (X 0 ω - μ).ofLp j)) =
        fun ω ↦ S⁻¹ i j * ((X 0 ω i - μ₀ i) * (X 0 ω j - μ₀ j) +
          (μ₀ i - μ i) * (X 0 ω j - μ₀ j) +
          (X 0 ω i - μ₀ i) * (μ₀ j - μ j) +
          (μ₀ i - μ i) * (μ₀ j - μ j)) := by
      ext ω
      simp only [WithLp.ofLp_sub, Pi.sub_apply]
      ring
    rw [h_eq]
    exact ((((hprod_int i j).add (((hcoord_int j).sub (integrable_const _)).const_mul _)).add
      (((hcoord_int i).sub (integrable_const _)).mul_const _)).add (integrable_const _)).const_mul _
  have hint_sum : ∀ (s : Finset (Fin p)) (f : Fin p → Ω → ℝ),
      (∀ i ∈ s, Integrable (f i) P) → Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _ _
      simp
    | @insert a s ha ih =>
      intro f hf
      have h1 : Integrable (f a) P := hf a (Finset.mem_insert_self a s)
      have hf' : ∀ i ∈ s, Integrable (f i) P := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
        ext ω
        exact Finset.sum_insert ha
      rw [heq]
      exact h1.add (ih f hf')
  have hint_eq_sum : ∀ (s : Finset (Fin p)) (f : Fin p → Ω → ℝ),
      (∀ i ∈ s, Integrable (f i) P) → ∫ ω, ∑ i ∈ s, f i ω ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _ _
      simp
    | @insert a s ha ih =>
      intro f hf
      have h1 : Integrable (f a) P := hf a (Finset.mem_insert_self a s)
      have hf' : ∀ i ∈ s, Integrable (f i) P := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
        ext ω
        exact Finset.sum_insert ha
      rw [heq, integral_add h1 (hint_sum s f hf'), Finset.sum_insert ha, ih f hf']
  have h_quad_int :
      Integrable (fun ω ↦ dotProduct (X 0 ω - μ).ofLp (S⁻¹ *ᵥ (X 0 ω - μ).ofLp)) P := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact hint_sum Finset.univ _ fun i _ ↦ hint_sum Finset.univ _ fun j _ ↦ h_term_int i j
  have h_quad_eq :
      ∫ ω, dotProduct (X 0 ω - μ).ofLp (S⁻¹ *ᵥ (X 0 ω - μ).ofLp) ∂P =
        (S₀ * S⁻¹).trace + dotProduct (μ - μ₀).ofLp (S⁻¹ *ᵥ (μ - μ₀).ofLp) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Matrix.trace, Matrix.diag_apply,
      Matrix.mul_apply]
    rw [hint_eq_sum Finset.univ _ fun i _ ↦ hint_sum Finset.univ _ fun j _ ↦ h_term_int i j]
    rw [Finset.sum_comm]
    have h_inner : ∀ i : Fin p,
        ∫ ω, ∑ j : Fin p, (X 0 ω - μ).ofLp i * (S⁻¹ i j * (X 0 ω - μ).ofLp j) ∂P =
          ∑ j : Fin p, ∫ ω, (X 0 ω - μ).ofLp i * (S⁻¹ i j * (X 0 ω - μ).ofLp j) ∂P :=
      fun i ↦ hint_eq_sum Finset.univ _ fun j _ ↦ h_term_int i j
    simp_rw [h_inner]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcov_ji : ∫ ω, (X 0 ω j - μ₀ j) * (X 0 ω i - μ₀ i) ∂P = S₀ i j := by
      simp_rw [mul_comm (X 0 _ j - μ₀ j) (X 0 _ i - μ₀ i)]
      exact hcov i j
    have ht1 : Integrable (fun ω ↦ (X 0 ω j - μ₀ j) * (X 0 ω i - μ₀ i)) P := hprod_int j i
    have ht2 : Integrable (fun ω ↦ (μ₀ j - μ j) * (X 0 ω i - μ₀ i)) P :=
      ((hcoord_int i).sub (integrable_const _)).const_mul _
    have ht3 : Integrable (fun ω ↦ (X 0 ω j - μ₀ j) * (μ₀ i - μ i)) P :=
      ((hcoord_int j).sub (integrable_const _)).mul_const _
    have ht4 : Integrable (fun ω ↦ (μ₀ j - μ j) * (μ₀ i - μ i)) P := integrable_const _
    have h12 : Integrable (fun ω ↦
        (X 0 ω j - μ₀ j) * (X 0 ω i - μ₀ i) + (μ₀ j - μ j) * (X 0 ω i - μ₀ i)) P :=
      ht1.add ht2
    have h123 : Integrable (fun ω ↦
        ((X 0 ω j - μ₀ j) * (X 0 ω i - μ₀ i) + (μ₀ j - μ j) * (X 0 ω i - μ₀ i)) +
          (X 0 ω j - μ₀ j) * (μ₀ i - μ i)) P :=
      h12.add ht3
    have h_eq : (fun ω ↦ (X 0 ω - μ).ofLp j * (S⁻¹ j i * (X 0 ω - μ).ofLp i)) =
        fun ω ↦ S⁻¹ j i * ((X 0 ω j - μ₀ j) * (X 0 ω i - μ₀ i) +
          (μ₀ j - μ j) * (X 0 ω i - μ₀ i) +
          (X 0 ω j - μ₀ j) * (μ₀ i - μ i) +
          (μ₀ j - μ j) * (μ₀ i - μ i)) := by
      ext ω; simp only [WithLp.ofLp_sub, Pi.sub_apply]; ring
    rw [h_eq, integral_const_mul, integral_add h123 ht4,
      integral_add h12 ht3, integral_add ht1 ht2,
      hcov_ji, integral_const_mul, integral_mul_const,
      integral_sub (hcoord_int i) (integrable_const _),
      integral_sub (hcoord_int j) (integrable_const _),
      hmean_coord i, hmean_coord j]
    simp only [integral_const, probReal_univ, one_smul, WithLp.ofLp_sub, Pi.sub_apply]
    ring
  have h_lik_eq : (fun ω ↦ gaussianLogLik X 1 ω μ S) =
      fun ω ↦ -((1 : ℝ) / 2) * Real.log S.det -
        (1 / 2) * dotProduct (X 0 ω - μ).ofLp (S⁻¹ *ᵥ (X 0 ω - μ).ofLp) := by
    ext ω
    simp [gaussianLogLik_def]
  rw [h_lik_eq, integral_sub (integrable_const _) (h_quad_int.const_mul _),
    MeasureTheory.integral_const_mul (1 / 2 : ℝ), h_quad_eq, popFullRisk_def]
  simp only [integral_const, probReal_univ, one_smul]
  ring

/-- **Remark `rem:correctspecial` (part 1)**: if `Σ_0 ∈ ℱ_{k_0}` for some candidate model `k_0`
and all members of `𝒦` are positive definite, then `V_* = Q(Σ_0)`. -/
theorem maxPseudoTrueValue_eq_of_mem_covClass {q_max m : ℕ} [NeZero m]
    (params : FactorClassParams) (models : Fin m → FactorModelSpec p q_max)
    {S₀ : Matrix (Fin p) (Fin p) ℝ} (hS₀ : S₀.PosDef)
    (hpos : ∀ S ∈ unionCovClass params models, S.PosDef)
    {k₀ : Fin m} (hk₀ : S₀ ∈ covClass params (models k₀)) :
    maxPseudoTrueValue params models S₀ = popCriterion S₀ S₀ := by
  have hle_all : ∀ k : Fin m, pseudoTrueValue params models S₀ k ≤ popCriterion S₀ S₀ := by
    intro k
    rw [pseudoTrueValue_def]
    obtain ⟨S₁, hS₁⟩ := covClass_nonempty params (models k)
    refine csSup_le ⟨popCriterion S₀ S₁, S₁, hS₁, rfl⟩ ?_
    rintro _ ⟨S, hS, rfl⟩
    exact popCriterion_le_self hS₀ (hpos S (covClass_subset_unionCovClass params models k hS))
  have hge : popCriterion S₀ S₀ ≤ pseudoTrueValue params models S₀ k₀ := by
    rw [pseudoTrueValue_def]
    refine le_csSup ⟨popCriterion S₀ S₀, ?_⟩ ⟨S₀, hk₀, rfl⟩
    rintro _ ⟨S, hS, rfl⟩
    exact popCriterion_le_self hS₀ (hpos S (covClass_subset_unionCovClass params models k₀ hS))
  refine le_antisymm ?_ ?_
  · rw [maxPseudoTrueValue_def]
    exact Finset.sup'_le Finset.univ_nonempty _ fun k _ ↦ hle_all k
  · exact hge.trans (pseudoTrueValue_le_maxPseudoTrueValue params models S₀ k₀)

private lemma isCompact_loadingClass {q_max : ℕ} (params : FactorClassParams)
    (spec : FactorModelSpec p q_max) :
    IsCompact (loadingClass params spec) := by
  have heq : loadingClass params spec =
      {L : Matrix (Fin p) (Fin spec.q) ℝ | ∀ j h, (j, h) ∉ spec.support → L j h = 0} ∩
        Metric.closedBall 0 params.loadingBound := by
    ext L
    simp [mem_loadingClass_iff, dist_zero_right]
  rw [heq]
  refine Metric.isCompact_of_isClosed_isBounded ?_
    (Metric.isBounded_closedBall.subset Set.inter_subset_right)
  refine IsClosed.inter ?_ Metric.isClosed_closedBall
  have hset : {L : Matrix (Fin p) (Fin spec.q) ℝ | ∀ j h, (j, h) ∉ spec.support → L j h = 0} =
      ⋂ (j : Fin p) (h : Fin spec.q) (_ : (j, h) ∉ spec.support),
        {L : Matrix (Fin p) (Fin spec.q) ℝ | L j h = 0} := by
    ext L
    simp
  rw [hset]
  refine isClosed_iInter fun j ↦ isClosed_iInter fun h ↦
    isClosed_iInter fun (_ : (j, h) ∉ spec.support) ↦ ?_
  have hrow : Continuous (fun L : Matrix (Fin p) (Fin spec.q) ℝ ↦ L j) :=
    continuous_apply (A := fun _ : Fin p ↦ Fin spec.q → ℝ) j
  have hentry : Continuous (fun r : Fin spec.q → ℝ ↦ r h) :=
    continuous_apply (A := fun _ : Fin spec.q ↦ ℝ) h
  exact isClosed_eq (f := fun L : Matrix (Fin p) (Fin spec.q) ℝ ↦ L j h) (g := fun _ ↦ (0 : ℝ))
    (hentry.comp hrow) continuous_const

private lemma isCompact_errorCovClass (params : FactorClassParams) (τ : ErrorCovType) :
    IsCompact (errorCovClass p params τ) := by
  cases τ with
  | diag =>
    have heq : errorCovClass p params .diag =
        Matrix.diagonal '' Set.Icc (fun _ : Fin p ↦ params.psiMin) (fun _ ↦ params.psiMax) := by
      ext Ψ
      simp [mem_errorCovClass_diag_iff, Pi.le_def, eq_comm, forall_and]
    rw [heq]
    refine isCompact_Icc.image (continuous_pi fun i ↦ continuous_pi fun j ↦ ?_)
    by_cases hij : i = j <;> simp [Matrix.diagonal, hij, continuous_apply, continuous_const]
  | sph =>
    have heq : errorCovClass p params .sph =
        (fun ψ : ℝ ↦ ψ • (1 : Matrix (Fin p) (Fin p) ℝ)) ''
          Set.Icc params.psiMin params.psiMax := by
      ext Ψ
      simp [mem_errorCovClass_sph_iff, and_assoc, eq_comm]
    rw [heq]
    exact isCompact_Icc.image (continuous_id.smul continuous_const)

private lemma isCompact_covClass {q_max : ℕ} (params : FactorClassParams)
    (spec : FactorModelSpec p q_max) :
    IsCompact (covClass params spec) := by
  have heq : covClass params spec =
      (fun x : Matrix (Fin p) (Fin spec.q) ℝ × Matrix (Fin p) (Fin p) ℝ ↦ x.1 * x.1ᵀ + x.2) ''
        (loadingClass params spec ×ˢ errorCovClass p params spec.errType) := by
    ext S
    simp [mem_covClass_iff, and_assoc, eq_comm]
  rw [heq]
  have hcont_sum : ∀ (s : Finset (Fin spec.q))
      (f : Fin spec.q →
        Matrix (Fin p) (Fin spec.q) ℝ × Matrix (Fin p) (Fin p) ℝ → ℝ),
      (∀ h ∈ s, Continuous (f h)) → Continuous (fun x ↦ ∑ h ∈ s, f h x) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _ _
      simp [continuous_const]
    | @insert a s ha ih =>
      intro f hf
      have h1 : Continuous (f a) := hf a (Finset.mem_insert_self a s)
      have hf' : ∀ h ∈ s, Continuous (f h) := fun h hh ↦ hf h (Finset.mem_insert_of_mem hh)
      have heq' : (fun x ↦ ∑ h ∈ insert a s, f h x) = fun x ↦ f a x + ∑ h ∈ s, f h x := by
        ext x
        exact Finset.sum_insert ha
      rw [heq']
      exact h1.add (ih f hf')
  refine ((isCompact_loadingClass params spec).prod
    (isCompact_errorCovClass params spec.errType)).image ?_
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  have hentry_fst : ∀ (r : Fin p) (h : Fin spec.q), Continuous
      (fun x : Matrix (Fin p) (Fin spec.q) ℝ × Matrix (Fin p) (Fin p) ℝ ↦ x.1 r h) := by
    intro r h
    have h1 : Continuous (fun L : Matrix (Fin p) (Fin spec.q) ℝ ↦ L r) :=
      continuous_apply (A := fun _ : Fin p ↦ Fin spec.q → ℝ) r
    have h2 : Continuous (fun row : Fin spec.q → ℝ ↦ row h) :=
      continuous_apply (A := fun _ : Fin spec.q ↦ ℝ) h
    exact (h2.comp h1).comp continuous_fst
  have hsnd : Continuous
      (fun x : Matrix (Fin p) (Fin spec.q) ℝ × Matrix (Fin p) (Fin p) ℝ ↦ x.2 i j) := by
    have h1 : Continuous (fun Ψ : Matrix (Fin p) (Fin p) ℝ ↦ Ψ i) :=
      continuous_apply (A := fun _ : Fin p ↦ Fin p → ℝ) i
    have h2 : Continuous (fun row : Fin p → ℝ ↦ row j) :=
      continuous_apply (A := fun _ : Fin p ↦ ℝ) j
    exact (h2.comp h1).comp continuous_snd
  exact (hcont_sum Finset.univ _ fun h _ ↦ (hentry_fst i h).mul (hentry_fst j h)).add hsnd

private lemma continuousOn_popCriterion (S₀ : Matrix (Fin p) (Fin p) ℝ) :
    ContinuousOn (popCriterion S₀) {S : Matrix (Fin p) (Fin p) ℝ | S.PosDef} := by
  have hfun : popCriterion S₀ =
      fun S ↦ -(1 / 2) * (Real.log S.det + (S₀ * S⁻¹).trace) := by
    ext S
    exact popCriterion_def S₀ S
  rw [hfun]
  have hdet : Continuous (fun S : Matrix (Fin p) (Fin p) ℝ ↦ S.det) :=
    Continuous.matrix_det continuous_id
  have hadj : Continuous (fun S : Matrix (Fin p) (Fin p) ℝ ↦ S.adjugate) :=
    Continuous.matrix_adjugate continuous_id
  have hinv : ContinuousOn (fun S : Matrix (Fin p) (Fin p) ℝ ↦ S⁻¹)
      {S : Matrix (Fin p) (Fin p) ℝ | S.PosDef} := by
    refine ((hdet.continuousOn.inv₀ fun S (hS : S.PosDef) ↦ hS.det_pos.ne').smul
      hadj.continuousOn).congr fun S _ ↦ ?_
    rw [Matrix.inv_def, Ring.inverse_eq_inv]
    rfl
  refine continuousOn_const.mul ((hdet.continuousOn.log fun S (hS : S.PosDef) ↦
    hS.det_pos.ne').add ?_)
  exact (Continuous.matrix_trace (continuous_const.mul continuous_id)).comp_continuousOn hinv

private lemma pseudoTrueSet_nonempty_of_posDef {q_max m : ℕ}
    (params : FactorClassParams) (models : Fin m → FactorModelSpec p q_max)
    (S₀ : Matrix (Fin p) (Fin p) ℝ)
    (hpos : ∀ S ∈ unionCovClass params models, S.PosDef) (k : Fin m) :
    (pseudoTrueSet params models S₀ k).Nonempty := by
  have hcomp := isCompact_covClass params (models k)
  have hne := covClass_nonempty params (models k)
  have hsub : covClass params (models k) ⊆ {S : Matrix (Fin p) (Fin p) ℝ | S.PosDef} :=
    fun S hS ↦ hpos S (covClass_subset_unionCovClass params models k hS)
  have hcont : ContinuousOn (popCriterion S₀) (covClass params (models k)) :=
    (continuousOn_popCriterion S₀).mono hsub
  obtain ⟨S, hS, hmax⟩ := hcomp.exists_isMaxOn hne hcont
  refine ⟨S, ?_⟩
  rw [mem_pseudoTrueSet_iff, pseudoTrueValue_def]
  refine ⟨hS, le_antisymm ?_ ?_⟩
  · exact le_csSup (hcomp.bddAbove_image hcont) (Set.mem_image_of_mem _ hS)
  · refine csSup_le (hne.image _) ?_
    rintro _ ⟨Γ, hΓ, rfl⟩
    exact hmax hΓ

/-- **Remark `rem:correctspecial` (part 2)**: if `Σ_0 ∈ ℱ_{k_0}` for some candidate model `k_0`
and all members of `𝒦` are positive definite, then every globally optimal model `k ∈ K_*`
(i.e., every exact overfit) has `𝒢_k = {Σ_0}` (and in particular `Σ_0 ∈ ℱ_k`). -/
theorem pseudoTrueSet_eq_singleton_of_mem_covClass {q_max m : ℕ} [NeZero m]
    (params : FactorClassParams) (models : Fin m → FactorModelSpec p q_max)
    {S₀ : Matrix (Fin p) (Fin p) ℝ} (hS₀ : S₀.PosDef)
    (hpos : ∀ S ∈ unionCovClass params models, S.PosDef)
    {k₀ : Fin m} (hk₀ : S₀ ∈ covClass params (models k₀))
    {k : Fin m} (hk : k ∈ optimalModelSet params models S₀) :
    pseudoTrueSet params models S₀ k = {S₀} := by
  have hVk : pseudoTrueValue params models S₀ k = popCriterion S₀ S₀ := by
    rw [mem_optimalModelSet_iff.mp hk,
      maxPseudoTrueValue_eq_of_mem_covClass params models hS₀ hpos hk₀]
  have hsub : pseudoTrueSet params models S₀ k ⊆ {S₀} := by
    intro S hS
    rw [mem_pseudoTrueSet_iff] at hS
    rw [Set.mem_singleton_iff]
    have hSpos : S.PosDef := hpos S (covClass_subset_unionCovClass params models k hS.1)
    exact (popCriterion_eq_self_iff hS₀ hSpos).mp (hS.2.trans hVk)
  obtain ⟨S₁, hS₁⟩ := pseudoTrueSet_nonempty_of_posDef params models S₀ hpos k
  have hS₁_eq : S₁ = S₀ := Set.mem_singleton_iff.mp (hsub hS₁)
  refine Set.Subset.antisymm hsub ?_
  rintro S rfl
  exact hS₁_eq ▸ hS₁

/-- **Remark `rem:correctspecial` (part 3)**: if `Σ_0 ∈ ℱ_{k_0}` for at least one candidate model
`k_0` and all members of `𝒦` are positive definite, then the pseudo-true factor order `q_*`
coincides with the minimal correctly specified order `min {q_k : Σ_0 ∈ ℱ_k}`. -/
theorem pseudoTrueOrder_eq_inf_of_exists_mem_covClass {q_max m : ℕ} [NeZero m]
    (params : FactorClassParams) (models : Fin m → FactorModelSpec p q_max)
    {S₀ : Matrix (Fin p) (Fin p) ℝ} (hS₀ : S₀.PosDef)
    (hpos : ∀ S ∈ unionCovClass params models, S.PosDef)
    (hex : ∃ k₀ : Fin m, S₀ ∈ covClass params (models k₀)) :
    pseudoTrueOrder params models S₀ =
      sInf ((fun k ↦ (models k).q) '' {k : Fin m | S₀ ∈ covClass params (models k)}) := by
  obtain ⟨k₀, hk₀⟩ := hex
  have hset : optimalModelSet params models S₀ =
      {k : Fin m | S₀ ∈ covClass params (models k)} := by
    ext k
    change k ∈ optimalModelSet params models S₀ ↔ S₀ ∈ covClass params (models k)
    constructor
    · intro hk
      have hsing := pseudoTrueSet_eq_singleton_of_mem_covClass params models hS₀ hpos hk₀ hk
      have hmem : S₀ ∈ pseudoTrueSet params models S₀ k := by
        rw [hsing]
        exact Set.mem_singleton S₀
      exact (mem_pseudoTrueSet_iff.mp hmem).1
    · intro hk
      rw [mem_optimalModelSet_iff,
        maxPseudoTrueValue_eq_of_mem_covClass params models hS₀ hpos hk]
      refine le_antisymm ?_ ?_
      · rw [pseudoTrueValue_def]
        refine csSup_le ⟨popCriterion S₀ S₀, S₀, hk, rfl⟩ ?_
        rintro _ ⟨S, hS, rfl⟩
        exact popCriterion_le_self hS₀
          (hpos S (covClass_subset_unionCovClass params models k hS))
      · rw [pseudoTrueValue_def]
        refine le_csSup ⟨popCriterion S₀ S₀, ?_⟩ ⟨S₀, hk, rfl⟩
        rintro _ ⟨S, hS, rfl⟩
        exact popCriterion_le_self hS₀
          (hpos S (covClass_subset_unionCovClass params models k hS))
  refine le_antisymm ?_ ?_
  · refine le_csInf ?_ ?_
    · exact ⟨(models k₀).q, k₀, hk₀, rfl⟩
    · rintro _ ⟨k, hk, rfl⟩
      exact pseudoTrueOrder_le_of_mem_optimalModelSet params models S₀ (hset.symm ▸ hk)
  · obtain ⟨k, hk⟩ := minimalOptimalModelSet_nonempty params models S₀
    rw [mem_minimalOptimalModelSet_iff] at hk
    rw [← hk.2]
    exact Nat.sInf_le ⟨k, hset ▸ hk.1, rfl⟩

end PopulationAndCorrectSpec

/-! ### 3. Local Singular Geometry in Loading Space (Section 4.2) -/

section SingularGeometry

/-- Section 4.2 local conic perturbation identity: for `Λ(θ) = [Λ^* + θ A, √θ B]` and
`Ψ(θ) = Ψ^* + θ Δ` (`θ ≥ 0`),
`Λ(θ) Λ(θ)ᵀ + Ψ(θ) - (Λ^* Λ^{*ᵀ} + Ψ^*) = θ (Λ^* Aᵀ + A Λ^{*ᵀ} + B Bᵀ + Δ) + θ² A Aᵀ`. -/
theorem factorPerturbation_sub {p q r : ℕ}
    (Lstar A : Matrix (Fin p) (Fin q) ℝ) (B : Matrix (Fin p) (Fin r) ℝ)
    (Psistar Δ : Matrix (Fin p) (Fin p) ℝ) {θ : ℝ} (hθ : 0 ≤ θ) :
    let Lθ := Matrix.fromCols (Lstar + θ • A) (Real.sqrt θ • B)
    let Ψθ := Psistar + θ • Δ
    Lθ * Lθᵀ + Ψθ - (Lstar * Lstarᵀ + Psistar) =
      θ • (Lstar * Aᵀ + A * Lstarᵀ + B * Bᵀ + Δ) + (θ ^ 2) • (A * Aᵀ) := by
  intro Lθ Ψθ
  have hmul : Lθ * Lθᵀ =
      (Lstar + θ • A) * (Lstar + θ • A)ᵀ + (Real.sqrt θ • B) * (Real.sqrt θ • B)ᵀ := by
    dsimp only [Lθ]
    rw [Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows]
  rw [hmul, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul,
    Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, Real.mul_self_sqrt hθ]
  dsimp only [Ψθ]
  simp only [smul_add]
  abel

/-- Section 4.2 explicit one-parameter redundant-factor family in a diagonal-uniqueness model:
appending a single redundant column `√θ b e_j` while perturbing `Ψ^*` by `-θ b² e_j e_jᵀ`
leaves `Λ(θ) Λ(θ)ᵀ + Ψ(θ) = Λ^* Λ^{*ᵀ} + Ψ^*` unchanged. -/
theorem diagonalRedundantFactor_eq {p q : ℕ}
    (Lstar : Matrix (Fin p) (Fin q) ℝ) (ψstar : Fin p → ℝ)
    (b : ℝ) (j : Fin p) {θ : ℝ} (hθ : 0 ≤ θ) :
    let B : Matrix (Fin p) (Fin 1) ℝ := b • Matrix.single j 0 1
    let Δ : Matrix (Fin p) (Fin p) ℝ := -(b ^ 2) • Matrix.single j j 1
    let Lθ := Matrix.fromCols Lstar (Real.sqrt θ • B)
    let Ψθ := Matrix.diagonal ψstar + θ • Δ
    Lθ * Lθᵀ + Ψθ = Lstar * Lstarᵀ + Matrix.diagonal ψstar := by
  intro B Δ Lθ Ψθ
  have hBB : B * Bᵀ = (b ^ 2) • Matrix.single j j (1 : ℝ) := by
    ext r s
    dsimp only [B]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.single_apply,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, smul_eq_mul, and_true]
    rcases eq_or_ne r j with rfl | hr
    · rcases eq_or_ne s r with rfl | hs
      · simp; ring
      · simp [hs.symm]
    · rcases eq_or_ne s j with rfl | hs
      · simp [hr.symm]
      · simp [hr.symm, hs.symm]
  have hpert := factorPerturbation_sub Lstar 0 B (Matrix.diagonal ψstar) Δ hθ
  simp only [add_zero, Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul,
    zero_add] at hpert
  have hcancel : B * Bᵀ + Δ = 0 := by
    rw [hBB]
    dsimp only [Δ]
    rw [neg_smul, add_neg_cancel]
  rw [hcancel, smul_zero, add_zero, smul_zero, zero_add, smul_zero, sub_eq_zero] at hpert
  exact hpert

end SingularGeometry

end Papers.arxiv_2604_07998
