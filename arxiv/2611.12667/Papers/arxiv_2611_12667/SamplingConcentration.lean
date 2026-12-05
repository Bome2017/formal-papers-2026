module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zichao Wendy Di, "Stochastic Multilevel
   Sampling for Inverse Problems via Coarse-Space Identifiability", arXiv:2611.12667 (v1),
   https://arxiv.org/abs/2611.12667v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.MatrixChernoff
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2611_12667.Defs

import PaperLib.Probability.Concentration.Bennett
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Importance Sampling Unbiasedness and Concentration Bounds

Formalizes the importance-sampling least-squares scaling identities, unbiasedness of sampled
objectives, coarse Hessians, and coarse gradients, coarse leverage-score sums and coherence, and
both matrix Chernoff coarse-Hessian concentration (`prop:concentration`) and second-moment
projected-gradient concentration (`prop:projected-gradient-concentration`) for
`arXiv:2611.12667v1`.

## Main declarations

* `sampledObjective_lsq_eq`, `sampledCoarseHessian_eq_projHessian`,
  `sampledCoarseGrad_eq_projGrad`, `sampledObjective_uniform`: row-scaled least-squares
  equivalences and uniform-sampling rescaling.
* `integral_sampledObjective`, `integral_sampledCoarseHessian`, `integral_sampledCoarseGrad`:
  unbiasedness of importance-sampled objective, coarse Hessian, and coarse gradient estimators.
* `sum_leverageScore_eq_card`, `one_le_coarseCoherence`, `importanceMismatch_uniform`,
  `importanceMismatch_leverage`: leverage-score trace sum, coherence lower bound, and mismatch
  evaluations for uniform and leverage-score laws.
* `coarse_hessian_concentration`: matrix Chernoff two-sided Loewner concentration bound
  (`prop:concentration`).
* `projected_gradient_second_moment`, `projected_gradient_concentration`: exact inverse-energy
  variance identity and Chebyshev/Markov tail bound (`prop:projected-gradient-concentration`).
* `exists_nontrivial_sampling_concentration_witness`: explicit product-measure non-vacuity
  witness.

## Source correspondence

* `stochastic_multilevel_sisc.tex` (`arXiv:2611.12667v1`):
  `eq:importance-objective`, `eq:sample-scaling`, `eq:coarse-coherence`,
  `eq:importance-mismatch`, `prop:concentration` (`eq:sample-window`), and
  `prop:projected-gradient-concentration` (`eq:projected-gradient-second-moment`,
  `eq:projected-gradient-concentration`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2611_12667

open Finset Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal MatrixOrder Matrix.Norms.L2Operator

section SampledLeastSquares

private lemma dotProduct_sampledMatrix_row {ι μ : Type*} [Fintype ι] {s : ℕ}
    (A : Matrix μ ι ℝ) (p : μ → ℝ) (S : Fin s → μ) (j : Fin s) (x : ι → ℝ) :
    sampledMatrix A p S j ⬝ᵥ x = (A (S j) ⬝ᵥ x) / Real.sqrt ((s : ℝ) * p (S j)) := by
  simp only [dotProduct, sampledMatrix_apply, div_mul_eq_mul_div, Finset.sum_div]

private lemma mulVec_sampledMatrix_apply {ι μ : Type*} [Fintype ι] {s : ℕ}
    (A : Matrix μ ι ℝ) (p : μ → ℝ) (S : Fin s → μ) (x : ι → ℝ) (j : Fin s) :
    (sampledMatrix A p S *ᵥ x) j = (A (S j) ⬝ᵥ x) / Real.sqrt ((s : ℝ) * p (S j)) :=
  dotProduct_sampledMatrix_row A p S j x

private lemma mul_sampledMatrix_entry {ι κ μ : Type*} [Fintype ι] {s : ℕ}
    (P : Matrix ι κ ℝ) (A : Matrix μ ι ℝ) (p : μ → ℝ) (S : Fin s → μ) (j : Fin s)
    (a : κ) :
    (sampledMatrix A p S * P) j a = coarseRow P A (S j) a / Real.sqrt ((s : ℝ) * p (S j)) := by
  simp only [Matrix.mul_apply, sampledMatrix_apply, coarseRow_def, Matrix.mulVec,
    Matrix.transpose_apply, dotProduct, div_mul_eq_mul_div, ← Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- Equivalence between importance-sampled least-squares objective and row-scaled least squares
(`eq:importance-objective`, `eq:sample-scaling`). -/
theorem sampledObjective_lsq_eq {ι μ : Type*} [Fintype ι] {s : ℕ} (hs : 0 < s)
    (A : Matrix μ ι ℝ) (b : μ → ℝ) {p : μ → ℝ} (hp : ∀ i, 0 < p i)
    (S : Fin s → μ) (x : ι → ℝ) :
    sampledObjective (fun i x ↦ (1 / 2 : ℝ) * (A i ⬝ᵥ x - b i) ^ 2) p S x =
      lsqObj (sampledMatrix A p S) (sampledRhs b p S) x := by
  have hs0 : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  rw [sampledObjective_def, lsqObj_def]
  have hsum :
      ∑ j : Fin s, (1 / 2 : ℝ) * (A (S j) ⬝ᵥ x - b (S j)) ^ 2 / p (S j) =
        (s : ℝ) * ((1 / 2 : ℝ) *
          ∑ j : Fin s, (sampledMatrix A p S j ⬝ᵥ x - sampledRhs b p S j) ^ 2) := by
    rw [mul_left_comm, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsp : 0 < (s : ℝ) * p (S j) := mul_pos hs0 (hp (S j))
    rw [dotProduct_sampledMatrix_row, sampledRhs_apply, ← sub_div, div_pow,
      Real.sq_sqrt hsp.le]
    field_simp [hs0.ne', (hp (S j)).ne']
  rw [hsum, ← mul_assoc, inv_mul_cancel₀ hs0.ne', one_mul]

/-- The projected Hessian of `Ã_Sᵀ * Ã_S` coincides with `sampledCoarseHessian`. -/
theorem sampledCoarseHessian_eq_projHessian {ι κ μ : Type*} [Fintype ι] {s : ℕ} (hs : 0 < s)
    (P : Matrix ι κ ℝ) (A : Matrix μ ι ℝ) {p : μ → ℝ} (hp : ∀ i, 0 < p i)
    (S : Fin s → μ) :
    projHessian P ((sampledMatrix A p S)ᵀ * sampledMatrix A p S) =
      sampledCoarseHessian (coarseRow P A) p S := by
  have hs0 : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  rw [projHessian_def, sampledCoarseHessian_def]
  ext a b
  have hmat : Pᵀ * ((sampledMatrix A p S)ᵀ * sampledMatrix A p S) * P =
      (sampledMatrix A p S * P)ᵀ * (sampledMatrix A p S * P) := by
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [hmat, Matrix.mul_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  simp only [Matrix.transpose_apply, mul_sampledMatrix_entry, Matrix.smul_apply,
    Matrix.vecMulVec_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsp : 0 < (s : ℝ) * p (S j) := mul_pos hs0 (hp (S j))
  rw [div_mul_div_comm, Real.mul_self_sqrt hsp.le]
  field_simp [hs0.ne', (hp (S j)).ne']

/-- The projected gradient of `Ã_Sᵀ *ᵥ (Ã_S *ᵥ x - b̃_S)` coincides with
`sampledCoarseGrad`. -/
theorem sampledCoarseGrad_eq_projGrad {ι κ μ : Type*} [Fintype ι] {s : ℕ} (hs : 0 < s)
    (P : Matrix ι κ ℝ) (A : Matrix μ ι ℝ) (b : μ → ℝ) {p : μ → ℝ}
    (hp : ∀ i, 0 < p i) (S : Fin s → μ) (x : ι → ℝ) :
    projGrad P ((sampledMatrix A p S)ᵀ *ᵥ (sampledMatrix A p S *ᵥ x - sampledRhs b p S)) =
      sampledCoarseGrad (coarseRow P A) (fun i ↦ A i ⬝ᵥ x - b i) p S := by
  have hs0 : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  rw [projGrad_def, sampledCoarseGrad_def, Matrix.mulVec_mulVec, ← Matrix.transpose_mul]
  ext a
  simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, mul_sampledMatrix_entry,
    Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsp : 0 < (s : ℝ) * p (S j) := mul_pos hs0 (hp (S j))
  rw [Pi.sub_apply, mulVec_sampledMatrix_apply, sampledRhs_apply, ← sub_div, div_mul_div_comm,
    Real.mul_self_sqrt hsp.le, dotProduct]
  field_simp [hs0.ne', (hp (S j)).ne']

/-- Uniform sampling `p _ = (Fintype.card μ : ℝ)⁻¹` yields the standard `m / s`
rescaling. -/
theorem sampledObjective_uniform {ι μ : Type*} [Fintype μ] {s : ℕ}
    (f : μ → (ι → ℝ) → ℝ) {p : μ → ℝ}
    (hp : ∀ i, p i = (Fintype.card μ : ℝ)⁻¹) (S : Fin s → μ) (x : ι → ℝ) :
    sampledObjective f p S x =
      ((Fintype.card μ : ℝ) / (s : ℝ)) * ∑ j : Fin s, f (S j) x := by
  rw [sampledObjective_def]
  have hterm : ∑ j : Fin s, f (S j) x / p (S j) =
      (Fintype.card μ : ℝ) * ∑ j : Fin s, f (S j) x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hp (S j), div_inv_eq_mul, mul_comm]
  rw [hterm]
  ring

end SampledLeastSquares

section Unbiasedness

private lemma integrable_comp_discrete {μ Ω E : Type*} [Finite μ] [MeasurableSpace μ]
    [DiscreteMeasurableSpace μ] [MeasurableSpace Ω] {μ_prob : Measure Ω}
    [IsProbabilityMeasure μ_prob] {idx : Ω → μ} (hidx_meas : Measurable idx) (g : μ → E)
    [NormedAddCommGroup E] :
    Integrable (fun ω ↦ g (idx ω)) μ_prob := by
  let _ : Fintype μ := Fintype.ofFinite μ
  have hdecomp : (fun ω ↦ g (idx ω)) =
      fun ω ↦ ∑ i : μ, Set.indicator (idx ⁻¹' {i}) (fun _ ↦ g i) ω := by
    ext ω
    rw [Finset.sum_eq_single (idx ω)]
    · simp
    · intro i _ hi
      exact Set.indicator_of_notMem (by simp [hi.symm]) _
    · intro hmem
      exact absurd (Finset.mem_univ (idx ω)) hmem
  rw [hdecomp]
  exact integrable_finsetSum _ fun i _ ↦
    (integrable_const (g i)).indicator (hidx_meas (measurableSet_singleton i))

private lemma integral_comp_discrete {μ Ω E : Type*} [Fintype μ] [MeasurableSpace μ]
    [DiscreteMeasurableSpace μ] [MeasurableSpace Ω] {μ_prob : Measure Ω}
    [IsProbabilityMeasure μ_prob] {idx : Ω → μ} (hidx_meas : Measurable idx) {p : μ → ℝ}
    (hidx_law : ∀ i, μ_prob.real {ω | idx ω = i} = p i) (g : μ → E)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] :
    ∫ ω, g (idx ω) ∂μ_prob = ∑ i : μ, p i • g i := by
  have hdecomp : (fun ω ↦ g (idx ω)) =
      fun ω ↦ ∑ i : μ, Set.indicator (idx ⁻¹' {i}) (fun _ ↦ g i) ω := by
    ext ω
    rw [Finset.sum_eq_single (idx ω)]
    · simp
    · intro i _ hi
      exact Set.indicator_of_notMem (by simp [hi.symm]) _
    · intro hmem
      exact absurd (Finset.mem_univ (idx ω)) hmem
  have hint : ∀ i ∈ (Finset.univ : Finset μ),
      Integrable (fun ω ↦ Set.indicator (idx ⁻¹' {i}) (fun _ ↦ g i) ω) μ_prob :=
    fun i _ ↦ (integrable_const (g i)).indicator (hidx_meas (measurableSet_singleton i))
  rw [hdecomp, integral_finsetSum _ hint]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_indicator (hidx_meas (measurableSet_singleton i)), setIntegral_const]
  have hset : idx ⁻¹' {i} = {ω | idx ω = i} := rfl
  rw [hset, hidx_law i]

/-- Unbiasedness of the importance-sampled finite-sum objective (`eq:importance-objective`). -/
theorem integral_sampledObjective {ι μ Ω : Type*} [Fintype μ] [MeasurableSpace μ]
    [DiscreteMeasurableSpace μ] [MeasurableSpace Ω] {μ_prob : Measure Ω}
    [IsProbabilityMeasure μ_prob] {s : ℕ} (hs : 0 < s) (f : μ → (ι → ℝ) → ℝ)
    {p : μ → ℝ} (hp : ∀ i, 0 < p i) (idx : Fin s → Ω → μ)
    (hidx_meas : ∀ j, Measurable (idx j))
    (hidx_law : ∀ j i, μ_prob.real {ω | idx j ω = i} = p i) (x : ι → ℝ) :
    ∫ ω, sampledObjective f p (fun j ↦ idx j ω) x ∂μ_prob = ∑ i : μ, f i x := by
  have hs0 : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  simp only [sampledObjective_def]
  rw [integral_const_mul, integral_finsetSum _ fun j _ ↦
    integrable_comp_discrete (hidx_meas j) fun i ↦ f i x / p i]
  have hj : ∀ j : Fin s,
      (∫ ω, f (idx j ω) x / p (idx j ω) ∂μ_prob) = ∑ i : μ, f i x := fun j ↦ by
    rw [integral_comp_discrete (hidx_meas j) (hidx_law j) (fun i ↦ f i x / p i)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_eq_mul, mul_div_cancel₀ _ (hp i).ne']
  simp_rw [hj, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hs0.ne', one_mul]

/-- Unbiasedness of `sampledCoarseHessian`. -/
theorem integral_sampledCoarseHessian {μ κ Ω : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype μ] [MeasurableSpace μ] [DiscreteMeasurableSpace μ] [MeasurableSpace Ω]
    {μ_prob : Measure Ω} [IsProbabilityMeasure μ_prob] {s : ℕ} (hs : 0 < s)
    (v : μ → κ → ℝ) {p : μ → ℝ} (hp : ∀ i, 0 < p i) (idx : Fin s → Ω → μ)
    (hidx_meas : ∀ j, Measurable (idx j))
    (hidx_law : ∀ j i, μ_prob.real {ω | idx j ω = i} = p i) :
    ∫ ω, sampledCoarseHessian v p (fun j ↦ idx j ω) ∂μ_prob =
      ∑ i : μ, Matrix.vecMulVec (v i) (v i) := by
  have hs0 : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  simp only [sampledCoarseHessian_def]
  rw [integral_smul, integral_finsetSum _ fun j _ ↦
    integrable_comp_discrete (hidx_meas j) fun i ↦ (p i)⁻¹ • Matrix.vecMulVec (v i) (v i)]
  have hj : ∀ j : Fin s,
      (∫ ω,
          (p (idx j ω))⁻¹ • Matrix.vecMulVec (v (idx j ω)) (v (idx j ω)) ∂μ_prob) =
        ∑ i : μ, Matrix.vecMulVec (v i) (v i) := fun j ↦ by
    rw [integral_comp_discrete (hidx_meas j) (hidx_law j)
      (fun i ↦ (p i)⁻¹ • Matrix.vecMulVec (v i) (v i))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul, mul_inv_cancel₀ (hp i).ne', one_smul]
  simp_rw [hj, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hs0.ne', one_smul]

/-- Unbiasedness of `sampledCoarseGrad`. -/
theorem integral_sampledCoarseGrad {μ κ Ω : Type*} [Fintype κ] [Fintype μ]
    [MeasurableSpace μ] [DiscreteMeasurableSpace μ] [MeasurableSpace Ω]
    {μ_prob : Measure Ω} [IsProbabilityMeasure μ_prob] {s : ℕ} (hs : 0 < s)
    (v : μ → κ → ℝ) (ξ : μ → ℝ) {p : μ → ℝ} (hp : ∀ i, 0 < p i)
    (idx : Fin s → Ω → μ) (hidx_meas : ∀ j, Measurable (idx j))
    (hidx_law : ∀ j i, μ_prob.real {ω | idx j ω = i} = p i) :
    ∫ ω, sampledCoarseGrad v ξ p (fun j ↦ idx j ω) ∂μ_prob =
      ∑ i : μ, ξ i • v i := by
  have hs0 : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  simp only [sampledCoarseGrad_def]
  rw [integral_smul, integral_finsetSum _ fun j _ ↦
    integrable_comp_discrete (hidx_meas j) fun i ↦ (p i)⁻¹ • (ξ i • v i)]
  have hj : ∀ j : Fin s,
      (∫ ω, (p (idx j ω))⁻¹ • (ξ (idx j ω) • v (idx j ω)) ∂μ_prob) =
        ∑ i : μ, ξ i • v i := fun j ↦ by
    rw [integral_comp_discrete (hidx_meas j) (hidx_law j)
      (fun i ↦ (p i)⁻¹ • (ξ i • v i))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul, mul_inv_cancel₀ (hp i).ne', one_smul]
  simp_rw [hj, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hs0.ne', one_smul]

end Unbiasedness

section LeverageCoherence

private lemma leverageScore_eq_trace {μ κ : Type*} [Fintype κ] [DecidableEq κ]
    (B : Matrix κ κ ℝ) (v : μ → κ → ℝ) (i : μ) :
    leverageScore B v i = (B⁻¹ * Matrix.vecMulVec (v i) (v i)).trace := by
  rw [leverageScore_def, energySq_def, Matrix.trace]
  simp only [dotProduct, Matrix.mulVec, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.vecMulVec_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  ring

/-- Sum of coarse leverage scores equals the coarse dimension `card κ`. -/
theorem sum_leverageScore_eq_card {μ κ : Type*} [Fintype μ] [Fintype κ] [DecidableEq κ]
    {B : Matrix κ κ ℝ} (v : μ → κ → ℝ)
    (hB_sum : B = ∑ i : μ, Matrix.vecMulVec (v i) (v i)) (hB : B.PosDef) :
    ∑ i : μ, leverageScore B v i = (Fintype.card κ : ℝ) := by
  simp_rw [leverageScore_eq_trace, ← Matrix.trace_sum, ← Finset.mul_sum, ← hB_sum]
  rw [nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hB.det_pos.ne'), Matrix.trace_one]

/-- Coarse-space coherence satisfies `1 ≤ coarseCoherence B v` (`eq:coarse-coherence`). -/
theorem one_le_coarseCoherence {μ κ : Type*} [Fintype μ] [Fintype κ] [DecidableEq κ]
    [Nonempty μ] [Nonempty κ] {B : Matrix κ κ ℝ} (v : μ → κ → ℝ)
    (hB_sum : B = ∑ i : μ, Matrix.vecMulVec (v i) (v i)) (hB : B.PosDef) :
    1 ≤ coarseCoherence B v := by
  rw [coarseCoherence_def]
  have hk : (0 : ℝ) < (Fintype.card κ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsum_le :
      (Fintype.card κ : ℝ) ≤ (Fintype.card μ : ℝ) *
        (Finset.univ.sup' Finset.univ_nonempty fun i : μ ↦ leverageScore B v i) := by
    calc (Fintype.card κ : ℝ)
        = ∑ i : μ, leverageScore B v i := (sum_leverageScore_eq_card v hB_sum hB).symm
      _ ≤ ∑ _i : μ,
            (Finset.univ.sup' Finset.univ_nonempty fun j : μ ↦ leverageScore B v j) :=
          Finset.sum_le_sum fun i _ ↦
            Finset.le_sup' (fun j : μ ↦ leverageScore B v j) (Finset.mem_univ i)
      _ = (Fintype.card μ : ℝ) *
            (Finset.univ.sup' Finset.univ_nonempty fun j : μ ↦ leverageScore B v j) := by
          simp [nsmul_eq_mul]
  calc (1 : ℝ)
      = (Fintype.card κ : ℝ) / (Fintype.card κ : ℝ) := (div_self hk.ne').symm
    _ ≤ ((Fintype.card μ : ℝ) *
          (Finset.univ.sup' Finset.univ_nonempty fun j : μ ↦ leverageScore B v j)) /
          (Fintype.card κ : ℝ) := div_le_div_of_nonneg_right hsum_le hk.le
    _ = ((Fintype.card μ : ℝ) / (Fintype.card κ : ℝ)) *
          (Finset.univ.sup' Finset.univ_nonempty fun j : μ ↦ leverageScore B v j) := by ring

private lemma sup'_const_mul {μ : Type*} [Fintype μ] [Nonempty μ] {c : ℝ} (hc : 0 ≤ c)
    (g : μ → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty (fun i : μ ↦ c * g i) =
      c * Finset.univ.sup' Finset.univ_nonempty g := by
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun i _ ↦ ?_
    exact mul_le_mul_of_nonneg_left (Finset.le_sup' g (Finset.mem_univ i)) hc
  · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty g
    rw [hi]
    exact Finset.le_sup' (fun j : μ ↦ c * g j) (Finset.mem_univ i)

/-- Under uniform sampling, `importanceMismatch` equals `coarseCoherence B v * card κ`. -/
theorem importanceMismatch_uniform {μ κ : Type*} [Fintype μ] [Fintype κ] [DecidableEq κ]
    [Nonempty μ] (B : Matrix κ κ ℝ) (v : μ → κ → ℝ) :
    importanceMismatch B v (fun _ ↦ (Fintype.card μ : ℝ)⁻¹) =
      coarseCoherence B v * (Fintype.card κ : ℝ) := by
  by_cases hk : Nonempty κ
  · have hk_ne : (Fintype.card κ : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
    rw [importanceMismatch_def, coarseCoherence_def]
    simp_rw [div_inv_eq_mul, mul_comm _ (Fintype.card μ : ℝ)]
    rw [sup'_const_mul (Nat.cast_nonneg _)]
    field_simp [hk_ne]
  · have : IsEmpty κ := not_nonempty_iff.mp hk
    rw [importanceMismatch_def, coarseCoherence_def, Fintype.card_eq_zero (α := κ)]
    have hzero : ∀ i : μ, leverageScore B v i = 0 := fun i ↦ by
      rw [leverageScore_def, energySq_def, dotProduct]
      exact Fintype.sum_empty _
    simp_rw [hzero, zero_div]
    rw [Finset.sup'_const, Nat.cast_zero, mul_zero]

/-- Under exact leverage-score sampling, `importanceMismatch` equals `card κ`. -/
theorem importanceMismatch_leverage {μ κ : Type*} [Fintype μ] [Fintype κ] [DecidableEq κ]
    [Nonempty μ] [Nonempty κ] (B : Matrix κ κ ℝ) (v : μ → κ → ℝ)
    (h_pos : ∀ i, 0 < leverageScore B v i) :
    importanceMismatch B v (fun i ↦ leverageScore B v i / (Fintype.card κ : ℝ)) =
      (Fintype.card κ : ℝ) := by
  have hk_ne : (Fintype.card κ : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  rw [importanceMismatch_def]
  have hconst : ∀ i : μ,
      leverageScore B v i / (leverageScore B v i / (Fintype.card κ : ℝ)) =
        (Fintype.card κ : ℝ) := fun i ↦ by
    field_simp [(h_pos i).ne', hk_ne]
  simp_rw [hconst]
  exact Finset.sup'_const _ _

end LeverageCoherence

section CoarseHessianConcentration

private lemma posSemidef_vecMulVec_self {κ : Type*} [Finite κ] (w : κ → ℝ) :
    (Matrix.vecMulVec w w).PosSemidef := by
  let _ : Fintype κ := Fintype.ofFinite κ
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x ↦ ?_⟩
  · ext i j
    simp [Matrix.vecMulVec_apply, mul_comm]
  · have hq : star x ⬝ᵥ (Matrix.vecMulVec w w *ᵥ x) = (w ⬝ᵥ x) ^ 2 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, sq,
        Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hq]
    exact sq_nonneg _

private lemma vecMulVec_mulVec {κ : Type*} [Fintype κ] (M : Matrix κ κ ℝ) (w : κ → ℝ) :
    Matrix.vecMulVec (M *ᵥ w) (M *ᵥ w) = M * Matrix.vecMulVec w w * Mᵀ := by
  ext a b
  simp only [Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma l2_opNorm_vecMulVec_self_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    (w : κ → ℝ) :
    ‖Matrix.vecMulVec w w‖ ≤ w ⬝ᵥ w := by
  have hdot : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (w i)
  rw [← Matrix.spectralNorm_eq_l2OpNorm, Matrix.spectralNorm_le_iff hdot]
  intro z
  have hlin : (Matrix.vecMulVec w w).toEuclideanLin z =
      (w ⬝ᵥ z.ofLp) • WithLp.toLp 2 w := by
    ext i
    change (Matrix.vecMulVec w w *ᵥ z.ofLp) i = (w ⬝ᵥ z.ofLp) * w i
    simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hcs : |w ⬝ᵥ z.ofLp| ≤ ‖WithLp.toLp 2 w‖ * ‖z‖ := by
    have hin : inner ℝ (WithLp.toLp 2 w) z = w ⬝ᵥ z.ofLp := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      simp [star_trivial]
    rw [← hin, ← Real.norm_eq_abs]
    exact norm_inner_le_norm (WithLp.toLp 2 w) z
  have hw_sq : ‖WithLp.toLp 2 w‖ ^ 2 = w ⬝ᵥ w := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, sq]
  rw [hlin, norm_smul, Real.norm_eq_abs]
  calc |w ⬝ᵥ z.ofLp| * ‖WithLp.toLp 2 w‖
      ≤ (‖WithLp.toLp 2 w‖ * ‖z‖) * ‖WithLp.toLp 2 w‖ :=
        mul_le_mul_of_nonneg_right hcs (norm_nonneg _)
    _ = ‖WithLp.toLp 2 w‖ ^ 2 * ‖z‖ := by ring
    _ = (w ⬝ᵥ w) * ‖z‖ := by rw [hw_sq]

private lemma invSqrt_mulVec_dot_self {κ : Type*} [Fintype κ] [DecidableEq κ]
    {B : Matrix κ κ ℝ} (hB : B.PosDef) (w : κ → ℝ) :
    (posDefInvSqrt B *ᵥ w) ⬝ᵥ (posDefInvSqrt B *ᵥ w) = energySq B⁻¹ w := by
  rw [energySq_def]
  simp only [dotProduct, Matrix.mulVec]
  have hsym : (posDefInvSqrt B)ᵀ = posDefInvSqrt B := hB.isSymm_posDefInvSqrt.eq
  have hmul : posDefInvSqrt B * posDefInvSqrt B = B⁻¹ := hB.posDefInvSqrt_mul_self
  calc ∑ i, (∑ k, posDefInvSqrt B i k * w k) * (∑ l, posDefInvSqrt B i l * w l)
      = ∑ k, w k * ∑ l, (∑ i, posDefInvSqrt B k i * posDefInvSqrt B i l) * w l := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          have hki : posDefInvSqrt B k i = posDefInvSqrt B i k := by
            rw [← Matrix.transpose_apply (posDefInvSqrt B) i k, hsym]
          rw [hki]
          ring
    _ = ∑ k, w k * ∑ l, B⁻¹ k l * w l := by
          refine Finset.sum_congr rfl fun k _ ↦ congrArg (w k * ·) ?_
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          have hkl := congrFun (congrFun hmul k) l
          simp only [Matrix.mul_apply] at hkl
          rw [hkl]

private lemma loewner_sandwich_of_whitened {κ : Type*} [Fintype κ] [DecidableEq κ]
    {B A : Matrix κ κ ℝ} (hB : B.PosDef) {δ : ℝ}
    (hlo : (1 - δ) • (1 : Matrix κ κ ℝ) ≤ posDefInvSqrt B * A * posDefInvSqrt B)
    (hhi : posDefInvSqrt B * A * posDefInvSqrt B ≤ (1 + δ) • (1 : Matrix κ κ ℝ)) :
    (1 - δ) • B ≤ A ∧ A ≤ (1 + δ) • B := by
  have hsym : (covSqrt B)ᴴ = covSqrt B := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using (isSymm_covSqrt B).eq
  have hconj_eq : covSqrt B * (posDefInvSqrt B * A * posDefInvSqrt B) * covSqrt B = A := by
    calc covSqrt B * (posDefInvSqrt B * A * posDefInvSqrt B) * covSqrt B
        = (covSqrt B * posDefInvSqrt B) * A * (posDefInvSqrt B * covSqrt B) := by
            simp only [Matrix.mul_assoc]
      _ = A := by
          rw [hB.covSqrt_mul_posDefInvSqrt, hB.posDefInvSqrt_mul_covSqrt, one_mul, mul_one]
  constructor
  · have hpsd : (posDefInvSqrt B * A * posDefInvSqrt B - (1 - δ) • 1).PosSemidef :=
      Matrix.le_iff.mp hlo
    have hconj := hpsd.conjTranspose_mul_mul_same (covSqrt B)
    rw [hsym, Matrix.mul_sub, Matrix.sub_mul, hconj_eq, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, hB.posSemidef.covSqrt_mul_self] at hconj
    exact Matrix.le_iff.mpr hconj
  · have hpsd : ((1 + δ) • 1 - posDefInvSqrt B * A * posDefInvSqrt B).PosSemidef :=
      Matrix.le_iff.mp hhi
    have hconj := hpsd.conjTranspose_mul_mul_same (covSqrt B)
    rw [hsym, Matrix.mul_sub, Matrix.sub_mul, hconj_eq, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, hB.posSemidef.covSqrt_mul_self] at hconj
    exact Matrix.le_iff.mpr hconj

private lemma quadratic_rate_le_chernoffUpperRate {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    δ ^ 2 / 3 ≤ Matrix.chernoffUpperRate δ := by
  rw [Matrix.chernoffUpperRate_eq_bennettRate]
  have hbern : δ ^ 2 / (2 * (1 + δ / 3)) ≤ ProbabilityTheory.bennettRate δ :=
    ProbabilityTheory.bernstein_rate_le_bennettRate hδ0.le
  have hden : 0 < 2 * (1 + δ / 3) := by positivity
  have hcmp : δ ^ 2 / 3 ≤ δ ^ 2 / (2 * (1 + δ / 3)) :=
    div_le_div_of_nonneg_left (sq_nonneg δ) hden (by linarith)
  exact hcmp.trans hbern

/-- **Coarse-space Hessian concentration** (`prop:concentration`, `eq:sample-window`):
for `s` independent with-replacement draws from a law `p > 0`, if
`s ≥ (3 * Λ_ℓ(p) / δ²) * log (2 * n_ℓ / ρ)`, then
`(1 - δ) • B ≤ B_{S,p} ≤ (1 + δ) • B` holds with probability at least `1 - ρ`. -/
theorem coarse_hessian_concentration {κ μ Ω : Type*} [Fintype κ] [DecidableEq κ] [Fintype μ]
    [Nonempty μ] [MeasurableSpace μ] [DiscreteMeasurableSpace μ] [MeasurableSpace Ω]
    {μ_prob : Measure Ω} [IsProbabilityMeasure μ_prob] {B : Matrix κ κ ℝ}
    (v : μ → κ → ℝ) (hB_sum : B = ∑ i : μ, Matrix.vecMulVec (v i) (v i)) (hB : B.PosDef)
    {s : ℕ} (hs : 0 < s) {p : μ → ℝ} (hp : ∀ i, 0 < p i) (idx : Fin s → Ω → μ)
    (hidx_ind : iIndepFun idx μ_prob) (hidx_meas : ∀ j, Measurable (idx j))
    (hidx_law : ∀ j i, μ_prob.real {ω | idx j ω = i} = p i) {δ ρ : ℝ}
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1)
    (hs_bound : (3 * importanceMismatch B v p / δ ^ 2) *
      Real.log (2 * (Fintype.card κ : ℝ) / ρ) ≤ (s : ℝ)) :
    1 - ρ ≤ μ_prob.real
      {ω | (1 - δ) • B ≤ sampledCoarseHessian v p (fun j ↦ idx j ω) ∧
        sampledCoarseHessian v p (fun j ↦ idx j ω) ≤ (1 + δ) • B} := by
  by_cases hk : IsEmpty κ
  · have : IsEmpty κ := hk
    have hset : {ω : Ω | (1 - δ) • B ≤ sampledCoarseHessian v p (fun j ↦ idx j ω) ∧
        sampledCoarseHessian v p (fun j ↦ idx j ω) ≤ (1 + δ) • B} = Set.univ := by
      ext ω
      simp [Subsingleton.elim ((1 - δ) • B) (sampledCoarseHessian v p (fun j ↦ idx j ω)),
        Subsingleton.elim (sampledCoarseHessian v p (fun j ↦ idx j ω)) ((1 + δ) • B)]
    rw [hset, probReal_univ]
    linarith [hρ.1]
  · have : Nonempty κ := not_isEmpty_iff.mp hk
    let u : μ → κ → ℝ := fun i ↦ posDefInvSqrt B *ᵥ v i
    let g : μ → Matrix κ κ ℝ := fun i ↦ (p i)⁻¹ • Matrix.vecMulVec (u i) (u i)
    let X : Fin s → Ω → Matrix κ κ ℝ := fun j ω ↦ g (idx j ω)
    have hX_ind : iIndepFun X μ_prob :=
      hidx_ind.comp (fun _ ↦ g) fun _ ↦ measurable_of_finite g
    have hX_meas : ∀ j, AEMeasurable (X j) μ_prob := fun j ↦
      ((measurable_of_finite g).comp (hidx_meas j)).aemeasurable
    have hX_psd : ∀ j, ∀ᵐ ω ∂μ_prob, (X j ω).PosSemidef := fun j ↦
      Filter.Eventually.of_forall fun ω ↦
        (posSemidef_vecMulVec_self (u (idx j ω))).smul (inv_nonneg.mpr (hp (idx j ω)).le)
    have hu_sum : ∑ i : μ, Matrix.vecMulVec (u i) (u i) = 1 := by
      have hsym : (posDefInvSqrt B)ᵀ = posDefInvSqrt B := hB.isSymm_posDefInvSqrt.eq
      have hterm : ∑ i : μ, Matrix.vecMulVec (u i) (u i) =
          ∑ i : μ, posDefInvSqrt B * Matrix.vecMulVec (v i) (v i) * (posDefInvSqrt B)ᵀ :=
        Finset.sum_congr rfl fun i _ ↦ vecMulVec_mulVec (posDefInvSqrt B) (v i)
      rw [hterm, ← Finset.sum_mul, ← Finset.mul_sum, ← hB_sum, hsym]
      calc posDefInvSqrt B * B * posDefInvSqrt B
          = posDefInvSqrt B * (covSqrt B * covSqrt B) * posDefInvSqrt B := by
              rw [hB.posSemidef.covSqrt_mul_self]
        _ = (posDefInvSqrt B * covSqrt B) * (covSqrt B * posDefInvSqrt B) := by
              simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hB.posDefInvSqrt_mul_covSqrt, hB.covSqrt_mul_posDefInvSqrt, one_mul]
    have hsum_lev : ∑ i : μ, leverageScore B v i = (Fintype.card κ : ℝ) :=
      sum_leverageScore_eq_card v hB_sum hB
    have hLam_pos : 0 < importanceMismatch B v p := by
      have hk_pos : (0 : ℝ) < (Fintype.card κ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      have hsum_pos : 0 < ∑ i : μ, leverageScore B v i := hsum_lev ▸ hk_pos
      obtain ⟨i₀, _, hi₀⟩ :
          ∃ i ∈ (Finset.univ : Finset μ), 0 < leverageScore B v i := by
        by_contra hnot
        push Not at hnot
        linarith [Finset.sum_nonpos hnot]
      rw [importanceMismatch_def]
      exact lt_of_lt_of_le (div_pos hi₀ (hp i₀))
        (Finset.le_sup' (fun i : μ ↦ leverageScore B v i / p i) (Finset.mem_univ i₀))
    have hX_bdd : ∀ j, ∀ᵐ ω ∂μ_prob, ‖X j ω‖ ≤ importanceMismatch B v p :=
      fun j ↦ Filter.Eventually.of_forall fun ω ↦ by
        dsimp only [X, g]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hp (idx j ω)).le)]
        have hnorm_u : ‖Matrix.vecMulVec (u (idx j ω)) (u (idx j ω))‖ ≤
            leverageScore B v (idx j ω) := by
          calc ‖Matrix.vecMulVec (u (idx j ω)) (u (idx j ω))‖
              ≤ u (idx j ω) ⬝ᵥ u (idx j ω) := l2_opNorm_vecMulVec_self_le _
            _ = leverageScore B v (idx j ω) := by
                  rw [leverageScore_def]
                  exact invSqrt_mulVec_dot_self hB (v (idx j ω))
        calc (p (idx j ω))⁻¹ * ‖Matrix.vecMulVec (u (idx j ω)) (u (idx j ω))‖
            ≤ (p (idx j ω))⁻¹ * leverageScore B v (idx j ω) :=
              mul_le_mul_of_nonneg_left hnorm_u (inv_nonneg.mpr (hp (idx j ω)).le)
          _ = leverageScore B v (idx j ω) / p (idx j ω) := by rw [inv_mul_eq_div]
          _ ≤ importanceMismatch B v p := by
              rw [importanceMismatch_def]
              exact Finset.le_sup' (fun i : μ ↦ leverageScore B v i / p i) (Finset.mem_univ _)
    have hX_mean : ∀ j, ∫ ω, X j ω ∂μ_prob = 1 := fun j ↦ by
      rw [integral_comp_discrete (hidx_meas j) (hidx_law j) g]
      calc ∑ i : μ, p i • g i
          = ∑ i : μ, Matrix.vecMulVec (u i) (u i) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              dsimp only [g]
              rw [smul_smul, mul_inv_cancel₀ (hp i).ne', one_smul]
        _ = 1 := hu_sum
    have hprob := Matrix.matrix_chernoff_loewner_avg hs hX_ind hX_meas hX_psd hLam_pos hX_bdd
      hX_mean hδ.1 hδ.2
    have htail :
        2 * (Fintype.card κ : ℝ) *
          Real.exp (-(s : ℝ) * Matrix.chernoffUpperRate δ / importanceMismatch B v p) ≤
            ρ := by
      have hk_pos : (0 : ℝ) < (Fintype.card κ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      have hlog_le : Real.log (2 * (Fintype.card κ : ℝ) / ρ) ≤
          (s : ℝ) * Matrix.chernoffUpperRate δ / importanceMismatch B v p := by
        have hfac : 0 < δ ^ 2 / (3 * importanceMismatch B v p) := by
          have := hδ.1
          positivity
        have h1 : Real.log (2 * (Fintype.card κ : ℝ) / ρ) ≤
            (s : ℝ) * δ ^ 2 / (3 * importanceMismatch B v p) := by
          have hmul := mul_le_mul_of_nonneg_left hs_bound hfac.le
          have hcancel : (δ ^ 2 / (3 * importanceMismatch B v p)) *
              ((3 * importanceMismatch B v p / δ ^ 2) *
                Real.log (2 * (Fintype.card κ : ℝ) / ρ)) =
              Real.log (2 * (Fintype.card κ : ℝ) / ρ) := by
            field_simp [hδ.1.ne', hLam_pos.ne']
          rw [hcancel] at hmul
          calc Real.log (2 * (Fintype.card κ : ℝ) / ρ)
              ≤ (δ ^ 2 / (3 * importanceMismatch B v p)) * (s : ℝ) := hmul
            _ = (s : ℝ) * δ ^ 2 / (3 * importanceMismatch B v p) := by ring
        have h2 : (s : ℝ) * δ ^ 2 / (3 * importanceMismatch B v p) ≤
            (s : ℝ) * Matrix.chernoffUpperRate δ / importanceMismatch B v p := by
          have hrate := quadratic_rate_le_chernoffUpperRate hδ.1 hδ.2
          have hs0 : 0 ≤ (s : ℝ) := Nat.cast_nonneg s
          have h3 : (s : ℝ) * (δ ^ 2 / 3) / importanceMismatch B v p ≤
              (s : ℝ) * Matrix.chernoffUpperRate δ / importanceMismatch B v p :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hrate hs0) hLam_pos.le
          have hrew : (s : ℝ) * δ ^ 2 / (3 * importanceMismatch B v p) =
              (s : ℝ) * (δ ^ 2 / 3) / importanceMismatch B v p := by ring
          rwa [hrew]
        exact h1.trans h2
      have hexp :
          Real.exp (-(s : ℝ) * Matrix.chernoffUpperRate δ / importanceMismatch B v p) ≤
            ρ / (2 * (Fintype.card κ : ℝ)) := by
        have hneg_eq : -(s : ℝ) * Matrix.chernoffUpperRate δ / importanceMismatch B v p =
            -((s : ℝ) * Matrix.chernoffUpperRate δ / importanceMismatch B v p) := by ring
        have hneg : -(s : ℝ) * Matrix.chernoffUpperRate δ / importanceMismatch B v p ≤
            -Real.log (2 * (Fintype.card κ : ℝ) / ρ) := by
          rw [hneg_eq]
          exact neg_le_neg hlog_le
        calc Real.exp (-(s : ℝ) * Matrix.chernoffUpperRate δ / importanceMismatch B v p)
            ≤ Real.exp (-Real.log (2 * (Fintype.card κ : ℝ) / ρ)) :=
              Real.exp_le_exp.mpr hneg
          _ = (2 * (Fintype.card κ : ℝ) / ρ)⁻¹ := by
              rw [Real.exp_neg, Real.exp_log (div_pos (by positivity) hρ.1)]
          _ = ρ / (2 * (Fintype.card κ : ℝ)) := inv_div _ _
      calc 2 * (Fintype.card κ : ℝ) *
            Real.exp (-(s : ℝ) * Matrix.chernoffUpperRate δ / importanceMismatch B v p)
          ≤ 2 * (Fintype.card κ : ℝ) * (ρ / (2 * (Fintype.card κ : ℝ))) :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
        _ = ρ := mul_div_cancel₀ ρ (by positivity)
    have havg_eq : ∀ ω : Ω,
        (s : ℝ)⁻¹ • ∑ j : Fin s, X j ω =
          posDefInvSqrt B * sampledCoarseHessian v p (fun j ↦ idx j ω) * posDefInvSqrt B := by
      intro ω
      have hsym : (posDefInvSqrt B)ᵀ = posDefInvSqrt B := hB.isSymm_posDefInvSqrt.eq
      rw [sampledCoarseHessian_def, Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum,
        Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [X, g, u]
      rw [Matrix.mul_smul, Matrix.smul_mul, vecMulVec_mulVec, hsym]
    have hsub :
        {ω : Ω |
          (1 - δ) • (1 : Matrix κ κ ℝ) ≤ (s : ℝ)⁻¹ • ∑ j : Fin s, X j ω ∧
          (s : ℝ)⁻¹ • ∑ j : Fin s, X j ω ≤
            (1 + δ) • (1 : Matrix κ κ ℝ)} ⊆
        {ω : Ω | (1 - δ) • B ≤ sampledCoarseHessian v p (fun j ↦ idx j ω) ∧
          sampledCoarseHessian v p (fun j ↦ idx j ω) ≤ (1 + δ) • B} := by
      intro ω hω
      rw [Set.mem_ofPred_eq, havg_eq ω] at hω
      exact loewner_sandwich_of_whitened hB hω.1 hω.2
    exact (by linarith : 1 - ρ ≤ _).trans (hprob.trans (measureReal_mono hsub))

end CoarseHessianConcentration

section ProjectedGradientConcentration

private lemma invEnergyNorm_sq_eq_sum_sq_invSqrt {κ : Type*} [Fintype κ] [DecidableEq κ]
    {B : Matrix κ κ ℝ} (hB : B.PosDef) (u : κ → ℝ) :
    invEnergyNorm B u ^ 2 = ∑ k : κ, (posDefInvSqrt B *ᵥ u) k ^ 2 := by
  rw [invEnergyNorm_sq_of_posDef hB u, ← invSqrt_mulVec_dot_self hB u, dotProduct]
  refine Finset.sum_congr rfl fun k _ ↦ (sq _).symm

private lemma mulVec_invSqrt_sampledGrad_sub {μ κ : Type*} [Fintype κ] [DecidableEq κ]
    {s : ℕ} (hs : 0 < s) (B : Matrix κ κ ℝ) (v : μ → κ → ℝ) (ξ : μ → ℝ)
    (p : μ → ℝ) (S : Fin s → μ) (c : κ → ℝ) (k : κ) :
    (posDefInvSqrt B *ᵥ (sampledCoarseGrad v ξ p S - c)) k =
      (s : ℝ)⁻¹ * ∑ j : Fin s,
        ((posDefInvSqrt B *ᵥ ((p (S j))⁻¹ • (ξ (S j) • v (S j)))) k -
          (posDefInvSqrt B *ᵥ c) k) := by
  have hs0 : (s : ℝ) ≠ 0 := (Nat.cast_pos.mpr hs).ne'
  rw [sampledCoarseGrad_def, Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hs0, one_mul]
  simp only [← Matrix.mulVecLin_apply, map_sum, Finset.sum_apply]

/-- Exact second-moment identity for the importance-sampled projected gradient in the
`B⁻¹`-energy norm (`prop:projected-gradient-concentration`,
`eq:projected-gradient-second-moment`). -/
theorem projected_gradient_second_moment {μ κ Ω : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype μ] [MeasurableSpace μ] [DiscreteMeasurableSpace μ] [MeasurableSpace Ω]
    {μ_prob : Measure Ω} [IsProbabilityMeasure μ_prob] {B : Matrix κ κ ℝ}
    (v : μ → κ → ℝ) (ξ : μ → ℝ) (hB : B.PosDef) {s : ℕ} (hs : 0 < s)
    {p : μ → ℝ} (hp : ∀ i, 0 < p i) (idx : Fin s → Ω → μ)
    (hidx_ind : iIndepFun idx μ_prob) (hidx_meas : ∀ j, Measurable (idx j))
    (hidx_law : ∀ j i, μ_prob.real {ω | idx j ω = i} = p i) :
    ∫ ω, invEnergyNorm B (sampledCoarseGrad v ξ p (fun j ↦ idx j ω) -
        ∑ i : μ, ξ i • v i) ^ 2 ∂μ_prob =
      (s : ℝ)⁻¹ * (∑ i : μ, ξ i ^ 2 * leverageScore B v i / p i -
        invEnergyNorm B (∑ i : μ, ξ i • v i) ^ 2) := by
  have hs0 : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  let c : κ → ℝ := ∑ i : μ, ξ i • v i
  let w : μ → κ → ℝ := fun i ↦ posDefInvSqrt B *ᵥ ((p i)⁻¹ • (ξ i • v i))
  let yBar : κ → ℝ := posDefInvSqrt B *ᵥ c
  let Z : Fin s → κ → Ω → ℝ := fun j k ω ↦ w (idx j ω) k - yBar k
  have hZ_meas : ∀ j k, Measurable (Z j k) := fun j k ↦
    (measurable_of_finite fun i : μ ↦ w i k - yBar k).comp (hidx_meas j)
  have hZ_int : ∀ j₁ j₂ k, Integrable (fun ω ↦ Z j₁ k ω * Z j₂ k ω) μ_prob := by
    intro j₁ j₂ k
    refine Integrable.of_bound ((hZ_meas j₁ k).mul (hZ_meas j₂ k)).aestronglyMeasurable
      ((∑ i : μ, |w i k - yBar k|) * (∑ i : μ, |w i k - yBar k|)) ?_
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul
      (Finset.single_le_sum (f := fun i : μ ↦ |w i k - yBar k|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ (idx j₁ ω)))
      (Finset.single_le_sum (f := fun i : μ ↦ |w i k - yBar k|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ (idx j₂ ω)))
      (abs_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hsum_w_vec : ∑ i : μ, p i • w i = yBar := by
    dsimp only [yBar, c, w]
    simp only [← Matrix.mulVecLin_apply, ← map_smul, ← map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul, mul_inv_cancel₀ (hp i).ne', one_smul]
  have hZ_mean : ∀ j k, ∫ ω, Z j k ω ∂μ_prob = 0 := fun j k ↦ by
    have hmean_w : ∫ ω, w (idx j ω) k ∂μ_prob = yBar k := by
      rw [integral_comp_discrete (hidx_meas j) (hidx_law j) (fun i ↦ w i k)]
      have hcoord := congrFun hsum_w_vec k
      simpa only [Finset.sum_apply, Pi.smul_apply] using hcoord
    rw [integral_sub (integrable_comp_discrete (hidx_meas j) fun i ↦ w i k)
      (integrable_const (yBar k)), hmean_w, integral_const, probReal_univ, smul_eq_mul, one_mul,
      sub_self]
  have hZ_cross : ∀ j₁ j₂ k, j₁ ≠ j₂ →
      ∫ ω, Z j₁ k ω * Z j₂ k ω ∂μ_prob = 0 := fun j₁ j₂ k hne ↦ by
    have hind : IndepFun (Z j₁ k) (Z j₂ k) μ_prob :=
      (hidx_ind.indepFun hne).comp (measurable_of_finite fun i : μ ↦ w i k - yBar k)
        (measurable_of_finite fun i : μ ↦ w i k - yBar k)
    have hmul := hind.integral_mul_eq_mul_integral (hZ_meas j₁ k).aestronglyMeasurable
      (hZ_meas j₂ k).aestronglyMeasurable
    change ∫ ω, Z j₁ k ω * Z j₂ k ω ∂μ_prob =
      (∫ ω, Z j₁ k ω ∂μ_prob) * (∫ ω, Z j₂ k ω ∂μ_prob) at hmul
    rw [hmul, hZ_mean j₁ k, zero_mul]
  have hexpand : ∀ ω : Ω,
      invEnergyNorm B (sampledCoarseGrad v ξ p (fun j ↦ idx j ω) - c) ^ 2 =
        (s : ℝ)⁻¹ ^ 2 *
          ∑ k : κ, ∑ j₁ : Fin s, ∑ j₂ : Fin s, Z j₁ k ω * Z j₂ k ω := by
    intro ω
    rw [invEnergyNorm_sq_eq_sum_sq_invSqrt hB]
    simp_rw [mulVec_invSqrt_sampledGrad_sub hs B v ξ p (fun j ↦ idx j ω) c, mul_pow,
      ← Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [sq, Finset.sum_mul]
  change ∫ ω, invEnergyNorm B
      (sampledCoarseGrad v ξ p (fun j ↦ idx j ω) - c) ^ 2 ∂μ_prob =
    (s : ℝ)⁻¹ * (∑ i : μ, ξ i ^ 2 * leverageScore B v i / p i - invEnergyNorm B c ^ 2)
  simp_rw [hexpand]
  rw [integral_const_mul, integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun j₁ _ ↦
    integrable_finsetSum _ fun j₂ _ ↦ hZ_int j₁ j₂ k]
  have hsum_k :
      (∑ k : κ,
          ∫ ω, (∑ j₁ : Fin s, ∑ j₂ : Fin s, Z j₁ k ω * Z j₂ k ω) ∂μ_prob) =
        (s : ℝ) *
          (∑ i : μ, ξ i ^ 2 * leverageScore B v i / p i - invEnergyNorm B c ^ 2) := by
    have hdiag : ∀ k : κ,
        (∫ ω, ∑ j₁ : Fin s, ∑ j₂ : Fin s, Z j₁ k ω * Z j₂ k ω ∂μ_prob) =
          ∑ j : Fin s, ∫ ω, Z j k ω * Z j k ω ∂μ_prob := fun k ↦ by
      rw [integral_finsetSum _ fun j₁ _ ↦
        integrable_finsetSum _ fun j₂ _ ↦ hZ_int j₁ j₂ k]
      refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
      rw [integral_finsetSum _ fun j₂ _ ↦ hZ_int j₁ j₂ k,
        Finset.sum_eq_single j₁ (fun j₂ _ hne ↦ hZ_cross j₁ j₂ k hne.symm)
          (fun hmem ↦ absurd (Finset.mem_univ j₁) hmem)]
    simp_rw [hdiag]
    rw [Finset.sum_comm]
    have hj_val : ∀ j : Fin s,
        (∑ k : κ, ∫ ω, Z j k ω * Z j k ω ∂μ_prob) =
          ∑ i : μ, ξ i ^ 2 * leverageScore B v i / p i - invEnergyNorm B c ^ 2 := fun j ↦ by
      have hsub_sq : ∀ k : κ,
          (∫ ω, Z j k ω * Z j k ω ∂μ_prob) =
            (∫ ω, w (idx j ω) k ^ 2 ∂μ_prob) - yBar k ^ 2 := fun k ↦ by
        have hid : (fun ω ↦ Z j k ω * Z j k ω) =
            fun ω ↦ w (idx j ω) k ^ 2 - 2 * yBar k * w (idx j ω) k + yBar k ^ 2 := by
          ext ω; dsimp only [Z]; ring
        have h1 : Integrable (fun ω ↦ w (idx j ω) k ^ 2) μ_prob :=
          integrable_comp_discrete (hidx_meas j) fun i ↦ w i k ^ 2
        have h2 : Integrable (fun ω ↦ 2 * yBar k * w (idx j ω) k) μ_prob :=
          integrable_comp_discrete (hidx_meas j) fun i ↦ 2 * yBar k * w i k
        have hmean_w : ∫ ω, w (idx j ω) k ∂μ_prob = yBar k := by
          rw [integral_comp_discrete (hidx_meas j) (hidx_law j) (fun i ↦ w i k)]
          have hcoord := congrFun hsum_w_vec k
          simpa only [Finset.sum_apply, Pi.smul_apply] using hcoord
        rw [hid, integral_add (f := fun ω ↦ w (idx j ω) k ^ 2 - 2 * yBar k * w (idx j ω) k)
          (g := fun _ ↦ yBar k ^ 2) (h1.sub h2) (integrable_const _),
          integral_sub (f := fun ω ↦ w (idx j ω) k ^ 2)
          (g := fun ω ↦ 2 * yBar k * w (idx j ω) k) h1 h2,
          integral_const_mul, hmean_w, integral_const, probReal_univ, smul_eq_mul, one_mul]
        ring
      simp_rw [hsub_sq, Finset.sum_sub_distrib]
      have hfirst :
          (∑ k : κ, ∫ ω, w (idx j ω) k ^ 2 ∂μ_prob) =
            ∑ i : μ, ξ i ^ 2 * leverageScore B v i / p i := by
        have hk_int : ∀ k : κ,
            (∫ ω, w (idx j ω) k ^ 2 ∂μ_prob) = ∑ i : μ, p i * w i k ^ 2 := fun k ↦ by
          rw [integral_comp_discrete (hidx_meas j) (hidx_law j) fun i ↦ w i k ^ 2]
          rfl
        simp_rw [hk_int]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.mul_sum]
        have hw_dot : ∑ k : κ, w i k ^ 2 = ((p i)⁻¹ * ξ i) ^ 2 * leverageScore B v i := by
          have hscale : w i = ((p i)⁻¹ * ξ i) • (posDefInvSqrt B *ᵥ v i) := by
            dsimp only [w]
            rw [smul_smul, Matrix.mulVec_smul]
          calc ∑ k : κ, w i k ^ 2
              = ∑ k : κ, (((p i)⁻¹ * ξ i) * (posDefInvSqrt B *ᵥ v i) k) ^ 2 := by
                  refine Finset.sum_congr rfl fun k _ ↦ ?_
                  rw [hscale, Pi.smul_apply, smul_eq_mul]
            _ = ((p i)⁻¹ * ξ i) ^ 2 * ∑ k : κ, (posDefInvSqrt B *ᵥ v i) k ^ 2 := by
                  simp_rw [mul_pow, ← Finset.mul_sum]
            _ = ((p i)⁻¹ * ξ i) ^ 2 * leverageScore B v i := by
                  congr 1
                  rw [leverageScore_def, ← invSqrt_mulVec_dot_self hB (v i), dotProduct]
                  refine Finset.sum_congr rfl fun k _ ↦ sq _
        rw [hw_dot]
        field_simp [(hp i).ne']
      have hsecond : ∑ k : κ, yBar k ^ 2 = invEnergyNorm B c ^ 2 :=
        (invEnergyNorm_sq_eq_sum_sq_invSqrt hB c).symm
      rw [hfirst, hsecond]
    simp_rw [hj_val, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsum_k, ← mul_assoc, sq, mul_assoc (s : ℝ)⁻¹ (s : ℝ)⁻¹ (s : ℝ),
    inv_mul_cancel₀ hs0.ne', mul_one]

/-- **Projected-gradient concentration** (`prop:projected-gradient-concentration`,
`eq:projected-gradient-concentration`): with probability at least `1 - ρ`,
`‖c_{S,p}(x) - c‖_{B⁻¹} ≤
  √(((s * ρ)⁻¹) * (∑ i, ξ_i² s_i / p_i - ‖c‖_{B⁻¹}²))`. -/
theorem projected_gradient_concentration {μ κ Ω : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype μ] [MeasurableSpace μ] [DiscreteMeasurableSpace μ] [MeasurableSpace Ω]
    {μ_prob : Measure Ω} [IsProbabilityMeasure μ_prob] {B : Matrix κ κ ℝ}
    (v : μ → κ → ℝ) (ξ : μ → ℝ) (hB : B.PosDef) {s : ℕ} (hs : 0 < s)
    {p : μ → ℝ} (hp : ∀ i, 0 < p i) (idx : Fin s → Ω → μ)
    (hidx_ind : iIndepFun idx μ_prob) (hidx_meas : ∀ j, Measurable (idx j))
    (hidx_law : ∀ j i, μ_prob.real {ω | idx j ω = i} = p i) {ρ : ℝ} (hρ : 0 < ρ) :
    1 - ρ ≤ μ_prob.real {ω |
      invEnergyNorm B
          (sampledCoarseGrad v ξ p (fun j ↦ idx j ω) - ∑ i : μ, ξ i • v i) ≤
        Real.sqrt (((s : ℝ) * ρ)⁻¹ * (∑ i : μ, ξ i ^ 2 * leverageScore B v i / p i -
          invEnergyNorm B (∑ i : μ, ξ i • v i) ^ 2))} := by
  have hs0 : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  let c : κ → ℝ := ∑ i : μ, ξ i • v i
  let f : Ω → ℝ :=
    fun ω ↦ invEnergyNorm B (sampledCoarseGrad v ξ p (fun j ↦ idx j ω) - c)
  let V : ℝ := ∑ i : μ, ξ i ^ 2 * leverageScore B v i / p i - invEnergyNorm B c ^ 2
  let bound : ℝ := Real.sqrt (((s : ℝ) * ρ)⁻¹ * V)
  have hmom : ∫ ω, f ω ^ 2 ∂μ_prob = (s : ℝ)⁻¹ * V :=
    projected_gradient_second_moment v ξ hB hs hp idx hidx_ind hidx_meas hidx_law
  have hmeas_g : Measurable fun ω ↦ sampledCoarseGrad v ξ p (fun j ↦ idx j ω) - c := by
    let g_grad : μ → κ → ℝ := fun i ↦ (p i)⁻¹ • (ξ i • v i)
    have hsum : Measurable fun ω ↦ ∑ j : Fin s, g_grad (idx j ω) :=
      Finset.measurable_sum _ fun j _ ↦ (measurable_of_finite g_grad).comp (hidx_meas j)
    have heq : (fun ω ↦ sampledCoarseGrad v ξ p (fun j ↦ idx j ω) - c) =
        fun ω ↦ (s : ℝ)⁻¹ • (∑ j : Fin s, g_grad (idx j ω)) - c := by
      ext ω
      rw [sampledCoarseGrad_def]
    rw [heq]
    exact (hsum.const_smul (s : ℝ)⁻¹).sub_const c
  have hint_sq : Integrable (fun ω ↦ f ω ^ 2) μ_prob := by
    let g_grad : μ → κ → ℝ := fun i ↦ (p i)⁻¹ • (ξ i • v i)
    let M_vec : κ → ℝ := fun k ↦ ∑ _j : Fin s, ∑ i : μ, |g_grad i k|
    let bound_val : ℝ := invEnergyNorm B (M_vec + fun k ↦ |c k|) ^ 2 +
      ∑ k : κ, ∑ l : κ, |B⁻¹ k l| * (M_vec k + |c k|) * (M_vec l + |c l|)
    have hmeas_f2 : Measurable fun ω ↦ f ω ^ 2 := by
      have hsq : (fun ω ↦ f ω ^ 2) = fun ω ↦
          (sampledCoarseGrad v ξ p (fun j ↦ idx j ω) - c) ⬝ᵥ
            (B⁻¹ *ᵥ (sampledCoarseGrad v ξ p (fun j ↦ idx j ω) - c)) := by
        ext ω
        dsimp only [f]
        rw [invEnergyNorm_sq_of_posDef hB, energySq_def]
      rw [hsq]
      refine Finset.measurable_sum _ fun k _ ↦ Measurable.mul
        ((measurable_pi_apply k).comp hmeas_g)
        (Finset.measurable_sum _ fun l _ ↦
          ((measurable_pi_apply l).comp hmeas_g).const_mul (B⁻¹ k l))
    refine Integrable.of_bound hmeas_f2.aestronglyMeasurable bound_val ?_
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    have hnn : 0 ≤ f ω ^ 2 := sq_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg hnn, invEnergyNorm_sq_of_posDef hB, energySq_def]
    have hcoord : ∀ k : κ,
        |(sampledCoarseGrad v ξ p (fun j ↦ idx j ω) - c) k| ≤
          M_vec k + |c k| := fun k ↦ by
      rw [sampledCoarseGrad_def, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hs0.le)]
      have hs_ge1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
      have hinv_le1 : (s : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs_ge1
      calc (s : ℝ)⁻¹ * |∑ j : Fin s, g_grad (idx j ω) k|
          ≤ 1 * |∑ j : Fin s, g_grad (idx j ω) k| :=
            mul_le_mul_of_nonneg_right hinv_le1 (abs_nonneg _)
        _ = |∑ j : Fin s, g_grad (idx j ω) k| := one_mul _
        _ ≤ ∑ j : Fin s, |g_grad (idx j ω) k| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ M_vec k := Finset.sum_le_sum fun j _ ↦
            Finset.single_le_sum (f := fun i : μ ↦ |g_grad i k|) (fun _ _ ↦ abs_nonneg _)
              (Finset.mem_univ (idx j ω))
    have hdot_le :
        (sampledCoarseGrad v ξ p (fun j ↦ idx j ω) - c) ⬝ᵥ
            (B⁻¹ *ᵥ (sampledCoarseGrad v ξ p (fun j ↦ idx j ω) - c)) ≤
          ∑ k : κ, ∑ l : κ, |B⁻¹ k l| * (M_vec k + |c k|) * (M_vec l + |c l|) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦ ?_
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_mul]
      calc |(sampledCoarseGrad v ξ p (fun j ↦ idx j ω) - c) k| *
            (|B⁻¹ k l| * |(sampledCoarseGrad v ξ p (fun j ↦ idx j ω) - c) l|)
          ≤ (M_vec k + |c k|) * (|B⁻¹ k l| * (M_vec l + |c l|)) :=
            mul_le_mul (hcoord k) (mul_le_mul_of_nonneg_left (hcoord l) (abs_nonneg _))
              (by positivity) (by positivity)
        _ = |B⁻¹ k l| * (M_vec k + |c k|) * (M_vec l + |c l|) := by ring
    exact hdot_le.trans (le_add_of_nonneg_left (sq_nonneg _))
  have hV_nonneg : 0 ≤ (s : ℝ)⁻¹ * V := by
    rw [← hmom]
    exact integral_nonneg fun ω ↦ sq_nonneg (f ω)
  have harg_nonneg : 0 ≤ ((s : ℝ) * ρ)⁻¹ * V := by
    have hrew : ((s : ℝ) * ρ)⁻¹ * V = ρ⁻¹ * ((s : ℝ)⁻¹ * V) := by ring
    rw [hrew]
    exact mul_nonneg (inv_nonneg.mpr hρ.le) hV_nonneg
  have htail_le : μ_prob.real {ω | bound < f ω} ≤ ρ := by
    by_cases hV_pos : 0 < ((s : ℝ) * ρ)⁻¹ * V
    · have hb_pos : 0 < bound := Real.sqrt_pos.mpr hV_pos
      have hb_sq : bound ^ 2 = ((s : ℝ) * ρ)⁻¹ * V := Real.sq_sqrt harg_nonneg
      have hb_sq_pos : 0 < bound ^ 2 := by positivity
      have hsub : {ω | bound < f ω} ⊆ {ω | bound ^ 2 ≤ f ω ^ 2} := fun ω hω ↦
        (sq_le_sq₀ hb_pos.le (invEnergyNorm_nonneg B _)).mpr hω.le
      have hmarkov : bound ^ 2 * μ_prob.real {ω | bound ^ 2 ≤ f ω ^ 2} ≤
          ∫ ω, f ω ^ 2 ∂μ_prob :=
        mul_meas_ge_le_integral_of_nonneg
          (Filter.Eventually.of_forall fun ω ↦ sq_nonneg (f ω)) hint_sq (bound ^ 2)
      rw [hmom] at hmarkov
      have h1 : μ_prob.real {ω | bound ^ 2 ≤ f ω ^ 2} ≤ ((s : ℝ)⁻¹ * V) / bound ^ 2 :=
        (le_div_iff₀' hb_sq_pos).mpr hmarkov
      have hdiv_eq : ((s : ℝ)⁻¹ * V) / bound ^ 2 = ρ := by
        rw [hb_sq]
        have hV_ne : V ≠ 0 := by
          intro h0
          rw [h0, mul_zero] at hV_pos
          exact lt_irrefl 0 hV_pos
        field_simp [hs0.ne', hρ.ne', hV_ne]
      exact (measureReal_mono hsub).trans (h1.trans_eq hdiv_eq)
    · have harg0 : ((s : ℝ) * ρ)⁻¹ * V = 0 :=
        le_antisymm (not_lt.mp hV_pos) harg_nonneg
      have hV0 : (s : ℝ)⁻¹ * V = 0 := by
        have hrew : ((s : ℝ) * ρ)⁻¹ * V = ρ⁻¹ * ((s : ℝ)⁻¹ * V) := by ring
        rw [hrew, mul_eq_zero] at harg0
        exact harg0.resolve_left (inv_ne_zero hρ.ne')
      have hb0 : bound = 0 := by dsimp only [bound]; rw [harg0, Real.sqrt_zero]
      have hint0 : ∫ ω, f ω ^ 2 ∂μ_prob = 0 := hmom.trans hV0
      have hae0 : ∀ᵐ ω ∂μ_prob, f ω ^ 2 = 0 :=
        (integral_eq_zero_iff_of_nonneg (fun ω ↦ sq_nonneg (f ω)) hint_sq).mp hint0
      have hnull : μ_prob.real {ω | bound < f ω} = 0 := by
        rw [measureReal_eq_zero_iff]
        refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hae0)
        simp only [Set.mem_ofPred_eq, hb0] at hω ⊢
        exact pow_ne_zero 2 hω.ne'
      linarith
  have hcompl : {ω | f ω ≤ bound} = {ω | bound < f ω}ᶜ := by
    ext ω
    simp [not_lt]
  have hmeas_lt : MeasurableSet {ω | bound < f ω} := by
    have hmeas_f : Measurable f := by
      have hf_eq : f = fun ω ↦ Real.sqrt
          ((sampledCoarseGrad v ξ p (fun j ↦ idx j ω) - c) ⬝ᵥ
            (B⁻¹ *ᵥ (sampledCoarseGrad v ξ p (fun j ↦ idx j ω) - c))) := by
        ext ω
        simp only [f, invEnergyNorm_def, energyNorm_def, energySq_def]
      rw [hf_eq]
      refine (Finset.measurable_sum _ fun k _ ↦ Measurable.mul
        ((measurable_pi_apply k).comp hmeas_g)
        (Finset.measurable_sum _ fun l _ ↦
          ((measurable_pi_apply l).comp hmeas_g).const_mul (B⁻¹ k l))).sqrt
    exact hmeas_f measurableSet_Ioi
  rw [hcompl, measureReal_compl hmeas_lt, probReal_univ]
  linarith

end ProjectedGradientConcentration

section NonVacuityWitness

private lemma prob_fin2_uniform :
    IsProbabilityMeasure (((2 : ℝ≥0∞)⁻¹ • Measure.count : Measure (Fin 2))) := by
  refine ⟨?_⟩
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.count_univ,
    ENat.card_eq_coe_fintype_card, Fintype.card_fin, Nat.cast_ofNat, ENat.toENNReal_ofNat]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-- **Joint non-vacuity witness** on the 72-fold uniform product space `Fin 72 → Fin 2` with
`v 0 = ![1, 0]`, `v 1 = ![0, 1]`, `B = 1`, `ξ = ![1, 2]`, `δ = 1 / 2`, `ρ = 1 / 2`: all
hypotheses of `coarse_hessian_concentration` and `projected_gradient_concentration` hold jointly,
yielding nontrivial probability bounds `1 / 2 ≤ μ_prob.real {ω | ...}`. -/
theorem exists_nontrivial_sampling_concentration_witness :
    ∃ (μ_prob : Measure (Fin 72 → Fin 2)) (B : Matrix (Fin 2) (Fin 2) ℝ)
      (v : Fin 2 → Fin 2 → ℝ) (ξ : Fin 2 → ℝ) (p : Fin 2 → ℝ)
      (idx : Fin 72 → (Fin 72 → Fin 2) → Fin 2),
      IsProbabilityMeasure μ_prob ∧ B = ∑ i : Fin 2, Matrix.vecMulVec (v i) (v i) ∧
      B.PosDef ∧ (∀ i, 0 < p i) ∧ iIndepFun idx μ_prob ∧ (∀ j, Measurable (idx j)) ∧
      (∀ j i, μ_prob.real {ω | idx j ω = i} = p i) ∧
      (3 * importanceMismatch B v p / (1 / 2 : ℝ) ^ 2) *
        Real.log (2 * (Fintype.card (Fin 2) : ℝ) / (1 / 2 : ℝ)) ≤ (72 : ℝ) ∧
      1 - (1 / 2 : ℝ) ≤ μ_prob.real {ω |
        (1 - (1 / 2 : ℝ)) • B ≤ sampledCoarseHessian v p (fun j ↦ idx j ω) ∧
        sampledCoarseHessian v p (fun j ↦ idx j ω) ≤ (1 + (1 / 2 : ℝ)) • B} ∧
      1 - (1 / 2 : ℝ) ≤ μ_prob.real {ω |
        invEnergyNorm B
            (sampledCoarseGrad v ξ p (fun j ↦ idx j ω) - ∑ i : Fin 2, ξ i • v i) ≤
          Real.sqrt (((72 : ℝ) * (1 / 2 : ℝ))⁻¹ *
            (∑ i : Fin 2, ξ i ^ 2 * leverageScore B v i / p i -
              invEnergyNorm B (∑ i : Fin 2, ξ i • v i) ^ 2))} := by
  let μ₀ : Measure (Fin 2) := (2 : ℝ≥0∞)⁻¹ • Measure.count
  have hμ₀ : IsProbabilityMeasure μ₀ := prob_fin2_uniform
  let μ_prob : Measure (Fin 72 → Fin 2) := Measure.pi (fun _ : Fin 72 ↦ μ₀)
  have hμ_prob : IsProbabilityMeasure μ_prob := inferInstance
  let v : Fin 2 → Fin 2 → ℝ := fun i ↦ if i = 0 then ![1, 0] else ![0, 1]
  let B : Matrix (Fin 2) (Fin 2) ℝ := 1
  let ξ : Fin 2 → ℝ := ![1, 2]
  let p : Fin 2 → ℝ := fun _ ↦ (2 : ℝ)⁻¹
  let idx : Fin 72 → (Fin 72 → Fin 2) → Fin 2 := fun j ω ↦ ω j
  have hB_sum : B = ∑ i : Fin 2, Matrix.vecMulVec (v i) (v i) := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [B, v, Fin.sum_univ_two]
  have hB : B.PosDef := Matrix.PosDef.one
  have hp : ∀ i, 0 < p i := fun _ ↦ by norm_num
  have hidx_ind : iIndepFun idx μ_prob :=
    ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin 72 ↦ μ₀) (X := fun _ x ↦ x)
      fun _ ↦ measurable_id.aemeasurable
  have hidx_meas : ∀ j, Measurable (idx j) := fun j ↦ measurable_pi_apply j
  have hidx_law : ∀ j i, μ_prob.real {ω | idx j ω = i} = p i := fun j i ↦ by
    have hset : {ω : Fin 72 → Fin 2 | idx j ω = i} =
        Set.pi Set.univ fun k : Fin 72 ↦ if k = j then ({i} : Set (Fin 2)) else Set.univ := by
      ext ω
      simp [idx]
    rw [hset, Measure.real, Measure.pi_pi]
    have hprod :
        (∏ k : Fin 72, μ₀ (if k = j then ({i} : Set (Fin 2)) else Set.univ)) =
          μ₀ {i} := by
      rw [Finset.prod_eq_single j]
      · simp
      · intro k _ hk
        simp [hk]
      · intro hmem
        exact absurd (Finset.mem_univ j) hmem
    rw [hprod]
    simp [μ₀, p]
  have hlev : ∀ i : Fin 2, leverageScore B v i = 1 := fun i ↦ by
    fin_cases i <;> simp [leverageScore_def, energySq_def, B, v, dotProduct, Fin.sum_univ_two]
  have hLam : importanceMismatch B v p = 2 := by
    rw [importanceMismatch_def]
    have hconst : ∀ i : Fin 2, leverageScore B v i / p i = 2 := fun i ↦ by
      rw [hlev i]
      norm_num [p]
    simp_rw [hconst]
    exact Finset.sup'_const _ _
  have hs_bound :
      (3 * importanceMismatch B v p / (1 / 2 : ℝ) ^ 2) *
        Real.log (2 * (Fintype.card (Fin 2) : ℝ) / (1 / 2 : ℝ)) ≤ (72 : ℝ) := by
    rw [hLam, Fintype.card_fin]
    have hexp3 : (8 : ℝ) < Real.exp 3 := by
      have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3) 4
      simp [Finset.sum_range_succ, Nat.factorial] at hsum
      linarith
    have hlog8 : Real.log 8 < 3 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp3
    norm_num at hlog8 ⊢
    linarith
  have hconc1 := coarse_hessian_concentration v hB_sum hB (by norm_num : 0 < 72) hp idx
    hidx_ind hidx_meas hidx_law ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    hs_bound
  have hconc2 := projected_gradient_concentration v ξ hB (by norm_num : 0 < 72) hp idx
    hidx_ind hidx_meas hidx_law (by norm_num : (0 : ℝ) < 1 / 2)
  exact ⟨μ_prob, B, v, ξ, p, idx, hμ_prob, hB_sum, hB, hp, hidx_ind, hidx_meas, hidx_law,
    hs_bound, hconc1, hconc2⟩

end NonVacuityWitness

end Papers.arxiv_2611_12667
