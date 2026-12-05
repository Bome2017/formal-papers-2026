module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Romain Azaïs, Benoît Henry, Henri Péchoux,
"Mean squared error reduction of (plug-in) look-ahead estimators for Markov chains",
arXiv:2610.04069 (v1), https://arxiv.org/abs/2610.04069. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See Papers/arxiv-2610.04069/README.md.
-/

public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2610_04069.KnownKernel.Basic
public import TauCeti.Probability.MarkovChain.Period

import PaperLib.Probability.MarkovChain.PositiveRecurrence
import Mathlib.Algebra.Order.Star.Real
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Papers.arxiv_2610_04069.KnownKernel.MixingAndCov

/-!
# Known-Kernel Look-Ahead Estimators: Aggregation and Optimal Weights

Formalizes Subsection 2.4 (`subsec:known-kernel-aggregation` in `sec-theory-known-kernel.tex`)
and Appendices A.5-A.7 (`appendix1.tex`) in `arXiv:2610.04069v1`:

* **Aggregated look-ahead estimator and covariance matrix**: `aggregatedLookAheadEst`,
  `aggCovMatrix`, `optimalAggWeights`, `variance_aggregatedLookAheadEst_eq_dotProduct`,
  `aggCovMatrix_posSemidef`, and `aggCovMatrix_isUnit_iff_posDef`.
* **Proposition 2.10 (`prop:optimal-weights`)**: `prop_2_10_optimal_weights_matrix` and
  `prop_2_10_optimal_weights`, characterizing the unique variance-minimizing weights summing to `1`.
* **Lemma A.2 (`lem:span-empirical`)**: `finSuppVecSubmodule`, `empMeasureVec`,
  `admissibleEmpiricalSet`, `lem_a_2_span_empirical_iid`, `lem_a_2_span_empirical_markov`, and
  `lem_a_2_span_empirical`.
* **Proposition 2.11 (`prop:invertibility-sigma`)**: `prop_2_11_invertibility_sigma` and
  `prop_2_11_invertibility_sigma_posDef`, characterizing invertibility and positive definiteness of
  `aggCovMatrix` via linear independence of `{1} ∪ {P^k f : k ∈ I}`.
* **Propositions 2.12 and 2.13 (`prop:covariance-iid`, `prop:covariance-markov`)**:
  `prop_2_12_covariance_iid` and `prop_2_13_covariance_markov`, giving exact finite-`n` formulas for
  `Cov(\hat{π}_n^k(f), \hat{π}_n^l(f))`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2610_04069

/-! ### 1. Aggregated Estimator, Covariance Matrix, and Variance Quadratic Form -/

section AggregationDefs

variable {𝒳 Ω : Type*} [MeasurableSpace 𝒳]

/-- Aggregated look-ahead estimator `\hat{π}_n^λ(f) = ∑_{k ∈ I} λ_k \hat{π}_n^k(f)` over a finite
set of horizons `I ⊂ ℕ`. -/
def aggregatedLookAheadEst (P : Kernel 𝒳 𝒳) (X : ℕ → Ω → 𝒳) (I : Finset ℕ) (lam : I → ℝ)
    (n : ℕ) (f : 𝒳 → ℝ) (ω : Ω) : ℝ :=
  ∑ k : I, lam k * lookAheadFunEst P X k.1 n f ω

/-- Definitional unfolding of `aggregatedLookAheadEst`. -/
theorem aggregatedLookAheadEst_def (P : Kernel 𝒳 𝒳) (X : ℕ → Ω → 𝒳) (I : Finset ℕ)
    (lam : I → ℝ) (n : ℕ) (f : 𝒳 → ℝ) (ω : Ω) :
    aggregatedLookAheadEst P X I lam n f ω =
      ∑ k : I, lam k * lookAheadFunEst P X k.1 n f ω := by rfl

/-- Function-level unfolding of `aggregatedLookAheadEst`. -/
theorem aggregatedLookAheadEst_eq (P : Kernel 𝒳 𝒳) (X : ℕ → Ω → 𝒳) (I : Finset ℕ)
    (lam : I → ℝ) (n : ℕ) (f : 𝒳 → ℝ) :
    aggregatedLookAheadEst P X I lam n f =
      fun ω ↦ ∑ k : I, lam k * lookAheadFunEst P X k.1 n f ω := by rfl

/-- Covariance matrix `Σ(f) = (Cov(\hat{π}_n^k(f), \hat{π}_n^l(f)))_{k, l ∈ I}` of the
look-ahead estimators indexed by `I`. -/
def aggCovMatrix [MeasurableSpace Ω] (P : Kernel 𝒳 𝒳) (X : ℕ → Ω → 𝒳) (I : Finset ℕ)
    (n : ℕ) (f : 𝒳 → ℝ) (Q : Measure Ω) : Matrix I I ℝ :=
  Matrix.of fun k l : I ↦ cov[lookAheadFunEst P X k.1 n f, lookAheadFunEst P X l.1 n f; Q]

/-- Definitional unfolding of `aggCovMatrix`. -/
theorem aggCovMatrix_def [MeasurableSpace Ω] (P : Kernel 𝒳 𝒳) (X : ℕ → Ω → 𝒳) (I : Finset ℕ)
    (n : ℕ) (f : 𝒳 → ℝ) (Q : Measure Ω) :
    aggCovMatrix P X I n f Q =
      Matrix.of fun k l : I ↦
        cov[lookAheadFunEst P X k.1 n f, lookAheadFunEst P X l.1 n f; Q] := by rfl

/-- Entrywise evaluation of `aggCovMatrix`. -/
@[simp]
theorem aggCovMatrix_apply [MeasurableSpace Ω] (P : Kernel 𝒳 𝒳) (X : ℕ → Ω → 𝒳) (I : Finset ℕ)
    (n : ℕ) (f : 𝒳 → ℝ) (Q : Measure Ω) (k l : I) :
    aggCovMatrix P X I n f Q k l =
      cov[lookAheadFunEst P X k.1 n f, lookAheadFunEst P X l.1 n f; Q] := by rfl

/-- Optimal aggregation weights `λ^* = (1ᵀ S⁻¹ 1)⁻¹ S⁻¹ 1` for a matrix `S`. -/
def optimalAggWeights {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Matrix ι ι ℝ) : ι → ℝ :=
  ((1 : ι → ℝ) ⬝ᵥ (S⁻¹ *ᵥ (1 : ι → ℝ)))⁻¹ • (S⁻¹ *ᵥ (1 : ι → ℝ))

/-- Definitional unfolding of `optimalAggWeights`. -/
theorem optimalAggWeights_def {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Matrix ι ι ℝ) :
    optimalAggWeights S = ((1 : ι → ℝ) ⬝ᵥ (S⁻¹ *ᵥ (1 : ι → ℝ)))⁻¹ • (S⁻¹ *ᵥ (1 : ι → ℝ)) := by
  rfl

end AggregationDefs

section VarianceAndPosDef

variable {𝒳 Ω : Type*} [MeasurableSpace 𝒳] [MeasurableSpace Ω]

private lemma memLp_aggregatedLookAheadEst {P : Kernel 𝒳 𝒳} {X : ℕ → Ω → 𝒳} {I : Finset ℕ}
    (lam : I → ℝ) {n : ℕ} {f : 𝒳 → ℝ} {Q : Measure Ω}
    (hL2 : ∀ k : I, MemLp (lookAheadFunEst P X k.1 n f) 2 Q) :
    MemLp (aggregatedLookAheadEst P X I lam n f) 2 Q := by
  rw [aggregatedLookAheadEst_eq, show (fun ω ↦ ∑ k : I, lam k * lookAheadFunEst P X k.1 n f ω) =
      ∑ k : I, fun ω ↦ lam k * lookAheadFunEst P X k.1 n f ω by ext ω; simp]
  exact memLp_finsetSum' _ fun k _ ↦ (hL2 k).const_mul (lam k)

/-- Variance of the aggregated look-ahead estimator as a quadratic form in `aggCovMatrix`. -/
theorem variance_aggregatedLookAheadEst_eq_dotProduct {P : Kernel 𝒳 𝒳} {X : ℕ → Ω → 𝒳}
    {I : Finset ℕ} (lam : I → ℝ) {n : ℕ} {f : 𝒳 → ℝ} {Q : Measure Ω} [IsProbabilityMeasure Q]
    (hL2 : ∀ k : I, MemLp (lookAheadFunEst P X k.1 n f) 2 Q) :
    Var[aggregatedLookAheadEst P X I lam n f; Q] =
      lam ⬝ᵥ ((aggCovMatrix P X I n f Q) *ᵥ lam) := by
  rw [aggregatedLookAheadEst_eq,
    variance_fun_sum (fun k : I ↦ (hL2 k).const_mul (lam k))]
  simp only [covariance_const_mul_left, covariance_const_mul_right, dotProduct, Matrix.mulVec,
    aggCovMatrix_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  ring

/-- `aggCovMatrix` is symmetric (hence Hermitian). -/
theorem aggCovMatrix_isHermitian (P : Kernel 𝒳 𝒳) (X : ℕ → Ω → 𝒳) (I : Finset ℕ)
    (n : ℕ) (f : 𝒳 → ℝ) (Q : Measure Ω) :
    (aggCovMatrix P X I n f Q).IsHermitian := by
  ext k l
  simp only [Matrix.conjTranspose_apply, aggCovMatrix_apply, star_trivial]
  exact covariance_comm _ _

/-- `aggCovMatrix` is positive semidefinite when each constituent look-ahead estimator lies in
`L²(Q)`. -/
theorem aggCovMatrix_posSemidef {P : Kernel 𝒳 𝒳} {X : ℕ → Ω → 𝒳} {I : Finset ℕ} {n : ℕ}
    {f : 𝒳 → ℝ} {Q : Measure Ω} [IsProbabilityMeasure Q]
    (hL2 : ∀ k : I, MemLp (lookAheadFunEst P X k.1 n f) 2 Q) :
    (aggCovMatrix P X I n f Q).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (aggCovMatrix_isHermitian P X I n f Q) fun lam ↦ ?_
  rw [star_trivial, ← variance_aggregatedLookAheadEst_eq_dotProduct lam hL2]
  exact variance_nonneg _ Q

/-- `aggCovMatrix` is a unit (invertible) if and only if it is positive definite. -/
theorem aggCovMatrix_isUnit_iff_posDef {P : Kernel 𝒳 𝒳} {X : ℕ → Ω → 𝒳} {I : Finset ℕ} {n : ℕ}
    {f : 𝒳 → ℝ} {Q : Measure Ω} [IsProbabilityMeasure Q]
    (hL2 : ∀ k : I, MemLp (lookAheadFunEst P X k.1 n f) 2 Q) :
    IsUnit (aggCovMatrix P X I n f Q) ↔ (aggCovMatrix P X I n f Q).PosDef :=
  (aggCovMatrix_posSemidef hL2).posDef_iff_isUnit.symm

end VarianceAndPosDef

section Unbiasedness

variable {𝒳 Ω : Type*} [MeasurableSpace 𝒳] [Countable 𝒳] [MeasurableSingletonClass 𝒳]
  [MeasurableSpace Ω]

/-- Stationary functional look-ahead estimators `lookAheadFunEst P X k n f` are unbiased for
`∫ y, f y ∂π` when `f ∈ L²(π)` and `0 < n`. -/
theorem integral_lookAheadFunEst_eq {P : Kernel 𝒳 𝒳} [IsMarkovKernel P] {π : Measure 𝒳}
    [IsProbabilityMeasure π] (hπ : P.Invariant π) {X : ℕ → Ω → 𝒳} {Q : Measure Ω}
    (hscheme : IsIidScheme X π Q ∨ IsMarkovScheme X π P Q) {f : 𝒳 → ℝ} (hf : MemLp f 2 π)
    {n : ℕ} (hn : 0 < n) (k : ℕ) :
    ∫ ω, lookAheadFunEst P X k n f ω ∂Q = ∫ y, f y ∂π := by
  have hlaw_i (i : ℕ) (hi : 1 ≤ i) : HasLaw (X i) π Q := by
    rcases hscheme with hiid | hmc
    · exact (isIidScheme_iff.mp hiid).1 i hi
    · exact hmc.hasLaw_stationary hπ hi
  have hg_mem : MemLp ((P ^ k).integralOp f) 2 π := memLp_integralOp_pow hπ hf k
  have hg_int : Integrable ((P ^ k).integralOp f) π := hg_mem.integrable one_le_two
  have hint_i (i : ℕ) (hi : 1 ≤ i) : Integrable (fun ω ↦ (P ^ k).integralOp f (X i ω)) Q :=
    (hlaw_i i hi).integrable_comp hg_int
  have hmean_i (i : ℕ) (hi : 1 ≤ i) :
      ∫ ω, (P ^ k).integralOp f (X i ω) ∂Q = ∫ y, f y ∂π := by
    have hc := (hlaw_i i hi).integral_comp hg_int.aestronglyMeasurable
    exact hc.trans (integral_integralOp_pow_eq hπ hf k)
  simp_rw [lookAheadFunEst_def, integral_const_mul]
  rw [integral_finsetSum _ fun i hi ↦ hint_i i (Finset.mem_Icc.mp hi).1,
    Finset.sum_congr rfl fun i hi ↦ hmean_i i (Finset.mem_Icc.mp hi).1,
    Finset.sum_const, Nat.card_Icc, show n + 1 - 1 = n by omega, nsmul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_mul]

/-- When `∑ k : I, lam k = 1`, the aggregated look-ahead estimator remains unbiased for
`∫ y, f y ∂π` under stationary i.i.d. or Markovian data. -/
theorem integral_aggregatedLookAheadEst_eq {P : Kernel 𝒳 𝒳} [IsMarkovKernel P] {π : Measure 𝒳}
    [IsProbabilityMeasure π] (hπ : P.Invariant π) {X : ℕ → Ω → 𝒳} {Q : Measure Ω}
    (hscheme : IsIidScheme X π Q ∨ IsMarkovScheme X π P Q) {I : Finset ℕ} {lam : I → ℝ}
    (hlam : ∑ k : I, lam k = 1) {f : 𝒳 → ℝ} (hf : MemLp f 2 π) {n : ℕ} (hn : 0 < n) :
    ∫ ω, aggregatedLookAheadEst P X I lam n f ω ∂Q = ∫ y, f y ∂π := by
  have : IsProbabilityMeasure Q := by
    rcases hscheme with hiid | hmc
    · exact hiid.isProbabilityMeasure
    · exact hmc.isProbabilityMeasure
  have hint_k (k : I) : Integrable (fun ω ↦ lam k * lookAheadFunEst P X k.1 n f ω) Q := by
    have hmem : MemLp (lookAheadFunEst P X k.1 n f) 2 Q := by
      rcases hscheme with hiid | hmc
      · exact (prop_2_8_variance_iid_functional hπ hiid hf hn k.1).1
      · have hmem_op := memLp_integralOp_pow hπ hf k.1
        have hsum : MemLp (fun ω ↦ ∑ i ∈ Finset.Icc 1 n, (P ^ k.1).integralOp f (X i ω)) 2 Q := by
          rw [show (fun ω ↦ ∑ i ∈ Finset.Icc 1 n, (P ^ k.1).integralOp f (X i ω)) =
              ∑ i ∈ Finset.Icc 1 n, fun ω ↦ (P ^ k.1).integralOp f (X i ω) by ext ω; simp]
          exact memLp_finsetSum' _ fun i hi ↦
            (hmc.hasLaw_stationary hπ (Finset.mem_Icc.mp hi).1).memLp_comp hmem_op
        rw [lookAheadFunEst_eq]
        exact hsum.const_mul (n : ℝ)⁻¹
    exact (hmem.const_mul (lam k)).integrable one_le_two
  simp_rw [aggregatedLookAheadEst_def]
  rw [integral_finsetSum _ fun k _ ↦ hint_k k]
  simp_rw [integral_const_mul, integral_lookAheadFunEst_eq hπ hscheme hf hn, ← Finset.sum_mul,
    hlam, one_mul]

end Unbiasedness

/-! ### 2. Proposition 2.10: Optimal Aggregation Weights -/

section Proposition2_10

/-- **Proposition 2.10 (`prop:optimal-weights`), abstract matrix form**: for any nonempty finite
index type `ι` and any positive-definite real matrix `S`, `(1ᵀ S⁻¹ 1) > 0`, `optimalAggWeights S`
sums to `1`, and `optimalAggWeights S` is the unique minimizer of `lam ↦ lamᵀ S lam` subject to
`∑ k, lam k = 1`. -/
theorem prop_2_10_optimal_weights_matrix {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    0 < (1 : ι → ℝ) ⬝ᵥ (S⁻¹ *ᵥ (1 : ι → ℝ)) ∧
      ∑ k : ι, optimalAggWeights S k = 1 ∧
      ∀ lam : ι → ℝ, ∑ k : ι, lam k = 1 →
        (optimalAggWeights S) ⬝ᵥ (S *ᵥ optimalAggWeights S) ≤ lam ⬝ᵥ (S *ᵥ lam) ∧
          ((optimalAggWeights S) ⬝ᵥ (S *ᵥ optimalAggWeights S) = lam ⬝ᵥ (S *ᵥ lam) ↔
            lam = optimalAggWeights S) := by
  let ones : ι → ℝ := (1 : ι → ℝ)
  have hones_ne : ones ≠ 0 := by
    intro h
    have h0 := congrFun h (Classical.arbitrary ι)
    simp [ones] at h0
  have hinv_pd : S⁻¹.PosDef := hS.inv
  have hc_pos : 0 < ones ⬝ᵥ (S⁻¹ *ᵥ ones) := by
    simpa only [star_trivial] using hinv_pd.dotProduct_mulVec_pos hones_ne
  set c : ℝ := ones ⬝ᵥ (S⁻¹ *ᵥ ones)
  have hc_ne : c ≠ 0 := hc_pos.ne'
  let w : ι → ℝ := optimalAggWeights S
  have hw_eq : w = c⁻¹ • (S⁻¹ *ᵥ ones) := rfl
  have hdot_one (v : ι → ℝ) : ones ⬝ᵥ v = ∑ k : ι, v k := by
    simp [dotProduct, ones]
  have hv_dot_one (v : ι → ℝ) : v ⬝ᵥ ones = ∑ k : ι, v k := by
    simp [dotProduct, ones]
  have hw_sum : ∑ k : ι, w k = 1 := by
    rw [← hdot_one w, hw_eq, dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ hc_ne]
  have hdet_unit : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit
  have hmul_inv : S *ᵥ (S⁻¹ *ᵥ ones) = ones := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv S hdet_unit, Matrix.one_mulVec]
  have hSw : S *ᵥ w = c⁻¹ • ones := by
    rw [hw_eq, Matrix.mulVec_smul, hmul_inv]
  have hSymm : S.IsSymm := by
    simpa only [Matrix.isHermitian_iff_isSymm] using hS.1
  have hquad_cross (lam : ι → ℝ) (hlam : ∑ k : ι, lam k = 1) :
      lam ⬝ᵥ (S *ᵥ w) = c⁻¹ := by
    rw [hSw, dotProduct_smul, smul_eq_mul, hv_dot_one lam, hlam, mul_one]
  have hquad_w : w ⬝ᵥ (S *ᵥ w) = c⁻¹ := hquad_cross w hw_sum
  have hquad_diff (lam : ι → ℝ) (hlam : ∑ k : ι, lam k = 1) :
      (lam - w) ⬝ᵥ (S *ᵥ (lam - w)) = lam ⬝ᵥ (S *ᵥ lam) - w ⬝ᵥ (S *ᵥ w) := by
    have hcomm : w ⬝ᵥ (S *ᵥ lam) = lam ⬝ᵥ (S *ᵥ w) := hSymm.dotProduct_mulVec_comm
    rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hcomm,
      hquad_cross lam hlam, hquad_w]
    ring
  refine ⟨hc_pos, hw_sum, fun lam hlam ↦ ?_⟩
  have hnn : 0 ≤ (lam - w) ⬝ᵥ (S *ᵥ (lam - w)) := by
    simpa only [star_trivial] using hS.posSemidef.dotProduct_mulVec_nonneg (lam - w)
  rw [hquad_diff lam hlam] at hnn
  refine ⟨sub_nonneg.mp hnn, ⟨fun heq ↦ ?_, fun heq ↦ by rw [heq]⟩⟩
  by_contra hne
  have hpos := hS.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
  rw [star_trivial, hquad_diff lam hlam, ← heq, sub_self] at hpos
  exact lt_irrefl 0 hpos

/-- **Proposition 2.10 (`prop:optimal-weights`)**: when `I` is nonempty and `aggCovMatrix` is
invertible, `optimalAggWeights (aggCovMatrix P X I n f Q)` sums to `1` and strictly uniquely
minimizes `Var[aggregatedLookAheadEst P X I lam n f; Q]` among all weight vectors summing to `1`.
-/
theorem prop_2_10_optimal_weights {𝒳 Ω : Type*} [MeasurableSpace 𝒳] [MeasurableSpace Ω]
    {P : Kernel 𝒳 𝒳} {X : ℕ → Ω → 𝒳} {I : Finset ℕ} (hI : I.Nonempty) {n : ℕ} {f : 𝒳 → ℝ}
    {Q : Measure Ω} [IsProbabilityMeasure Q]
    (hL2 : ∀ k : I, MemLp (lookAheadFunEst P X k.1 n f) 2 Q)
    (hunit : IsUnit (aggCovMatrix P X I n f Q)) :
    0 < (1 : I → ℝ) ⬝ᵥ ((aggCovMatrix P X I n f Q)⁻¹ *ᵥ (1 : I → ℝ)) ∧
      ∑ k : I, optimalAggWeights (aggCovMatrix P X I n f Q) k = 1 ∧
      ∀ lam : I → ℝ, ∑ k : I, lam k = 1 →
        Var[aggregatedLookAheadEst P X I
            (optimalAggWeights (aggCovMatrix P X I n f Q)) n f; Q] ≤
          Var[aggregatedLookAheadEst P X I lam n f; Q] ∧
        (Var[aggregatedLookAheadEst P X I
            (optimalAggWeights (aggCovMatrix P X I n f Q)) n f; Q] =
          Var[aggregatedLookAheadEst P X I lam n f; Q] ↔
          lam = optimalAggWeights (aggCovMatrix P X I n f Q)) := by
  have : Nonempty I := hI.to_subtype
  have hpd := (aggCovMatrix_isUnit_iff_posDef hL2).mp hunit
  obtain ⟨hc, hsum, hmin⟩ := prop_2_10_optimal_weights_matrix hpd
  refine ⟨hc, hsum, fun lam hlam ↦ ?_⟩
  rw [variance_aggregatedLookAheadEst_eq_dotProduct _ hL2,
    variance_aggregatedLookAheadEst_eq_dotProduct lam hL2]
  exact hmin lam hlam

end Proposition2_10

/-! ### 3. Lemma A.2: Span of Admissible Empirical Measures -/

section LemmaA2

/-- Submodule of `𝒳 → ℝ` consisting of finitely supported functions. -/
def finSuppVecSubmodule (𝒳 : Type*) : Submodule ℝ (𝒳 → ℝ) where
  carrier := { v : 𝒳 → ℝ | v.support.Finite }
  zero_mem' := by simp
  add_mem' {u v} hu hv := (hu.union hv).subset (Function.support_add u v)
  smul_mem' c {v} hv := hv.subset fun x hx ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, Function.mem_support, ne_eq, mul_eq_zero,
      not_or] at hx ⊢
    exact hx.2

/-- Definitional unfolding of `finSuppVecSubmodule`. -/
theorem finSuppVecSubmodule_def (𝒳 : Type*) :
    (finSuppVecSubmodule 𝒳 : Set (𝒳 → ℝ)) = { v : 𝒳 → ℝ | v.support.Finite } := by rfl

/-- Membership characterization for `finSuppVecSubmodule`. -/
@[simp]
theorem mem_finSuppVecSubmodule {𝒳 : Type*} {v : 𝒳 → ℝ} :
    v ∈ finSuppVecSubmodule 𝒳 ↔ v.support.Finite := Iff.rfl

/-- Empirical probability vector `A ↦ n⁻¹ ∑_{i=1}^n δ_{A_i}` on `𝒳`. -/
def empMeasureVec {𝒳 : Type*} (n : ℕ) (A : Fin n → 𝒳) (y : 𝒳) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, @ite ℝ (A i = y) (Classical.propDecidable _) 1 0

/-- Definitional unfolding of `empMeasureVec`. -/
theorem empMeasureVec_def {𝒳 : Type*} (n : ℕ) (A : Fin n → 𝒳) (y : 𝒳) :
    empMeasureVec n A y =
      (n : ℝ)⁻¹ * ∑ i : Fin n, @ite ℝ (A i = y) (Classical.propDecidable _) 1 0 := by rfl

/-- Set `E_n` of empirical vectors realized with positive probability under `Q`. -/
def admissibleEmpiricalSet {𝒳 Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → 𝒳) (n : ℕ) (Q : Measure Ω) : Set (𝒳 → ℝ) :=
  { empMeasureVec n A | (A : Fin n → 𝒳) (_ : 0 < Q { ω | ∀ i : Fin n, X (i.1 + 1) ω = A i }) }

/-- Definitional unfolding of `admissibleEmpiricalSet`. -/
theorem admissibleEmpiricalSet_def {𝒳 Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → 𝒳) (n : ℕ) (Q : Measure Ω) :
    admissibleEmpiricalSet X n Q =
      { empMeasureVec n A |
        (A : Fin n → 𝒳) (_ : 0 < Q { ω | ∀ i : Fin n, X (i.1 + 1) ω = A i }) } := by rfl

/-- Membership characterization for `admissibleEmpiricalSet`. -/
@[simp]
theorem mem_admissibleEmpiricalSet_iff {𝒳 Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → 𝒳} {n : ℕ} {Q : Measure Ω} {v : 𝒳 → ℝ} :
    v ∈ admissibleEmpiricalSet X n Q ↔
      ∃ A : Fin n → 𝒳, 0 < Q { ω | ∀ i : Fin n, X (i.1 + 1) ω = A i } ∧
        empMeasureVec n A = v := by
  rw [admissibleEmpiricalSet_def]
  exact ⟨fun ⟨A, hA, h⟩ ↦ ⟨A, hA, h⟩, fun ⟨A, hA, h⟩ ↦ ⟨A, hA, h⟩⟩

private def basisVec {𝒳 : Type*} (x y : 𝒳) : ℝ :=
  @ite ℝ (x = y) (Classical.propDecidable _) 1 0

private lemma basisVec_self {𝒳 : Type*} (x : 𝒳) : basisVec x x = 1 := by
  simp [basisVec]

private lemma basisVec_of_ne {𝒳 : Type*} {x y : 𝒳} (h : x ≠ y) : basisVec x y = 0 := by
  simp [basisVec, h]

private lemma empMeasureVec_finite_support {𝒳 : Type*} (n : ℕ) (A : Fin n → 𝒳) :
    empMeasureVec n A ∈ finSuppVecSubmodule 𝒳 := by
  classical
  rw [mem_finSuppVecSubmodule]
  refine (Finset.image A Finset.univ).finite_toSet.subset fun y hy ↦ ?_
  rw [Function.mem_support, empMeasureVec_def] at hy
  by_contra hnot
  apply hy
  have hzero : ∀ i : Fin n, @ite ℝ (A i = y) (Classical.propDecidable _) 1 0 = 0 := fun i ↦ by
    have hne : A i ≠ y := fun h ↦
      hnot (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h⟩))
    simp [hne]
  simp [hzero]

private lemma span_admissibleEmpiricalSet_le {𝒳 Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → 𝒳) (n : ℕ) (Q : Measure Ω) :
    Submodule.span ℝ (admissibleEmpiricalSet X n Q) ≤ finSuppVecSubmodule 𝒳 := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨A, _, rfl⟩
  exact empMeasureVec_finite_support n A

private lemma span_basisVec_eq_finSuppVecSubmodule (𝒳 : Type*) :
    Submodule.span ℝ (Set.range (basisVec : 𝒳 → 𝒳 → ℝ)) = finSuppVecSubmodule 𝒳 := by
  classical
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨x, rfl⟩
    rw [SetLike.mem_coe, mem_finSuppVecSubmodule]
    refine (Set.finite_singleton x).subset fun y hy ↦ ?_
    rw [Function.mem_support] at hy
    by_contra hne
    exact hy (basisVec_of_ne (Ne.symm hne))
  · intro v hv
    rw [mem_finSuppVecSubmodule] at hv
    have hv_eq : v = ∑ x ∈ hv.toFinset, v x • basisVec x := by
      ext y
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, basisVec]
      by_cases hy : v y = 0
      · rw [hy]
        symm
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        by_cases hxy : x = y
        · subst hxy; simp [hy]
        · simp [hxy]
      · have hymem : y ∈ hv.toFinset := hv.mem_toFinset.mpr (Function.mem_support.mpr hy)
        symm
        rw [Finset.sum_eq_single y (fun x _ hxy ↦ by simp [hxy]) (fun h ↦ absurd hymem h)]
        simp
    rw [hv_eq]
    exact Submodule.sum_mem _ fun x _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)

/-- **Lemma A.2 (`lem:span-empirical`), i.i.d. case**: for `0 < n` and an i.i.d. scheme
`IsIidScheme X π Q` with `π {x} > 0` for all `x`, the empirical measures with positive probability
span `finSuppVecSubmodule 𝒳`. -/
theorem lem_a_2_span_empirical_iid {𝒳 Ω : Type*} [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳]
    [MeasurableSpace Ω] {π : Measure 𝒳} {X : ℕ → Ω → 𝒳} {Q : Measure Ω}
    (hX : IsIidScheme X π Q) (hπ_pos : ∀ x : 𝒳, 0 < π {x}) {n : ℕ} (hn : 0 < n) :
    Submodule.span ℝ (admissibleEmpiricalSet X n Q) = finSuppVecSubmodule 𝒳 := by
  refine le_antisymm (span_admissibleEmpiricalSet_le X n Q) ?_
  rw [← span_basisVec_eq_finSuppVecSubmodule 𝒳, Submodule.span_le]
  rintro _ ⟨x, rfl⟩
  refine Submodule.subset_span ?_
  let A : Fin n → 𝒳 := fun _ ↦ x
  refine ⟨A, ?_, ?_⟩
  · have hind : iIndepFun (fun i : Fin n ↦ X (i.1 + 1)) Q :=
      (isIidScheme_iff.mp hX).2.precomp Fin.val_injective
    have hs : ∀ i : Fin n,
        MeasurableSet[(inferInstance : MeasurableSpace 𝒳).comap (X (i.1 + 1))]
          ((X (i.1 + 1)) ⁻¹' {x}) :=
      fun i ↦ ⟨{x}, measurableSet_singleton x, rfl⟩
    have hinter : { ω | ∀ i : Fin n, X (i.1 + 1) ω = A i } =
        ⋂ i : Fin n, (X (i.1 + 1)) ⁻¹' {x} := by
      ext ω; simp [A]
    rw [hinter, hind.meas_iInter hs]
    refine pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_)
    have hlaw : HasLaw (X (i.1 + 1)) π Q := (isIidScheme_iff.mp hX).1 (i.1 + 1) (Nat.succ_pos i.1)
    have hmeas_eq : Q (X (i.1 + 1) ⁻¹' {x}) = π {x} := by
      rw [← hlaw.map_eq, Measure.map_apply_of_aemeasurable hlaw.aemeasurable
        (measurableSet_singleton x)]
    rw [hmeas_eq]
    exact (hπ_pos x).ne'
  · ext y
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    simp [empMeasureVec_def, A, basisVec, Finset.sum_const, nsmul_eq_mul, inv_mul_cancel₀ hn0]

private lemma exists_pos_path_of_pos_pow {𝒳 : Type*} [MeasurableSpace 𝒳] [Countable 𝒳]
    [MeasurableSingletonClass 𝒳] {κ : Kernel 𝒳 𝒳} :
    ∀ {t : ℕ} {a b : 𝒳}, 0 < (κ ^ t) a {b} →
      ∃ z : Fin (t + 1) → 𝒳, z 0 = a ∧ z (Fin.last t) = b ∧
        ∀ i : Fin t, 0 < κ (z i.castSucc) {z i.succ}
  | 0, a, b, h => by
    rw [_root_.pow_zero, Kernel.one_def, Kernel.id_apply,
      Measure.dirac_apply' _ (measurableSet_singleton b)] at h
    have hab : a = b := by
      by_contra hne
      simp [hne] at h
    subst hab
    exact ⟨fun _ ↦ a, rfl, rfl, fun i ↦ Fin.elim0 i⟩
  | t + 1, a, b, h => by
    have hcomp : (κ ^ (t + 1) : Kernel 𝒳 𝒳) = (κ ^ t) ∘ₖ κ := by
      rw [Kernel.pow_add, _root_.pow_one]
    rw [hcomp, Kernel.comp_apply' _ _ _ (measurableSet_singleton b)] at h
    have hsum_pos : 0 < ∑' c : 𝒳, κ a {c} * (κ ^ t) c {b} := by
      have hlin : ∫⁻ c, (κ ^ t) c {b} ∂(κ a) = ∑' c : 𝒳, κ a {c} * (κ ^ t) c {b} := by
        have hk : Measurable fun c : 𝒳 ↦ (κ ^ t) c {b} :=
          (κ ^ t).measurable_coe (measurableSet_singleton b)
        conv_lhs => rw [← Measure.sum_smul_dirac (κ a)]
        rw [lintegral_sum_measure]
        refine tsum_congr fun c ↦ ?_
        rw [lintegral_smul_measure, lintegral_dirac' _ hk, smul_eq_mul]
      rwa [← hlin]
    have hne_zero : ∃ c : 𝒳, κ a {c} * (κ ^ t) c {b} ≠ 0 := by
      by_contra hall
      push Not at hall
      rw [tsum_eq_zero_iff.mpr hall] at hsum_pos
      exact lt_irrefl 0 hsum_pos
    obtain ⟨c, hc⟩ := hne_zero
    have hac : 0 < κ a {c} := pos_iff_ne_zero.mpr (left_ne_zero_of_mul hc)
    have hcb : 0 < (κ ^ t) c {b} := pos_iff_ne_zero.mpr (right_ne_zero_of_mul hc)
    obtain ⟨z', hz0, hzlast, hstep⟩ := exists_pos_path_of_pos_pow (κ := κ) hcb
    refine ⟨Fin.cons a z', rfl, ?_, fun i ↦ ?_⟩
    · simpa [Fin.cons_succ] using hzlast
    · refine Fin.cases ?_ (fun j ↦ ?_) i
      · simpa [Fin.cons_zero, Fin.cons_succ, hz0] using hac
      · simpa [Fin.cons_succ] using hstep j

private lemma sum_sub_succ_eq_sub {M : Type*} [AddCommGroup M] :
    ∀ {k : ℕ} (g : Fin (k + 1) → M),
      ∑ r : Fin k, (g r.castSucc - g r.succ) = g 0 - g (Fin.last k)
  | 0, g => by simp [Fin.last]
  | k + 1, g => by
    rw [Fin.sum_univ_castSucc]
    have ih := sum_sub_succ_eq_sub (fun i : Fin (k + 1) ↦ g i.castSucc)
    have hrew : ∑ i : Fin k, (g i.castSucc.castSucc - g i.castSucc.succ) =
        ∑ r : Fin k, (g r.castSucc.castSucc - g r.succ.castSucc) :=
      Finset.sum_congr rfl fun r _ ↦ by rw [Fin.succ_castSucc]
    have hlast_succ : (Fin.last k).succ = Fin.last (k + 1) := Fin.succ_last k
    rw [hrew, ih, Fin.castSucc_zero, hlast_succ]
    abel

private lemma markov_path_measure_pos {𝒳 Ω : Type*} [MeasurableSpace 𝒳]
    [MeasurableSingletonClass 𝒳] [MeasurableSpace Ω] {P : Kernel 𝒳 𝒳} [IsMarkovKernel P]
    [P.IsIrreducible Measure.count] {π : Measure 𝒳} [IsProbabilityMeasure π]
    (hπ : P.Invariant π) {X : ℕ → Ω → 𝒳} {Q : Measure Ω} (hX : IsMarkovScheme X π P Q)
    {m : ℕ} (A : Fin (m + 1) → 𝒳) (hstep : ∀ i : Fin m, 0 < P (A i.castSucc) {A i.succ}) :
    0 < Q { ω | ∀ i : Fin (m + 1), X (i.1 + 1) ω = A i } := by
  have hm := isMarkovScheme_iff.mp hX
  have hmeas_Y : ∀ k : ℕ, AEMeasurable (fun ω ↦ X (k + 1) ω) Q :=
    fun k ↦ (measurable_pi_apply k).comp_aemeasurable hm.aemeasurable
  have hpre : prefixLaw Q (fun k ω ↦ X (k + 1) ω) (m + 1) {A} =
      Q { ω | ∀ i : Fin (m + 1), X (i.1 + 1) ω = A i } :=
    prefixLaw_singleton_eq_measure hmeas_Y A
  have hproj : Measurable fun (x : ℕ → 𝒳) (i : Fin (m + 1)) ↦ x i.1 := by fun_prop
  have hmap : prefixLaw Q (fun k ω ↦ X (k + 1) ω) (m + 1) =
      (markovChainLaw π P).map (fun x (i : Fin (m + 1)) ↦ x i.1) := by
    rw [prefixLaw_def, blockLaw_def, ← hm.map_eq,
      AEMeasurable.map_map_of_aemeasurable hproj.aemeasurable hm.aemeasurable]
    rfl
  rw [← hpre, hmap, markovChainLaw_map_prefix_apply_singleton π P m A]
  exact ENNReal.mul_pos (hπ.apply_singleton_pos_of_isIrreducible (A 0)).ne'
    (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hstep i).ne')

private lemma empMeasureVec_diff_of_path {𝒳 : Type*} {n : ℕ} (hn : 0 < n) (z : Fin (n + 1) → 𝒳) :
    (n : ℝ) • empMeasureVec n (fun i ↦ z i.castSucc) -
        (n : ℝ) • empMeasureVec n (fun i ↦ z i.succ) =
      basisVec (z 0) - basisVec (z (Fin.last n)) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  ext y
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, empMeasureVec_def, ← mul_assoc,
    mul_inv_cancel₀ hn0, one_mul]
  have h1 := Fin.sum_univ_castSucc (fun j : Fin (n + 1) ↦
    @ite ℝ (z j = y) (Classical.propDecidable _) 1 0)
  have h2 := Fin.sum_univ_succ (fun j : Fin (n + 1) ↦
    @ite ℝ (z j = y) (Classical.propDecidable _) 1 0)
  have h12 : (∑ i : Fin n, @ite ℝ (z i.castSucc = y) (Classical.propDecidable _) 1 0) +
      @ite ℝ (z (Fin.last n) = y) (Classical.propDecidable _) 1 0 =
      @ite ℝ (z 0 = y) (Classical.propDecidable _) 1 0 +
        ∑ i : Fin n, @ite ℝ (z i.succ = y) (Classical.propDecidable _) 1 0 :=
    h1.symm.trans h2
  simp only [basisVec]
  linarith

/-- **Lemma A.2 (`lem:span-empirical`), stationary Markovian case**: for `0 < n` and a stationary
irreducible aperiodic Markov chain `IsMarkovScheme X π P Q`, the empirical measures with positive
probability span `finSuppVecSubmodule 𝒳`. -/
theorem lem_a_2_span_empirical_markov {𝒳 Ω : Type*} [MeasurableSpace 𝒳] [Countable 𝒳]
    [MeasurableSingletonClass 𝒳] [MeasurableSpace Ω] {P : Kernel 𝒳 𝒳} [IsMarkovKernel P]
    [P.IsIrreducible Measure.count] {π : Measure 𝒳} [IsProbabilityMeasure π]
    (hπ : P.Invariant π) (haper : P.IsAperiodic) {X : ℕ → Ω → 𝒳} {Q : Measure Ω}
    (hX : IsMarkovScheme X π P Q) {n : ℕ} (hn : 0 < n) :
    Submodule.span ℝ (admissibleEmpiricalSet X n Q) = finSuppVecSubmodule 𝒳 := by
  rcases Nat.exists_eq_succ_of_ne_zero hn.ne' with ⟨m, rfl⟩
  refine le_antisymm (span_admissibleEmpiricalSet_le X (m + 1) Q) ?_
  rw [← span_basisVec_eq_finSuppVecSubmodule 𝒳, Submodule.span_le]
  let S := Submodule.span ℝ (admissibleEmpiricalSet X (m + 1) Q)
  have hstep_span : ∀ a b : 𝒳, 0 < (P ^ (m + 1)) a {b} →
      basisVec a - basisVec b ∈ S := by
    intro a b hab
    obtain ⟨z, hz0, hzlast, hpath⟩ := exists_pos_path_of_pos_pow (κ := P) hab
    let C : Fin (m + 1) → 𝒳 := fun i ↦ z i.castSucc
    let C' : Fin (m + 1) → 𝒳 := fun i ↦ z i.succ
    have hC_step : ∀ j : Fin m, 0 < P (C j.castSucc) {C j.succ} := fun j ↦ by
      simpa only [C, Fin.succ_castSucc] using hpath j.castSucc
    have hC'_step : ∀ j : Fin m, 0 < P (C' j.castSucc) {C' j.succ} := fun j ↦ by
      simpa only [C', Fin.castSucc_succ] using hpath j.succ
    have hC_mem : empMeasureVec (m + 1) C ∈ S :=
      Submodule.subset_span ⟨C, markov_path_measure_pos hπ hX C hC_step, rfl⟩
    have hC'_mem : empMeasureVec (m + 1) C' ∈ S :=
      Submodule.subset_span ⟨C', markov_path_measure_pos hπ hX C' hC'_step, rfl⟩
    have hdiff := empMeasureVec_diff_of_path hn z
    rw [hz0, hzlast] at hdiff
    rw [← hdiff]
    exact S.sub_mem (S.smul_mem ((m + 1 : ℕ) : ℝ) hC_mem)
      (S.smul_mem ((m + 1 : ℕ) : ℝ) hC'_mem)
  have hdiff_all : ∀ x y : 𝒳, basisVec x - basisVec y ∈ S := by
    intro x y
    have hev := (haper.eventually_pos_pow_apply_singleton x y).exists_forall_of_atTop
    obtain ⟨N, hN⟩ := hev
    set k : ℕ := N + 1
    have hkn : N ≤ k * (m + 1) := by
      calc N ≤ k := Nat.le_succ N
        _ = k * 1 := (mul_one k).symm
        _ ≤ k * (m + 1) := Nat.mul_le_mul_left k (Nat.succ_pos m)
    have hpos_kn : 0 < ((P ^ (m + 1)) ^ k) x {y} := by
      rw [← _root_.pow_mul, mul_comm]
      exact hN (k * (m + 1)) hkn
    obtain ⟨w, hw0, hwlast, hwstep⟩ := exists_pos_path_of_pos_pow (κ := P ^ (m + 1)) hpos_kn
    have hsum : ∑ r : Fin k, (basisVec (w r.castSucc) - basisVec (w r.succ)) ∈ S :=
      S.sum_mem fun r _ ↦ hstep_span (w r.castSucc) (w r.succ) (hwstep r)
    rw [sum_sub_succ_eq_sub (fun i ↦ basisVec (w i)), hw0, hwlast] at hsum
    exact hsum
  rintro _ ⟨x, rfl⟩
  have hm_pos_ex : ∃ y : 𝒳, 0 < (P ^ m) x {y} := by
    by_contra hall
    push Not at hall
    have hzero : ∀ y : 𝒳, (P ^ m) x {y} = 0 := fun y ↦ le_antisymm (hall y) bot_le
    have huniv : (P ^ m) x Set.univ = 0 := by
      rw [← Measure.sum_smul_dirac ((P ^ m) x), Measure.sum_apply _ MeasurableSet.univ]
      simp [hzero]
    rw [measure_univ] at huniv
    exact one_ne_zero huniv
  obtain ⟨y, hy_pos⟩ := hm_pos_ex
  obtain ⟨A, hA0, _, hAstep⟩ := exists_pos_path_of_pos_pow (κ := P) hy_pos
  have hA_mem : empMeasureVec (m + 1) A ∈ S :=
    Submodule.subset_span ⟨A, markov_path_measure_pos hπ hX A hAstep, rfl⟩
  have hsum_diff : ∑ i : Fin (m + 1), (basisVec x - basisVec (A i)) ∈ S :=
    S.sum_mem fun i _ ↦ hdiff_all x (A i)
  have hn0 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hcomb : ((m + 1 : ℕ) : ℝ) • basisVec x =
      ((m + 1 : ℕ) : ℝ) • empMeasureVec (m + 1) A +
        ∑ i : Fin (m + 1), (basisVec x - basisVec (A i)) := by
    ext z
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Pi.sub_apply,
      empMeasureVec_def, ← mul_assoc, mul_inv_cancel₀ hn0, one_mul, basisVec]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    ring
  have hx_scaled : ((m + 1 : ℕ) : ℝ) • basisVec x ∈ S := by
    rw [hcomb]
    exact S.add_mem (S.smul_mem ((m + 1 : ℕ) : ℝ) hA_mem) hsum_diff
  have hx_mem := S.smul_mem (((m + 1 : ℕ) : ℝ)⁻¹) hx_scaled
  rwa [smul_smul, inv_mul_cancel₀ hn0, one_smul] at hx_mem

/-- **Lemma A.2 (`lem:span-empirical`)**: under stationary i.i.d. data or stationary irreducible
aperiodic Markovian data (`0 < n`), the admissible empirical measures span `finSuppVecSubmodule 𝒳`.
-/
theorem lem_a_2_span_empirical {𝒳 Ω : Type*} [MeasurableSpace 𝒳] [Countable 𝒳]
    [MeasurableSingletonClass 𝒳] [MeasurableSpace Ω] {P : Kernel 𝒳 𝒳} [IsMarkovKernel P]
    [P.IsIrreducible Measure.count] {π : Measure 𝒳} [IsProbabilityMeasure π]
    (hπ : P.Invariant π) {X : ℕ → Ω → 𝒳} {Q : Measure Ω}
    (hscheme : IsIidScheme X π Q ∨ (IsMarkovScheme X π P Q ∧ P.IsAperiodic))
    {n : ℕ} (hn : 0 < n) :
    Submodule.span ℝ (admissibleEmpiricalSet X n Q) = finSuppVecSubmodule 𝒳 := by
  rcases hscheme with hiid | ⟨hmc, haper⟩
  · exact lem_a_2_span_empirical_iid hiid hπ.apply_singleton_pos_of_isIrreducible hn
  · exact lem_a_2_span_empirical_markov hπ haper hmc hn

end LemmaA2

/-! ### 4. Proposition 2.11: Invertibility of the Covariance Matrix -/

section Proposition2_11

variable {𝒳 Ω : Type*} [MeasurableSpace 𝒳] [Countable 𝒳] [MeasurableSingletonClass 𝒳]
  [MeasurableSpace Ω]

omit [Countable 𝒳] [MeasurableSingletonClass 𝒳] in
private lemma isProbabilityMeasure_of_scheme {P : Kernel 𝒳 𝒳} [IsMarkovKernel P]
    {π : Measure 𝒳} [IsProbabilityMeasure π] {X : ℕ → Ω → 𝒳} {Q : Measure Ω}
    (hscheme : IsIidScheme X π Q ∨ (IsMarkovScheme X π P Q ∧ P.IsAperiodic)) :
    IsProbabilityMeasure Q := by
  rcases hscheme with hiid | ⟨hmc, _⟩
  · exact hiid.isProbabilityMeasure
  · exact hmc.isProbabilityMeasure

private lemma memLp_lookAheadFunEst_of_scheme {P : Kernel 𝒳 𝒳} [IsMarkovKernel P]
    {π : Measure 𝒳} [IsProbabilityMeasure π] (hπ : P.Invariant π) {X : ℕ → Ω → 𝒳}
    {Q : Measure Ω} (hscheme : IsIidScheme X π Q ∨ (IsMarkovScheme X π P Q ∧ P.IsAperiodic))
    {f : 𝒳 → ℝ} (hf : MemLp f 2 π) {n : ℕ} (hn : 0 < n) (k : ℕ) :
    MemLp (lookAheadFunEst P X k n f) 2 Q := by
  rcases hscheme with hiid | ⟨hmc, _⟩
  · exact (prop_2_8_variance_iid_functional hπ hiid hf hn k).1
  · have hmem_op : MemLp ((P ^ k).integralOp f) 2 π := memLp_integralOp_pow hπ hf k
    have hsum : MemLp (fun ω ↦ ∑ i ∈ Finset.Icc 1 n, (P ^ k).integralOp f (X i ω)) 2 Q := by
      rw [show (fun ω ↦ ∑ i ∈ Finset.Icc 1 n, (P ^ k).integralOp f (X i ω)) =
          ∑ i ∈ Finset.Icc 1 n, fun ω ↦ (P ^ k).integralOp f (X i ω) by ext ω; simp]
      exact memLp_finsetSum' _ fun i hi ↦
        (hmc.hasLaw_stationary hπ (Finset.mem_Icc.mp hi).1).memLp_comp hmem_op
    rw [lookAheadFunEst_eq]
    exact hsum.const_mul (n : ℝ)⁻¹

omit [MeasurableSpace 𝒳] [Countable 𝒳] [MeasurableSingletonClass 𝒳] in
private lemma tsum_empMeasureVec_mul {n : ℕ} (A : Fin n → 𝒳) (h : 𝒳 → ℝ) :
    ∑' x : 𝒳, empMeasureVec n A x * h x = (n : ℝ)⁻¹ * ∑ j : Fin n, h (A j) := by
  classical
  let s : Finset 𝒳 := Finset.image A Finset.univ
  have hsupp : ∀ x ∉ s, empMeasureVec n A x * h x = 0 := fun x hx ↦ by
    have hzero : ∀ j : Fin n, @ite ℝ (A j = x) (Classical.propDecidable _) 1 0 = 0 := fun j ↦ by
      have hne : A j ≠ x := fun heq ↦
        hx (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, heq⟩)
      simp [hne]
    simp [empMeasureVec_def, hzero]
  rw [tsum_eq_sum hsupp]
  simp_rw [empMeasureVec_def, mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : A j ∈ s := Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
  rw [Finset.sum_eq_single (A j) (fun x _ hne ↦ by simp [hne.symm]) (fun habs ↦ absurd hj habs)]
  simp

omit [Countable 𝒳] [MeasurableSingletonClass 𝒳] [MeasurableSpace Ω] in
private lemma aggregatedLookAheadEst_sub_const_eq_tsum {P : Kernel 𝒳 𝒳} {X : ℕ → Ω → 𝒳}
    {I : Finset ℕ} (v : I → ℝ) {n : ℕ} (hn : 0 < n) (f : 𝒳 → ℝ) (C : ℝ) (A : Fin n → 𝒳)
    (ω : Ω) (hω : ∀ j : Fin n, X (j.1 + 1) ω = A j) :
    aggregatedLookAheadEst P X I v n f ω - C =
      ∑' x : 𝒳, empMeasureVec n A x *
        ((∑ k : I, v k * (P ^ k.1).integralOp f x) - C) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  let h : 𝒳 → ℝ := fun x ↦ (∑ k : I, v k * (P ^ k.1).integralOp f x) - C
  rw [tsum_empMeasureVec_mul A h]
  have hIcc : ∑ i ∈ Finset.Icc 1 n, (fun x ↦ ∑ k : I, v k * (P ^ k.1).integralOp f x) (X i ω) =
      ∑ j : Fin n, ∑ k : I, v k * (P ^ k.1).integralOp f (A j) := by
    have heqv : Finset.Icc 1 n = (Finset.univ : Finset (Fin n)).image (fun j ↦ j.1 + 1) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨i - 1, by omega⟩, by simp; omega⟩, fun ⟨j, hj⟩ ↦ ?_⟩
      omega
    rw [heqv, Finset.sum_image (fun a _ b _ hab ↦ Fin.ext (by omega))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hω j]
  have hC : (n : ℝ)⁻¹ * ∑ _ : Fin n, C = C := by
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hn0, one_mul]
  have hsum_swap : ∑ k : I, v k * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n,
        (P ^ k.1).integralOp f (X i ω)) =
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n, ∑ k : I, v k * (P ^ k.1).integralOp f (X i ω) := by
    simp_rw [mul_left_comm (v _) (n : ℝ)⁻¹ _]
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ by rw [Finset.mul_sum]
  rw [aggregatedLookAheadEst_def]
  simp_rw [lookAheadFunEst_def]
  rw [hsum_swap]
  change (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n, (∑ k : I, v k * (P ^ k.1).integralOp f (X i ω)) - C =
    (n : ℝ)⁻¹ * ∑ j : Fin n, ((∑ k : I, v k * (P ^ k.1).integralOp f (A j)) - C)
  rw [hIcc, Finset.sum_sub_distrib, mul_sub, hC]

private lemma eq_zero_of_forall_admissible_tsum_mul_eq_zero {P : Kernel 𝒳 𝒳}
    [IsMarkovKernel P] [P.IsIrreducible Measure.count] {π : Measure 𝒳} [IsProbabilityMeasure π]
    (hπ : P.Invariant π) {X : ℕ → Ω → 𝒳} {Q : Measure Ω}
    (hscheme : IsIidScheme X π Q ∨ (IsMarkovScheme X π P Q ∧ P.IsAperiodic))
    {n : ℕ} (hn : 0 < n) {h : 𝒳 → ℝ}
    (hvanish : ∀ μ ∈ admissibleEmpiricalSet X n Q, ∑' x : 𝒳, μ x * h x = 0) :
    h = 0 := by
  classical
  let K : Submodule ℝ (𝒳 → ℝ) :=
    { carrier := { μ : 𝒳 → ℝ | μ ∈ finSuppVecSubmodule 𝒳 ∧ ∑' x : 𝒳, μ x * h x = 0 }
      zero_mem' := ⟨zero_mem _, by simp⟩
      add_mem' := fun {μ ν} hμ hν ↦ by
        refine ⟨add_mem hμ.1 hν.1, ?_⟩
        have hsμ : Summable fun x : 𝒳 ↦ μ x * h x := by
          refine summable_of_ne_finset_zero (s := hμ.1.toFinset) fun x hx ↦ ?_
          have hx0 : μ x = 0 := by
            by_contra hne
            exact hx (hμ.1.mem_toFinset.mpr (Function.mem_support.mpr hne))
          simp [hx0]
        have hsν : Summable fun x : 𝒳 ↦ ν x * h x := by
          refine summable_of_ne_finset_zero (s := hν.1.toFinset) fun x hx ↦ ?_
          have hx0 : ν x = 0 := by
            by_contra hne
            exact hx (hν.1.mem_toFinset.mpr (Function.mem_support.mpr hne))
          simp [hx0]
        simp_rw [Pi.add_apply, add_mul]
        rw [hsμ.tsum_add hsν, hμ.2, hν.2, add_zero]
      smul_mem' := fun c {μ} hμ ↦ by
        refine ⟨Submodule.smul_mem _ c hμ.1, ?_⟩
        simp_rw [Pi.smul_apply, smul_eq_mul, mul_assoc]
        rw [tsum_mul_left, hμ.2, mul_zero] }
  have hsub : Submodule.span ℝ (admissibleEmpiricalSet X n Q) ≤ K := by
    refine Submodule.span_le.mpr fun μ hμ ↦ ?_
    exact ⟨(span_admissibleEmpiricalSet_le X n Q) (Submodule.subset_span hμ), hvanish μ hμ⟩
  rw [lem_a_2_span_empirical hπ hscheme hn] at hsub
  ext y
  have hey : basisVec y ∈ finSuppVecSubmodule 𝒳 := by
    rw [mem_finSuppVecSubmodule]
    refine (Set.finite_singleton y).subset fun x hx ↦ ?_
    rw [Function.mem_support] at hx
    by_contra hne
    exact hx (basisVec_of_ne (Ne.symm hne))
  have hyK := (hsub hey).2
  have htsum : ∑' x : 𝒳, basisVec y x * h x = h y := by
    rw [tsum_eq_single y (fun x hx ↦ by rw [basisVec_of_ne hx.symm, zero_mul]),
      basisVec_self, one_mul]
  rw [htsum] at hyK
  exact hyK

/-- **Proposition 2.11 (`prop:invertibility-sigma`)**: under stationary i.i.d. data or stationary
irreducible aperiodic Markovian data with `f ∈ L²(π)` and `0 < n`, the covariance matrix
`aggCovMatrix P X I n f Q` is invertible if and only if the family `{1} ∪ {P^k f : k ∈ I}` is
linearly independent in `𝒳 → ℝ`. Note that `(P^k).integralOp f y` is well-defined pointwise at every
state `y : 𝒳` by `integralOp_pow_eq_tsum_of_memLp`. -/
theorem prop_2_11_invertibility_sigma {P : Kernel 𝒳 𝒳} [IsMarkovKernel P]
    [P.IsIrreducible Measure.count] {π : Measure 𝒳} [IsProbabilityMeasure π]
    (hπ : P.Invariant π) {X : ℕ → Ω → 𝒳} {Q : Measure Ω}
    (hscheme : IsIidScheme X π Q ∨ (IsMarkovScheme X π P Q ∧ P.IsAperiodic))
    {f : 𝒳 → ℝ} (hf : MemLp f 2 π) {n : ℕ} (hn : 0 < n) (I : Finset ℕ) :
    IsUnit (aggCovMatrix P X I n f Q) ↔
      LinearIndependent ℝ
        (Sum.elim (fun _ : Unit ↦ (1 : 𝒳 → ℝ)) (fun k : I ↦ (P ^ k.1).integralOp f)) := by
  have : IsProbabilityMeasure Q := isProbabilityMeasure_of_scheme hscheme
  have hL2 : ∀ k : I, MemLp (lookAheadFunEst P X k.1 n f) 2 Q :=
    fun k ↦ memLp_lookAheadFunEst_of_scheme hπ hscheme hf hn k.1
  rw [aggCovMatrix_isUnit_iff_posDef hL2]
  have hne_X : Nonempty 𝒳 := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h0 : π Set.univ = 0 := by simp [Set.eq_empty_of_isEmpty (Set.univ : Set 𝒳)]
    rw [measure_univ] at h0
    exact one_ne_zero h0
  rw [← not_iff_not]
  constructor
  · intro hnot_pd
    rw [Matrix.posDef_iff_dotProduct_mulVec] at hnot_pd
    have hHerm := aggCovMatrix_isHermitian P X I n f Q
    push Not at hnot_pd
    obtain ⟨v, hv_ne, hv_le⟩ := hnot_pd hHerm
    rw [star_trivial, ← variance_aggregatedLookAheadEst_eq_dotProduct v hL2] at hv_le
    have hvar0 : Var[aggregatedLookAheadEst P X I v n f; Q] = 0 :=
      le_antisymm hv_le (variance_nonneg _ Q)
    have hae : ∀ᵐ ω ∂Q,
        aggregatedLookAheadEst P X I v n f ω = Q[aggregatedLookAheadEst P X I v n f] :=
      ae_eq_integral_of_variance_eq_zero (memLp_aggregatedLookAheadEst v hL2) hvar0
    set C : ℝ := Q[aggregatedLookAheadEst P X I v n f]
    let h : 𝒳 → ℝ := fun x ↦ (∑ k : I, v k * (P ^ k.1).integralOp f x) - C
    have hvanish : ∀ μ ∈ admissibleEmpiricalSet X n Q, ∑' x : 𝒳, μ x * h x = 0 := by
      rintro _ ⟨A, hA_pos, rfl⟩
      have hex : ∃ ω : Ω, (∀ j : Fin n, X (j.1 + 1) ω = A j) ∧
          aggregatedLookAheadEst P X I v n f ω = C := by
        by_contra hno
        push Not at hno
        have hsub : { ω | ∀ j : Fin n, X (j.1 + 1) ω = A j } ⊆
            { ω | aggregatedLookAheadEst P X I v n f ω ≠ C } := fun ω hω ↦ hno ω hω
        have hnull : Q { ω | aggregatedLookAheadEst P X I v n f ω ≠ C } = 0 :=
          ae_iff.mp hae
        exact hA_pos.ne' (le_antisymm ((measure_mono hsub).trans hnull.le) bot_le)
      obtain ⟨ω, hω, hωC⟩ := hex
      have hts := aggregatedLookAheadEst_sub_const_eq_tsum (P := P) v hn f C A ω hω
      rw [hωC, sub_self] at hts
      exact hts.symm
    have hh0 : h = 0 := eq_zero_of_forall_admissible_tsum_mul_eq_zero hπ hscheme hn hvanish
    rw [Fintype.not_linearIndependent_iff]
    refine ⟨Sum.elim (fun _ : Unit ↦ -C) v, ?_, ?_⟩
    · ext x
      have hx := congrFun hh0 x
      simp only [h, Pi.zero_apply] at hx
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, Sum.elim_inl,
        Sum.elim_inr, Pi.one_apply, mul_one]
      linarith
    · obtain ⟨k, hk⟩ := Function.ne_iff.mp hv_ne
      exact ⟨Sum.inr k, by simpa using hk⟩
  · intro hnot_li
    rw [Fintype.not_linearIndependent_iff] at hnot_li
    obtain ⟨g, hg_sum, u₀, hu₀⟩ := hnot_li
    let c : ℝ := g (Sum.inl ())
    let v : I → ℝ := fun k ↦ g (Sum.inr k)
    have hpoint : ∀ x : 𝒳, ∑ k : I, v k * (P ^ k.1).integralOp f x = -c := by
      intro x
      have hx := congrFun hg_sum x
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, Sum.elim_inl,
        Sum.elim_inr, Pi.one_apply, mul_one] at hx
      change c + ∑ k : I, v k * (P ^ k.1).integralOp f x = 0 at hx
      linarith
    have hv_ne : v ≠ 0 := by
      intro hv0
      have hc0 : c = 0 := by
        have hx := hpoint (Classical.arbitrary 𝒳)
        simp [hv0] at hx
        linarith
      apply hu₀
      rcases u₀ with ⟨⟩ | k
      · exact hc0
      · exact congrFun hv0 k
    have hsum_swap (ω : Ω) : ∑ k : I, v k * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n,
          (P ^ k.1).integralOp f (X i ω)) =
        (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n, ∑ k : I, v k * (P ^ k.1).integralOp f (X i ω) := by
      simp_rw [mul_left_comm (v _) (n : ℝ)⁻¹ _]
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ by rw [Finset.mul_sum]
    have hconst : aggregatedLookAheadEst P X I v n f = fun _ ↦ -c := by
      ext ω
      rw [aggregatedLookAheadEst_def]
      simp_rw [lookAheadFunEst_def]
      rw [hsum_swap ω]
      have hsum_i : ∑ i ∈ Finset.Icc 1 n, ∑ k : I, v k * (P ^ k.1).integralOp f (X i ω) =
          ∑ _ ∈ Finset.Icc 1 n, (-c) :=
        Finset.sum_congr rfl fun i _ ↦ hpoint (X i ω)
      rw [hsum_i, Finset.sum_const, Nat.card_Icc, show n + 1 - 1 = n by omega, nsmul_eq_mul,
        ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_mul]
    have hvar0 : Var[aggregatedLookAheadEst P X I v n f; Q] = 0 := by
      rw [hconst, variance_eq_integral aemeasurable_const, integral_const, probReal_univ, one_smul]
      simp
    intro hpd
    have hpos := hpd.dotProduct_mulVec_pos hv_ne
    rw [star_trivial, ← variance_aggregatedLookAheadEst_eq_dotProduct v hL2, hvar0] at hpos
    exact lt_irrefl 0 hpos

/-- **Proposition 2.11 (`prop:invertibility-sigma`), positive-definiteness form**: under stationary
i.i.d. data or stationary irreducible aperiodic Markovian data with `f ∈ L²(π)` and `0 < n`,
`aggCovMatrix P X I n f Q` is positive definite if and only if `{1} ∪ {P^k f : k ∈ I}` is
linearly independent. -/
theorem prop_2_11_invertibility_sigma_posDef {P : Kernel 𝒳 𝒳} [IsMarkovKernel P]
    [P.IsIrreducible Measure.count] {π : Measure 𝒳} [IsProbabilityMeasure π]
    (hπ : P.Invariant π) {X : ℕ → Ω → 𝒳} {Q : Measure Ω}
    (hscheme : IsIidScheme X π Q ∨ (IsMarkovScheme X π P Q ∧ P.IsAperiodic))
    {f : 𝒳 → ℝ} (hf : MemLp f 2 π) {n : ℕ} (hn : 0 < n) (I : Finset ℕ) :
    (aggCovMatrix P X I n f Q).PosDef ↔
      LinearIndependent ℝ
        (Sum.elim (fun _ : Unit ↦ (1 : 𝒳 → ℝ)) (fun k : I ↦ (P ^ k.1).integralOp f)) := by
  have : IsProbabilityMeasure Q := isProbabilityMeasure_of_scheme hscheme
  have hL2 : ∀ k : I, MemLp (lookAheadFunEst P X k.1 n f) 2 Q :=
    fun k ↦ memLp_lookAheadFunEst_of_scheme hπ hscheme hf hn k.1
  rw [← aggCovMatrix_isUnit_iff_posDef hL2]
  exact prop_2_11_invertibility_sigma hπ hscheme hf hn I

end Proposition2_11

/-! ### 5. Propositions 2.12 and 2.13: Exact Covariance Formulas -/

section CovarianceFormulas

variable {𝒳 Ω : Type*} [MeasurableSpace 𝒳] [Countable 𝒳] [MeasurableSingletonClass 𝒳]
  [MeasurableSpace Ω]

private lemma cov_integralOp_pow_eq_tsum {P : Kernel 𝒳 𝒳} [IsMarkovKernel P] {π : Measure 𝒳}
    [IsProbabilityMeasure π] (hπ : P.Invariant π) {f : 𝒳 → ℝ} (hf : MemLp f 2 π) (k l : ℕ) :
    cov[(P ^ k).integralOp f, (P ^ l).integralOp f; π] =
      ∑' y : 𝒳, π.real {y} * (P ^ k).integralOp f y * (P ^ l).integralOp f y -
        (∫ y, f y ∂π) ^ 2 := by
  have hk : MemLp ((P ^ k).integralOp f) 2 π := memLp_integralOp_pow hπ hf k
  have hl : MemLp ((P ^ l).integralOp f) 2 π := memLp_integralOp_pow hπ hf l
  rw [covariance_eq_sub hk hl, integral_integralOp_pow_eq hπ hf k,
    integral_integralOp_pow_eq hπ hf l, ← sq]
  congr 1
  change ∫ y, ((P ^ k).integralOp f * (P ^ l).integralOp f) y ∂π = _
  rw [integral_countable (hk.integrable_mul hl)]
  refine tsum_congr fun y ↦ by simp only [Pi.mul_apply, smul_eq_mul, mul_assoc]

/-- **Proposition 2.12 (`prop:covariance-iid`)**: under stationary i.i.d. data `IsIidScheme X π Q`
with `f ∈ L²(π)` and `0 < n`, `Cov(\hat{π}_n^k(f), \hat{π}_n^l(f))` equals
`n⁻¹ (∑_y π(y) (P^k f)(y) (P^l f)(y) - π(f)^2)`. -/
theorem prop_2_12_covariance_iid {P : Kernel 𝒳 𝒳} [IsMarkovKernel P] {π : Measure 𝒳}
    [IsProbabilityMeasure π] (hπ : P.Invariant π) {X : ℕ → Ω → 𝒳} {Q : Measure Ω}
    (hX : IsIidScheme X π Q) {f : 𝒳 → ℝ} (hf : MemLp f 2 π) {n : ℕ} (hn : 0 < n) (k l : ℕ) :
    cov[lookAheadFunEst P X k n f, lookAheadFunEst P X l n f; Q] =
      (n : ℝ)⁻¹ * (∑' y : 𝒳, π.real {y} * (P ^ k).integralOp f y * (P ^ l).integralOp f y -
        (∫ y, f y ∂π) ^ 2) := by
  have : IsProbabilityMeasure Q := hX.isProbabilityMeasure
  have hk_op : MemLp ((P ^ k).integralOp f) 2 π := memLp_integralOp_pow hπ hf k
  have hl_op : MemLp ((P ^ l).integralOp f) 2 π := memLp_integralOp_pow hπ hf l
  have hk_i (i : ℕ) (hi : 1 ≤ i) : MemLp (fun ω ↦ (P ^ k).integralOp f (X i ω)) 2 Q :=
    ((isIidScheme_iff.mp hX).1 i hi).memLp_comp hk_op
  have hl_j (j : ℕ) (hj : 1 ≤ j) : MemLp (fun ω ↦ (P ^ l).integralOp f (X j ω)) 2 Q :=
    ((isIidScheme_iff.mp hX).1 j hj).memLp_comp hl_op
  rw [lookAheadFunEst_eq, lookAheadFunEst_eq, covariance_const_mul_left,
    covariance_const_mul_right,
    covariance_fun_sum_fun_sum' (fun i hi ↦ hk_i i (Finset.mem_Icc.mp hi).1)
      (fun j hj ↦ hl_j j (Finset.mem_Icc.mp hj).1)]
  have hcov_off : ∀ i ∈ Finset.Icc 1 n, ∀ j ∈ Finset.Icc 1 n, i ≠ j →
      cov[fun ω ↦ (P ^ k).integralOp f (X i ω),
        fun ω ↦ (P ^ l).integralOp f (X j ω); Q] = 0 := by
    intro i hi j hj hij
    have hi1 := (Finset.mem_Icc.mp hi).1
    have hj1 := (Finset.mem_Icc.mp hj).1
    have hind := (isIidScheme_iff.mp hX).2.indepFun (show i - 1 ≠ j - 1 by omega)
    have hcomp := hind.comp
      ((P ^ k : Kernel 𝒳 𝒳).measurable_integralOp (measurable_of_countable f))
      ((P ^ l : Kernel 𝒳 𝒳).measurable_integralOp (measurable_of_countable f))
    rw [Nat.sub_add_cancel hi1, Nat.sub_add_cancel hj1] at hcomp
    exact hcomp.covariance_eq_zero (hk_i i hi1) (hl_j j hj1)
  have hcov_diag (i : ℕ) (hi1 : 1 ≤ i) :
      cov[fun ω ↦ (P ^ k).integralOp f (X i ω), fun ω ↦ (P ^ l).integralOp f (X i ω); Q] =
        ∑' y : 𝒳, π.real {y} * (P ^ k).integralOp f y * (P ^ l).integralOp f y -
          (∫ y, f y ∂π) ^ 2 := by
    have hlaw := (isIidScheme_iff.mp hX).1 i hi1
    have hmk : Measurable ((P ^ k : Kernel 𝒳 𝒳).integralOp f) :=
      (P ^ k : Kernel 𝒳 𝒳).measurable_integralOp (measurable_of_countable f)
    have hml : Measurable ((P ^ l : Kernel 𝒳 𝒳).integralOp f) :=
      (P ^ l : Kernel 𝒳 𝒳).measurable_integralOp (measurable_of_countable f)
    rw [covariance_eq_sub (hk_i i hi1) (hl_j i hi1)]
    have hm1 : ∫ ω, (P ^ k).integralOp f (X i ω) ∂Q = ∫ y, (P ^ k).integralOp f y ∂π :=
      hlaw.integral_comp hmk.aestronglyMeasurable
    have hm2 : ∫ ω, (P ^ l).integralOp f (X i ω) ∂Q = ∫ y, (P ^ l).integralOp f y ∂π :=
      hlaw.integral_comp hml.aestronglyMeasurable
    have hm12 : ∫ ω, (P ^ k).integralOp f (X i ω) * (P ^ l).integralOp f (X i ω) ∂Q =
        ∫ y, (P ^ k).integralOp f y * (P ^ l).integralOp f y ∂π :=
      hlaw.integral_comp (hmk.mul hml).aestronglyMeasurable
    change ∫ ω, (P ^ k).integralOp f (X i ω) * (P ^ l).integralOp f (X i ω) ∂Q -
        (∫ ω, (P ^ k).integralOp f (X i ω) ∂Q) * (∫ ω, (P ^ l).integralOp f (X i ω) ∂Q) = _
    rw [hm12, hm1, hm2, ← cov_integralOp_pow_eq_tsum hπ hf k l, covariance_eq_sub hk_op hl_op]
    rfl
  have hsum_eq : ∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 n,
      cov[fun ω ↦ (P ^ k).integralOp f (X i ω), fun ω ↦ (P ^ l).integralOp f (X j ω); Q] =
      (n : ℝ) * (∑' y : 𝒳, π.real {y} * (P ^ k).integralOp f y * (P ^ l).integralOp f y -
        (∫ y, f y ∂π) ^ 2) := by
    have h1 : ∀ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 n,
        cov[fun ω ↦ (P ^ k).integralOp f (X i ω), fun ω ↦ (P ^ l).integralOp f (X j ω); Q] =
        ∑' y : 𝒳, π.real {y} * (P ^ k).integralOp f y * (P ^ l).integralOp f y -
          (∫ y, f y ∂π) ^ 2 := fun i hi ↦ by
      rw [Finset.sum_eq_single i (fun j hj hji ↦ hcov_off i hi j hj hji.symm)
        (fun hni ↦ absurd hi hni)]
      exact hcov_diag i (Finset.mem_Icc.mp hi).1
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Nat.card_Icc, show n + 1 - 1 = n by omega,
      nsmul_eq_mul]
  rw [hsum_eq]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp [hn0]

private lemma sum_Icc_asym_diff_eq (n : ℕ) (ψ₀ : ℝ) (ψ₁ ψ₂ : ℕ → ℝ) :
    ∑ a ∈ Finset.Icc 1 n, ∑ b ∈ Finset.Icc 1 n,
        (if a = b then ψ₀ else if a ≤ b then ψ₁ (b - a) else ψ₂ (a - b)) =
      (n : ℝ) * ψ₀ +
        ∑ i ∈ Finset.Icc 1 (n - 1), ((n - i : ℕ) : ℝ) * (ψ₁ i + ψ₂ i) := by
  suffices h : ∀ m : ℕ, ∑ a ∈ Finset.Icc 1 m, ∑ b ∈ Finset.Icc 1 m,
      (if a = b then ψ₀ else if a ≤ b then ψ₁ (b - a) else ψ₂ (a - b)) =
      (m : ℝ) * ψ₀ + ∑ i ∈ Finset.Icc 1 m, ((m - i : ℕ) : ℝ) * (ψ₁ i + ψ₂ i) by
    have hm := h n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact hm
    · have hins : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : n ∉ Finset.Icc 1 (n - 1) := by simp; omega
      nth_rw 3 [hins] at hm
      rw [Finset.sum_insert hnot, Nat.sub_self, Nat.cast_zero, zero_mul, zero_add] at hm
      exact hm
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
    have hins : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hrefl (φ : ℕ → ℝ) : ∑ a ∈ Finset.Icc 1 m, φ (m + 1 - a) = ∑ i ∈ Finset.Icc 1 m, φ i := by
      have h := Finset.sum_image (f := φ) (s := Finset.Icc 1 m) (g := fun a ↦ m + 1 - a)
        (fun a ha b hb hab ↦ by
          dsimp only at hab
          have := (Finset.mem_Icc.mp ha).2; have := (Finset.mem_Icc.mp hb).2; omega)
      rw [show (Finset.Icc 1 m).image (fun a ↦ m + 1 - a) = Finset.Icc 1 m by
        ext i; simp only [Finset.mem_image, Finset.mem_Icc]
        exact ⟨fun ⟨a, ha, hia⟩ ↦ by have ha' := ha; omega,
          fun hi ↦ ⟨m + 1 - i, by omega, by omega⟩⟩] at h
      exact h.symm
    have hrow : ∑ b ∈ Finset.Icc 1 m,
        (if m + 1 = b then ψ₀ else if m + 1 ≤ b then ψ₁ (b - (m + 1)) else ψ₂ (m + 1 - b)) =
        ∑ i ∈ Finset.Icc 1 m, ψ₂ i := by
      rw [← hrefl ψ₂]
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      have hb2 := (Finset.mem_Icc.mp hb).2
      have hne : m + 1 ≠ b := by omega
      have hle : ¬ (m + 1 ≤ b) := by omega
      simp [hne, hle]
    have hcol : ∑ a ∈ Finset.Icc 1 m,
        (if a = m + 1 then ψ₀ else if a ≤ m + 1 then ψ₁ (m + 1 - a) else ψ₂ (a - (m + 1))) =
        ∑ i ∈ Finset.Icc 1 m, ψ₁ i := by
      rw [← hrefl ψ₁]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have ha2 := (Finset.mem_Icc.mp ha).2
      have hne : a ≠ m + 1 := by omega
      have hle : a ≤ m + 1 := by omega
      simp [hne, hle]
    have hrhs_step : ∑ i ∈ Finset.Icc 1 (m + 1), (((m + 1) - i : ℕ) : ℝ) * (ψ₁ i + ψ₂ i) =
        (∑ i ∈ Finset.Icc 1 m, ((m - i : ℕ) : ℝ) * (ψ₁ i + ψ₂ i)) +
          ∑ i ∈ Finset.Icc 1 m, (ψ₁ i + ψ₂ i) := by
      rw [hins, Finset.sum_insert hnot, Nat.sub_self, Nat.cast_zero, zero_mul, zero_add,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi2 := (Finset.mem_Icc.mp hi).2
      rw [show m + 1 - i = (m - i) + 1 by omega, Nat.cast_add, Nat.cast_one]
      ring
    calc ∑ a ∈ Finset.Icc 1 (m + 1), ∑ b ∈ Finset.Icc 1 (m + 1),
          (if a = b then ψ₀ else if a ≤ b then ψ₁ (b - a) else ψ₂ (a - b))
        = ∑ b ∈ insert (m + 1) (Finset.Icc 1 m),
            (if m + 1 = b then ψ₀ else if m + 1 ≤ b then ψ₁ (b - (m + 1)) else ψ₂ (m + 1 - b)) +
          ∑ a ∈ Finset.Icc 1 m, ∑ b ∈ insert (m + 1) (Finset.Icc 1 m),
            (if a = b then ψ₀ else if a ≤ b then ψ₁ (b - a) else ψ₂ (a - b)) := by
          rw [hins, Finset.sum_insert hnot]
      _ = (ψ₀ + ∑ i ∈ Finset.Icc 1 m, ψ₂ i) +
            ((∑ i ∈ Finset.Icc 1 m, ψ₁ i) +
              ∑ a ∈ Finset.Icc 1 m, ∑ b ∈ Finset.Icc 1 m,
                (if a = b then ψ₀ else if a ≤ b then ψ₁ (b - a) else ψ₂ (a - b))) := by
          rw [Finset.sum_insert hnot]
          simp only [↓reduceIte]
          rw [hrow]
          congr 1
          have hsub : ∑ a ∈ Finset.Icc 1 m,
              ((if a = m + 1 then ψ₀ else if a ≤ m + 1 then ψ₁ (m + 1 - a) else ψ₂ (a - (m + 1))) +
                ∑ b ∈ Finset.Icc 1 m,
                  (if a = b then ψ₀ else if a ≤ b then ψ₁ (b - a) else ψ₂ (a - b))) =
              (∑ a ∈ Finset.Icc 1 m,
                (if a = m + 1 then ψ₀
                  else if a ≤ m + 1 then ψ₁ (m + 1 - a) else ψ₂ (a - (m + 1)))) +
                ∑ a ∈ Finset.Icc 1 m, ∑ b ∈ Finset.Icc 1 m,
                  (if a = b then ψ₀ else if a ≤ b then ψ₁ (b - a) else ψ₂ (a - b)) :=
            Finset.sum_add_distrib
          rw [Finset.sum_congr rfl fun a _ ↦ Finset.sum_insert hnot, hsub, hcol]
      _ = ((m + 1 : ℕ) : ℝ) * ψ₀ +
            ∑ i ∈ Finset.Icc 1 (m + 1), (((m + 1) - i : ℕ) : ℝ) * (ψ₁ i + ψ₂ i) := by
          rw [ih, hrhs_step, Finset.sum_add_distrib, Nat.cast_add, Nat.cast_one]
          ring

/-- **Proposition 2.13 (`prop:covariance-markov`)**: under stationary Markovian data
`IsMarkovScheme X π P Q` with `f ∈ L²(π)` and `0 < n`, `Cov(\hat{π}_n^k(f), \hat{π}_n^l(f))`
equals the lag decomposition over `i ∈ Finset.Icc 1 (n - 1)`. -/
theorem prop_2_13_covariance_markov {P : Kernel 𝒳 𝒳} [IsMarkovKernel P] {π : Measure 𝒳}
    [IsProbabilityMeasure π] (hπ : P.Invariant π) {X : ℕ → Ω → 𝒳} {Q : Measure Ω}
    (hX : IsMarkovScheme X π P Q) {f : 𝒳 → ℝ} (hf : MemLp f 2 π) {n : ℕ} (hn : 0 < n) (k l : ℕ) :
    cov[lookAheadFunEst P X k n f, lookAheadFunEst P X l n f; Q] =
      (n : ℝ)⁻¹ * (∑' y : 𝒳, π.real {y} * (P ^ k).integralOp f y * (P ^ l).integralOp f y -
          (∫ y, f y ∂π) ^ 2) +
        ((n : ℝ) ^ 2)⁻¹ * ∑ i ∈ Finset.Icc 1 (n - 1), ((n : ℝ) - (i : ℝ)) *
          (∑' y : 𝒳, ∑' z : 𝒳, π.real {y} * ((P ^ i) y).real {z} *
              ((P ^ k).integralOp f y * (P ^ l).integralOp f z +
                (P ^ l).integralOp f y * (P ^ k).integralOp f z) -
            2 * (∫ y, f y ∂π) ^ 2) := by
  have : IsProbabilityMeasure Q := hX.isProbabilityMeasure
  have hk_op : MemLp ((P ^ k).integralOp f) 2 π := memLp_integralOp_pow hπ hf k
  have hl_op : MemLp ((P ^ l).integralOp f) 2 π := memLp_integralOp_pow hπ hf l
  have hk_i (i : ℕ) (hi : 1 ≤ i) : MemLp (fun ω ↦ (P ^ k).integralOp f (X i ω)) 2 Q :=
    (hX.hasLaw_stationary hπ hi).memLp_comp hk_op
  have hl_j (j : ℕ) (hj : 1 ≤ j) : MemLp (fun ω ↦ (P ^ l).integralOp f (X j ω)) 2 Q :=
    (hX.hasLaw_stationary hπ hj).memLp_comp hl_op
  rw [lookAheadFunEst_eq, lookAheadFunEst_eq, covariance_const_mul_left,
    covariance_const_mul_right,
    covariance_fun_sum_fun_sum' (fun i hi ↦ hk_i i (Finset.mem_Icc.mp hi).1)
      (fun j hj ↦ hl_j j (Finset.mem_Icc.mp hj).1)]
  let ψ₀ : ℝ :=
    ∑' y : 𝒳, π.real {y} * (P ^ k).integralOp f y * (P ^ l).integralOp f y - (∫ y, f y ∂π) ^ 2
  let ψ₁ (d : ℕ) : ℝ :=
    ∑' y : 𝒳, ∑' z : 𝒳, π.real {y} * ((P ^ d) y).real {z} *
      (P ^ k).integralOp f y * (P ^ l).integralOp f z - (∫ y, f y ∂π) ^ 2
  let ψ₂ (d : ℕ) : ℝ :=
    ∑' y : 𝒳, ∑' z : 𝒳, π.real {y} * ((P ^ d) y).real {z} *
      (P ^ l).integralOp f y * (P ^ k).integralOp f z - (∫ y, f y ∂π) ^ 2
  have hdiag (a : ℕ) (ha : 1 ≤ a) :
      cov[fun ω ↦ (P ^ k).integralOp f (X a ω), fun ω ↦ (P ^ l).integralOp f (X a ω); Q] = ψ₀ := by
    have hlaw := hX.hasLaw_stationary hπ ha
    have hmk : Measurable ((P ^ k : Kernel 𝒳 𝒳).integralOp f) :=
      (P ^ k : Kernel 𝒳 𝒳).measurable_integralOp (measurable_of_countable f)
    have hml : Measurable ((P ^ l : Kernel 𝒳 𝒳).integralOp f) :=
      (P ^ l : Kernel 𝒳 𝒳).measurable_integralOp (measurable_of_countable f)
    rw [covariance_eq_sub (hk_i a ha) (hl_j a ha)]
    have hm1 : ∫ ω, (P ^ k).integralOp f (X a ω) ∂Q = ∫ y, (P ^ k).integralOp f y ∂π :=
      hlaw.integral_comp hmk.aestronglyMeasurable
    have hm2 : ∫ ω, (P ^ l).integralOp f (X a ω) ∂Q = ∫ y, (P ^ l).integralOp f y ∂π :=
      hlaw.integral_comp hml.aestronglyMeasurable
    have hm12 : ∫ ω, (P ^ k).integralOp f (X a ω) * (P ^ l).integralOp f (X a ω) ∂Q =
        ∫ y, (P ^ k).integralOp f y * (P ^ l).integralOp f y ∂π :=
      hlaw.integral_comp (hmk.mul hml).aestronglyMeasurable
    change ∫ ω, (P ^ k).integralOp f (X a ω) * (P ^ l).integralOp f (X a ω) ∂Q -
        (∫ ω, (P ^ k).integralOp f (X a ω) ∂Q) * (∫ ω, (P ^ l).integralOp f (X a ω) ∂Q) = ψ₀
    rw [hm12, hm1, hm2]
    have hc := cov_integralOp_pow_eq_tsum hπ hf k l
    rw [covariance_eq_sub hk_op hl_op] at hc
    exact hc
  have hcov_pair : ∀ a ∈ Finset.Icc 1 n, ∀ b ∈ Finset.Icc 1 n,
      cov[fun ω ↦ (P ^ k).integralOp f (X a ω), fun ω ↦ (P ^ l).integralOp f (X b ω); Q] =
        if a = b then ψ₀ else if a ≤ b then ψ₁ (b - a) else ψ₂ (a - b) := by
    intro a ha b hb
    have ha1 := (Finset.mem_Icc.mp ha).1
    have hb1 := (Finset.mem_Icc.mp hb).1
    by_cases heq : a = b
    · subst heq; simp only [↓reduceIte]; exact hdiag a ha1
    · simp only [heq, ↓reduceIte]
      by_cases hab : a ≤ b
      · simp only [hab, ↓reduceIte]
        exact (cov_lookAheadContrib_fun_eq_tsum_of_le hπ hX hf k l ha1 hab).2
      · simp only [hab, ↓reduceIte]
        rw [covariance_comm]
        exact (cov_lookAheadContrib_fun_eq_tsum_of_le hπ hX hf l k hb1 (le_of_not_ge hab)).2
  have hlag_combine (d : ℕ) : ψ₁ d + ψ₂ d =
      ∑' y : 𝒳, ∑' z : 𝒳, π.real {y} * ((P ^ d) y).real {z} *
        ((P ^ k).integralOp f y * (P ^ l).integralOp f z +
          (P ^ l).integralOp f y * (P ^ k).integralOp f z) -
        2 * (∫ y, f y ∂π) ^ 2 := by
    have hs1 := (cov_lookAheadContrib_fun_eq_tsum_of_le hπ hX hf k l (i := 1) (j := 1 + d)
      le_rfl (Nat.le_add_right 1 d)).1
    have hs2 := (cov_lookAheadContrib_fun_eq_tsum_of_le hπ hX hf l k (i := 1) (j := 1 + d)
      le_rfl (Nat.le_add_right 1 d)).1
    rw [show 1 + d - 1 = d by omega] at hs1 hs2
    have hsum1 : Summable fun p : 𝒳 × 𝒳 ↦ π.real {p.1} * ((P ^ d) p.1).real {p.2} *
        (P ^ k).integralOp f p.1 * (P ^ l).integralOp f p.2 :=
      hs1.of_norm_bounded fun p ↦ by
        rw [Real.norm_eq_abs, mul_assoc, abs_mul,
          abs_of_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg)]
    have hsum2 : Summable fun p : 𝒳 × 𝒳 ↦ π.real {p.1} * ((P ^ d) p.1).real {p.2} *
        (P ^ l).integralOp f p.1 * (P ^ k).integralOp f p.2 :=
      hs2.of_norm_bounded fun p ↦ by
        rw [Real.norm_eq_abs, mul_assoc, abs_mul,
          abs_of_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg)]
    have ht1 : ∑' y : 𝒳, ∑' z : 𝒳, π.real {y} * ((P ^ d) y).real {z} *
        (P ^ k).integralOp f y * (P ^ l).integralOp f z =
        ∑' p : 𝒳 × 𝒳, π.real {p.1} * ((P ^ d) p.1).real {p.2} *
          (P ^ k).integralOp f p.1 * (P ^ l).integralOp f p.2 :=
      hsum1.tsum_prod.symm
    have ht2 : ∑' y : 𝒳, ∑' z : 𝒳, π.real {y} * ((P ^ d) y).real {z} *
        (P ^ l).integralOp f y * (P ^ k).integralOp f z =
        ∑' p : 𝒳 × 𝒳, π.real {p.1} * ((P ^ d) p.1).real {p.2} *
          (P ^ l).integralOp f p.1 * (P ^ k).integralOp f p.2 :=
      hsum2.tsum_prod.symm
    have hadd_tsum : (∑' p : 𝒳 × 𝒳, π.real {p.1} * ((P ^ d) p.1).real {p.2} *
          (P ^ k).integralOp f p.1 * (P ^ l).integralOp f p.2) +
        (∑' p : 𝒳 × 𝒳, π.real {p.1} * ((P ^ d) p.1).real {p.2} *
          (P ^ l).integralOp f p.1 * (P ^ k).integralOp f p.2) =
        ∑' y : 𝒳, ∑' z : 𝒳, π.real {y} * ((P ^ d) y).real {z} *
          ((P ^ k).integralOp f y * (P ^ l).integralOp f z +
            (P ^ l).integralOp f y * (P ^ k).integralOp f z) := by
      rw [← hsum1.tsum_add hsum2, (hsum1.add hsum2).tsum_prod]
      refine tsum_congr fun y ↦ tsum_congr fun z ↦ by ring
    dsimp only [ψ₁, ψ₂]
    rw [ht1, ht2]
    linarith [hadd_tsum]
  have hsum_cast : ∑ i ∈ Finset.Icc 1 (n - 1), ((n - i : ℕ) : ℝ) * (ψ₁ i + ψ₂ i) =
      ∑ i ∈ Finset.Icc 1 (n - 1), ((n : ℝ) - (i : ℝ)) * (ψ₁ i + ψ₂ i) :=
    Finset.sum_congr rfl fun i hi ↦ by
      have hi2 : i ≤ n := (Finset.mem_Icc.mp hi).2.trans (Nat.sub_le n 1)
      rw [Nat.cast_sub hi2]
  rw [Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦ hcov_pair a ha b hb,
    sum_Icc_asym_diff_eq n ψ₀ ψ₁ ψ₂, hsum_cast]
  simp_rw [hlag_combine]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [← mul_assoc (n : ℝ)⁻¹ (n : ℝ)⁻¹ _, mul_add, ← mul_assoc ((n : ℝ)⁻¹ * (n : ℝ)⁻¹),
    show (n : ℝ)⁻¹ * (n : ℝ)⁻¹ * (n : ℝ) = (n : ℝ)⁻¹ by field_simp [hn0],
    show (n : ℝ)⁻¹ * (n : ℝ)⁻¹ = ((n : ℝ) ^ 2)⁻¹ by ring]

end CovarianceFormulas

end Papers.arxiv_2610_04069
