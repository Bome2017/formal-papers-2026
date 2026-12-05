module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Perrine Lacroix, Bertrand Michel, Franck
   Picard, Vincent Rivoirard, "Non-asymptotic two-sample kernel testing with the spectrally
   truncated normalized MMD", arXiv:2604.07153, https://arxiv.org/abs/2604.07153. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2604_07153.CalibratedQuantiles

/-!
# Joint Non-Vacuity Witness on a Genuine Reproducing Kernel Hilbert Space

Constructs a concrete 3-dimensional real RKHS (`witnessRKHS`) on `EuclideanSpace ℝ (Fin 3)` over
`Fin 3` together with a non-uniform probability measure (`witnessMeasure`), proving that all
standing and spectral-gap hypotheses of Theorem `the_theorem` and Corollary `bound_simple` hold
simultaneously on this genuine domain object under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2604_07153.witnessRKHS`
* `Papers.arxiv_2604_07153.witnessMeasure`
* `Papers.arxiv_2604_07153.witness_the_theorem_hypotheses`
* `Papers.arxiv_2604_07153.exists_the_theorem_witness`
* `Papers.arxiv_2604_07153.witnessSample`
* `Papers.arxiv_2604_07153.witness_selectedTruncation_eq_two`

## Source correspondence

* `KernelTesting_arxiv.tex` (`arXiv:2604.07153v1`), Sections 2.1,
  3.1, and 4.2.
-/

public section

namespace Papers.arxiv_2604_07153

open MeasureTheory ProbabilityTheory InnerProductSpace
open scoped RealInnerProductSpace ENNReal NNReal

section NonVacuityWitness

private noncomputable def witnessFeatureVec : Fin 3 → EuclideanSpace ℝ (Fin 3)
  | 0 => WithLp.toLp 2 ![1, 0, 1]
  | 1 => WithLp.toLp 2 ![-1, (1 / 2 : ℝ), 1]
  | 2 => WithLp.toLp 2 ![-1, -1, 1]

private lemma witnessCoe_injective :
    Function.Injective
      (ContinuousLinearMap.pi fun i : Fin 3 ↦ innerSL ℝ (witnessFeatureVec i)) := by
  refine (injective_iff_map_eq_zero _).mpr fun f hf ↦ ?_
  have h0 : ⟪witnessFeatureVec 0, f⟫_ℝ = 0 := congrFun hf 0
  have h1 : ⟪witnessFeatureVec 1, f⟫_ℝ = 0 := congrFun hf 1
  have h2 : ⟪witnessFeatureVec 2, f⟫_ℝ = 0 := congrFun hf 2
  dsimp [witnessFeatureVec] at h0 h1 h2
  rw [EuclideanSpace.inner_eq_star_dotProduct] at h0 h1 h2
  simp [dotProduct, Fin.sum_univ_three] at h0 h1 h2
  ext i; fin_cases i <;> simp <;> linarith

/-- Concrete 3-dimensional real RKHS structure on `EuclideanSpace ℝ (Fin 3)` over `Fin 3` with
feature vectors `(1, 0, 1)`, `(-1, 1/2, 1)`, `(-1, -1, 1)`. Registered as a scoped instance under
`Witness` to avoid global orphan instances on `EuclideanSpace`. -/
@[instance_reducible]
noncomputable def witnessRKHS : RKHS ℝ (EuclideanSpace ℝ (Fin 3)) (Fin 3) ℝ where
  coeCLM := ContinuousLinearMap.pi fun i : Fin 3 ↦ innerSL ℝ (witnessFeatureVec i)
  coeCLM_injective := witnessCoe_injective

namespace Witness
/-- Scoped `RKHS` instance for the concrete 3-dimensional witness space `witnessRKHS`. -/
noncomputable scoped instance instWitnessRKHS :
    RKHS ℝ (EuclideanSpace ℝ (Fin 3)) (Fin 3) ℝ :=
  witnessRKHS
end Witness

open scoped Witness

/-- Concrete non-uniform probability measure `(1/2) δ_0 + (1/3) δ_1 + (1/6) δ_2` on `Fin 3`. -/
noncomputable def witnessMeasure : Measure (Fin 3) :=
  ENNReal.ofReal (1 / 2) • Measure.dirac 0 + ENNReal.ofReal (1 / 3) • Measure.dirac 1 +
    ENNReal.ofReal (1 / 6) • Measure.dirac 2

private lemma isProbabilityMeasure_witnessMeasure : IsProbabilityMeasure witnessMeasure := by
  refine ⟨?_⟩
  simp only [witnessMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
    mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

private lemma witness_featureMap_eq (i : Fin 3) :
    featureMap (EuclideanSpace ℝ (Fin 3)) i = witnessFeatureVec i := by
  refine ext_inner_left ℝ fun f ↦ ?_
  rw [inner_featureMap_right]
  change (ContinuousLinearMap.pi fun j : Fin 3 ↦ innerSL ℝ (witnessFeatureVec j)) f i =
    ⟪f, witnessFeatureVec i⟫_ℝ
  rw [ContinuousLinearMap.pi_apply]
  simp [real_inner_comm]

private lemma witness_stronglyMeasurable :
    StronglyMeasurable (featureMap (EuclideanSpace ℝ (Fin 3))) :=
  continuous_of_discreteTopology.stronglyMeasurable

private lemma witness_isBoundedKernel : IsBoundedKernel (EuclideanSpace ℝ (Fin 3)) 3 := by
  refine (isBoundedKernel_iff _).mpr ⟨by norm_num, fun i ↦ ?_⟩
  rw [← norm_featureMap_sq, witness_featureMap_eq, EuclideanSpace.norm_sq_eq]
  fin_cases i <;> simp [witnessFeatureVec, Fin.sum_univ_three] <;> norm_num

private lemma witness_integral_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (g : Fin 3 → E) :
    ∫ z, g z ∂witnessMeasure =
      (1 / 2 : ℝ) • g 0 + (1 / 3 : ℝ) • g 1 + (1 / 6 : ℝ) • g 2 := by
  have hfin : ∀ (r : ℝ) (i : Fin 3), Integrable g (ENNReal.ofReal r • Measure.dirac i) := by
    intro r i
    have : IsFiniteMeasure (ENNReal.ofReal r • Measure.dirac i) := ⟨by simp⟩
    exact Integrable.of_finite
  simp only [witnessMeasure]
  rw [integral_add_measure ((hfin (1 / 2) 0).add_measure (hfin (1 / 3) 1)) (hfin (1 / 6) 2),
    integral_add_measure (hfin (1 / 2) 0) (hfin (1 / 3) 1), integral_smul_measure,
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num),
    ENNReal.toReal_ofReal (by norm_num)]

private lemma witness_meanEmbedding :
    meanEmbedding (EuclideanSpace ℝ (Fin 3)) witnessMeasure = WithLp.toLp 2 ![0, 0, 1] := by
  rw [meanEmbedding_def]; simp_rw [witness_featureMap_eq]; rw [witness_integral_eq]
  ext k; fin_cases k <;> simp [witnessFeatureVec] <;> norm_num

private lemma witness_covOp_basis (j : Fin 3) :
    (covOp (EuclideanSpace ℝ (Fin 3)) witnessMeasure).toContinuousLinearMap
        (EuclideanSpace.basisFun (Fin 3) ℝ j) =
      (![(1 : ℝ), (1 / 4 : ℝ), 0] j) • EuclideanSpace.basisFun (Fin 3) ℝ j := by
  have hprob := isProbabilityMeasure_witnessMeasure
  refine ext_inner_left ℝ fun u ↦ ?_
  rw [inner_covOp_apply (EuclideanSpace ℝ (Fin 3)) witnessMeasure witness_isBoundedKernel
    witness_stronglyMeasurable]
  simp_rw [witness_featureMap_eq, witness_meanEmbedding]
  rw [witness_integral_eq]
  have hd0 : witnessFeatureVec 0 - WithLp.toLp 2 ![0, 0, 1] = WithLp.toLp 2 ![1, 0, 0] := by
    ext k; fin_cases k <;> simp [witnessFeatureVec]
  have hd1 : witnessFeatureVec 1 - WithLp.toLp 2 ![0, 0, 1] =
      WithLp.toLp 2 ![-1, (1 / 2 : ℝ), 0] := by
    ext k; fin_cases k <;> simp [witnessFeatureVec]
  have hd2 : witnessFeatureVec 2 - WithLp.toLp 2 ![0, 0, 1] = WithLp.toLp 2 ![-1, -1, 0] := by
    ext k; fin_cases k <;> simp [witnessFeatureVec]
  simp only [hd0, hd1, hd2, smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct, inner_smul_right]
  fin_cases j <;> simp [dotProduct, Fin.sum_univ_three] <;> ring

private lemma witness_opEigenvalue :
    let C := covOp (EuclideanSpace ℝ (Fin 3)) witnessMeasure
    opEigenvalue C 0 = 1 ∧ opEigenvalue C 1 = 1 / 4 ∧ ∀ t, 2 ≤ t → opEigenvalue C t = 0 := by
  let C := covOp (EuclideanSpace ℝ (Fin 3)) witnessMeasure
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toHilbertBasis
  have hCb : ∀ j : Fin 3, C.toContinuousLinearMap (b j) =
      (![(1 : ℝ), (1 / 4 : ℝ), 0] j) • b j := fun j ↦ by
    simp only [b, OrthonormalBasis.coe_toHilbertBasis]; exact witness_covOp_basis j
  have hnorm : ∀ j : Fin 3, ‖C.toContinuousLinearMap (b j)‖ = ![(1 : ℝ), (1 / 4 : ℝ), 0] j := by
    intro j; rw [hCb j, norm_smul, b.orthonormal.1 j, mul_one, Real.norm_of_nonneg]
    fin_cases j <;> norm_num
  have hpair : Pairwise fun i j : Fin 3 ↦
      ⟪C.toContinuousLinearMap (b i), C.toContinuousLinearMap (b j)⟫_ℝ = 0 := by
    intro i j hij; rw [hCb i, hCb j, inner_smul_left, inner_smul_right, b.orthonormal.2 hij]; simp
  have h0 : opEigenvalue C 0 = 1 := by
    rw [opEigenvalue_def]
    refine le_antisymm ?_ ?_
    · exact_mod_cast b.singularValue_le_of_pairwise_inner_eq_zero hpair (s := ∅) (by simp)
        (c := (1 : ℝ≥0)) fun i _ ↦ by rw [hnorm i]; fin_cases i <;> norm_num
    · exact b.le_singularValue_of_pairwise_inner_eq_zero hpair (s := {0}) (by simp)
        (c := 1) fun i hi ↦ by
          simp only [Finset.mem_singleton] at hi; subst hi; rw [hnorm 0]; norm_num
  have h1 : opEigenvalue C 1 = 1 / 4 := by
    rw [opEigenvalue_def]
    refine le_antisymm ?_ ?_
    · exact_mod_cast b.singularValue_le_of_pairwise_inner_eq_zero hpair (s := {0}) (by simp)
        (c := (1 / 4 : ℝ≥0)) fun i hi ↦ by
          simp only [Finset.mem_singleton] at hi; rw [hnorm i]
          fin_cases i
          · exact absurd rfl hi
          · norm_num
          · norm_num
    · exact b.le_singularValue_of_pairwise_inner_eq_zero hpair (s := {0, 1}) (by decide)
        (c := 1 / 4) fun i hi ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl <;> rw [hnorm _] <;> norm_num
  have h2 : ∀ t, 2 ≤ t → opEigenvalue C t = 0 := by
    intro t ht
    refine le_antisymm ?_ (opEigenvalue_nonneg C t)
    rw [opEigenvalue_def]
    exact_mod_cast b.singularValue_le_of_pairwise_inner_eq_zero hpair (s := {0, 1}) (by simpa)
      (c := 0) fun i hi ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi; rw [hnorm i]
        fin_cases i <;> [exact absurd rfl hi.1; exact absurd rfl hi.2; norm_num]
  exact ⟨h0, h1, h2⟩

/-- Explicit joint non-vacuity witness on `EuclideanSpace ℝ (Fin 3)` and `witnessMeasure`
satisfying all standing and spectral hypotheses of Theorem `the_theorem` and Corollary
`bound_simple` simultaneously at `n = 10 ^ 10`, `T = 2`, `Mk = 3`, `δ = 1`, `c = 1`. -/
theorem witness_the_theorem_hypotheses :
    let C := covOp (EuclideanSpace ℝ (Fin 3)) witnessMeasure
    IsProbabilityMeasure witnessMeasure ∧
      StronglyMeasurable (featureMap (EuclideanSpace ℝ (Fin 3))) ∧
      IsBoundedKernel (EuclideanSpace ℝ (Fin 3)) 3 ∧
      HasSimpleEigenvalues C ∧
      0 < opEigenvalue C 0 ∧
      0 < opEigenvalue C 1 ∧
      SpectralGapCondition (10 ^ 10) 2 3 1 (spectralHalfGap C) ∧
      EigenvalueCondition (10 ^ 10) 2 3 1 (opEigenvalue C) (spectralHalfGap C) ∧
      SimplifiedQuantileCondition 1 (10 ^ 10) 2 3 1 (opEigenvalue C) (spectralHalfGap C) := by
  let C := covOp (EuclideanSpace ℝ (Fin 3)) witnessMeasure
  have h0 : opEigenvalue C 0 = 1 := witness_opEigenvalue.1
  have h1 : opEigenvalue C 1 = 1 / 4 := witness_opEigenvalue.2.1
  have h2 : ∀ t, 2 ≤ t → opEigenvalue C t = 0 := witness_opEigenvalue.2.2
  have hsimple : HasSimpleEigenvalues C := by
    rw [hasSimpleEigenvalues_iff]; intro t ht
    rcases lt_trichotomy t 1 with ht0 | rfl | ht2
    · have : t = 0 := by omega
      subst this; linarith
    · linarith [h2 2 (by decide)]
    · linarith [h2 t ht2]
  have hgap0 : spectralHalfGap C 0 = 3 / 8 := by
    rw [spectralHalfGap_def, spectralHalfGapFromSeq_zero, h0, h1]; norm_num
  have hgap1 : spectralHalfGap C 1 = 1 / 8 := by
    rw [spectralHalfGap_def, spectralHalfGapFromSeq_succ, h0, h1, h2 2 (by decide)]; norm_num
  have hsqrtn : √((10 ^ 10 : ℕ) : ℝ) = 10 ^ 5 := by
    rw [show ((10 ^ 10 : ℕ) : ℝ) = (10 ^ 5 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt2_lt : √2 < (1.42 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsqrt2_half : √((1 : ℝ) / 2) < 1 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsq_dn : √((1 : ℝ) / ((10 ^ 10 : ℕ) : ℝ)) = (10 ^ 5 : ℝ)⁻¹ := by
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one, hsqrtn, one_div]
  have hsp1 : SpectralGapCondition (10 ^ 10) 2 3 1 (spectralHalfGap C) := by
    rw [spectralGapCondition_iff]; intro t ht
    have hlt : (12 * (3 : ℝ) / √((10 ^ 10 : ℕ) : ℝ)) * (1 + √((1 : ℝ) / 2)) < 1 / 8 := by
      rw [hsqrtn]; nlinarith [hsqrt2_half]
    interval_cases t <;> linarith [hgap0, hgap1]
  have hk1_ub : ∀ Δt : ℝ, (1 / 8 : ℝ) ≤ Δt → Δt ≤ 3 / 2 →
      quantileTermK1 (10 ^ 10) 3 1 Δt < 1 / 4 := by
    intro Δt hΔt_lb hΔt_ub
    have hle := quantileTermK1_le_asymptotic (n := 10 ^ 10) (by decide) (Mk := 3) (δ := 1)
      (Δt := Δt) (by norm_num) le_rfl (by norm_num) (by linarith) hΔt_ub
    rw [hsq_dn] at hle
    have hdiv : 300 * (3 : ℝ) ^ 2 / Δt ≤ 300 * 9 / (1 / 8) := by
      rw [show 300 * (3 : ℝ) ^ 2 = 300 * 9 by norm_num]
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hΔt_lb
    calc quantileTermK1 (10 ^ 10) 3 1 Δt
        ≤ 4 * 3 * (10 ^ 5 : ℝ)⁻¹ + (300 * 3 ^ 2 / Δt) * (10 ^ 5 : ℝ)⁻¹ := hle
    _ ≤ 4 * 3 * (10 ^ 5 : ℝ)⁻¹ + (300 * 9 / (1 / 8)) * (10 ^ 5 : ℝ)⁻¹ := by gcongr
    _ < 1 / 4 := by norm_num
  have heig : EigenvalueCondition (10 ^ 10) 2 3 1 (opEigenvalue C) (spectralHalfGap C) := by
    rw [eigenvalueCondition_iff]; intro t ht; interval_cases t
    · exact (hk1_ub (spectralHalfGap C 0) (by linarith) (by linarith)).trans (by linarith)
    · exact (hk1_ub (spectralHalfGap C 1) (by linarith) (by linarith)).trans_eq h1.symm
  have hsp3 :
      SimplifiedQuantileCondition 1 (10 ^ 10) 2 3 1 (opEigenvalue C) (spectralHalfGap C) := by
    rw [simplifiedQuantileCondition_iff]; intro t ht
    have hk2_ub : 1 * quantileTermK2 (10 ^ 10) 3 1 / √1 < 1 / 100 := by
      rw [quantileTermK2_def, Real.sqrt_one, div_one, one_mul]
      have h3rpow : (3 : ℝ) ^ ((3 : ℝ) / 2) ≤ 6 := by
        have hsq : ((3 : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 ≤ (6 : ℝ) ^ 2 := by
          rw [← Real.rpow_natCast ((3 : ℝ) ^ ((3 : ℝ) / 2)) 2, ← Real.rpow_mul (by norm_num)]
          norm_num
        exact (sq_le_sq₀ (by positivity) (by norm_num)).mp hsq
      have hden : √(2 * ((10 ^ 10 : ℕ) : ℝ)) = √2 * 10 ^ 5 := by
        rw [Real.sqrt_mul zero_le_two, hsqrtn]
      rw [hden]
      have hsqrt2_ge : (1 : ℝ) ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
      have hdiv_le : 12 * (3 : ℝ) ^ ((3 : ℝ) / 2) / (√2 * 10 ^ 5) ≤ 12 * 6 / (1 * 10 ^ 5) :=
        div_le_div₀ (by positivity) (by linarith) (by positivity) (by gcongr)
      have hm1 : 1 + √(2 * (1 : ℝ)) ≤ 3 := by rw [mul_one]; linarith [hsqrt2_lt]
      have hm2 : 1 + √((1 : ℝ) / 2) ≤ 2 := by linarith [hsqrt2_half]
      calc 12 * (3 : ℝ) ^ ((3 : ℝ) / 2) / (√2 * 10 ^ 5) * (1 + √(2 * 1)) * (1 + √(1 / 2))
          ≤ (12 * 6 / (1 * 10 ^ 5)) * 3 * 2 := by gcongr
      _ < 1 / 100 := by norm_num
    have hrhs_lb : 1 / 100 ≤ spectralHalfGap C t * √(opEigenvalue C t -
        4 * 3 * √((1 : ℝ) / ((10 ^ 10 : ℕ) : ℝ))) := by
      have h1_lb : (1 / 10 : ℝ) ≤ √(opEigenvalue C t - 4 * 3 * √((1 : ℝ) / ((10 ^ 10 : ℕ) : ℝ))) :=
        by rw [hsq_dn]; refine Real.le_sqrt_of_sq_le ?_; interval_cases t <;> linarith [h0, h1]
      have hgap_ge : (1 / 8 : ℝ) ≤ spectralHalfGap C t := by
        interval_cases t <;> linarith [hgap0, hgap1]
      calc (1 / 100 : ℝ) ≤ (1 / 8) * (1 / 10) := by norm_num
      _ ≤ spectralHalfGap C t * √(opEigenvalue C t - 4 * 3 * √((1 : ℝ) / ((10 ^ 10 : ℕ) : ℝ))) :=
        mul_le_mul hgap_ge h1_lb (by norm_num) (by positivity)
    exact hk2_ub.le.trans hrhs_lb
  exact ⟨isProbabilityMeasure_witnessMeasure, witness_stronglyMeasurable, witness_isBoundedKernel,
    hsimple, by linarith, by linarith, hsp1, heig, hsp3⟩

/-- Existential packaging of the joint non-vacuity witness for Theorem `the_theorem` and
Corollary `bound_simple`. -/
theorem exists_the_theorem_witness :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (_ : RKHS ℝ H (Fin 3) ℝ) (P : Measure (Fin 3)),
      IsProbabilityMeasure P ∧
      StronglyMeasurable (featureMap H) ∧
      IsBoundedKernel H 3 ∧
      HasSimpleEigenvalues (covOp H P) ∧
      0 < opEigenvalue (covOp H P) 0 ∧
      0 < opEigenvalue (covOp H P) 1 ∧
      SpectralGapCondition (10 ^ 10) 2 3 1 (spectralHalfGap (covOp H P)) ∧
      EigenvalueCondition (10 ^ 10) 2 3 1 (opEigenvalue (covOp H P))
        (spectralHalfGap (covOp H P)) ∧
      SimplifiedQuantileCondition 1 (10 ^ 10) 2 3 1 (opEigenvalue (covOp H P))
        (spectralHalfGap (covOp H P)) :=
  ⟨EuclideanSpace ℝ (Fin 3), inferInstance, inferInstance, inferInstance, witnessRKHS,
    witnessMeasure, witness_the_theorem_hypotheses⟩

/-- Concrete 24-point balanced sample `X : Fin 24 → Fin 3` matching the weights
`(1/2, 1/3, 1/6)` (`12` copies of `0`, `8` copies of `1`, `4` copies of `2`), so that
`empiricalWithinGroupCovOp (EuclideanSpace ℝ (Fin 3)) witnessSample witnessSample` has
eigenvalues `(1, 1/4, 0)`, spectral half-gaps `(3/8, 1/8, 0)`, and data-driven truncation
`selectedTruncation 24 ... = 2`. -/
noncomputable def witnessSample : Fin 24 → Fin 3 := fun i ↦
  if i.1 < 12 then 0 else if i.1 < 20 then 1 else 2

private lemma witnessSample_meanEmbedding :
    empiricalMeanEmbedding (EuclideanSpace ℝ (Fin 3)) witnessSample =
      WithLp.toLp 2 ![0, 0, 1] := by
  rw [empiricalMeanEmbedding_def]
  simp_rw [witness_featureMap_eq]
  ext k
  fin_cases k <;> simp [witnessSample, witnessFeatureVec, Fin.sum_univ_succ] <;> norm_num

private lemma witnessSample_covOp_basis (j : Fin 3) :
    (empiricalWithinGroupCovOp (EuclideanSpace ℝ (Fin 3)) witnessSample witnessSample
        ).toContinuousLinearMap (EuclideanSpace.basisFun (Fin 3) ℝ j) =
      (![(1 : ℝ), (1 / 4 : ℝ), 0] j) • EuclideanSpace.basisFun (Fin 3) ℝ j := by
  refine ext_inner_left ℝ fun u ↦ ?_
  rw [empiricalWithinGroupCovOp_balanced (EuclideanSpace ℝ (Fin 3)) (by decide : 0 < 24),
    TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_add,
    TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul,
    add_apply, smul_apply,
    empiricalCovOp_def,
    TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul, toContinuousLinearMap_sum,
    smul_apply, sum_apply,
    inner_add_right, inner_smul_right, inner_smul_right, inner_sum]
  simp_rw [toContinuousLinearMap_outerSq_apply, inner_smul_right, witness_featureMap_eq,
    witnessSample_meanEmbedding, EuclideanSpace.inner_eq_star_dotProduct]
  fin_cases j <;>
    simp [witnessSample, witnessFeatureVec, dotProduct, Fin.sum_univ_succ] <;>
    ring

private lemma witnessSample_opEigenvalue :
    let C := empiricalWithinGroupCovOp (EuclideanSpace ℝ (Fin 3)) witnessSample witnessSample
    opEigenvalue C 0 = 1 ∧ opEigenvalue C 1 = 1 / 4 ∧ ∀ t, 2 ≤ t → opEigenvalue C t = 0 := by
  let C := empiricalWithinGroupCovOp (EuclideanSpace ℝ (Fin 3)) witnessSample witnessSample
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toHilbertBasis
  have hCb : ∀ j : Fin 3, C.toContinuousLinearMap (b j) =
      (![(1 : ℝ), (1 / 4 : ℝ), 0] j) • b j := fun j ↦ by
    simp only [b, OrthonormalBasis.coe_toHilbertBasis]; exact witnessSample_covOp_basis j
  have hnorm : ∀ j : Fin 3, ‖C.toContinuousLinearMap (b j)‖ = ![(1 : ℝ), (1 / 4 : ℝ), 0] j := by
    intro j; rw [hCb j, norm_smul, b.orthonormal.1 j, mul_one, Real.norm_of_nonneg]
    fin_cases j <;> norm_num
  have hpair : Pairwise fun i j : Fin 3 ↦
      ⟪C.toContinuousLinearMap (b i), C.toContinuousLinearMap (b j)⟫_ℝ = 0 := by
    intro i j hij; rw [hCb i, hCb j, inner_smul_left, inner_smul_right, b.orthonormal.2 hij]; simp
  have h0 : opEigenvalue C 0 = 1 := by
    rw [opEigenvalue_def]
    refine le_antisymm ?_ ?_
    · exact_mod_cast b.singularValue_le_of_pairwise_inner_eq_zero hpair (s := ∅) (by simp)
        (c := (1 : ℝ≥0)) fun i _ ↦ by rw [hnorm i]; fin_cases i <;> norm_num
    · exact b.le_singularValue_of_pairwise_inner_eq_zero hpair (s := {0}) (by simp)
        (c := 1) fun i hi ↦ by
          simp only [Finset.mem_singleton] at hi; subst hi; rw [hnorm 0]; norm_num
  have h1 : opEigenvalue C 1 = 1 / 4 := by
    rw [opEigenvalue_def]
    refine le_antisymm ?_ ?_
    · exact_mod_cast b.singularValue_le_of_pairwise_inner_eq_zero hpair (s := {0}) (by simp)
        (c := (1 / 4 : ℝ≥0)) fun i hi ↦ by
          simp only [Finset.mem_singleton] at hi; rw [hnorm i]
          fin_cases i
          · exact absurd rfl hi
          · norm_num
          · norm_num
    · exact b.le_singularValue_of_pairwise_inner_eq_zero hpair (s := {0, 1}) (by decide)
        (c := 1 / 4) fun i hi ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl <;> rw [hnorm _] <;> norm_num
  have h2 : ∀ t, 2 ≤ t → opEigenvalue C t = 0 := by
    intro t ht
    refine le_antisymm ?_ (opEigenvalue_nonneg C t)
    rw [opEigenvalue_def]
    exact_mod_cast b.singularValue_le_of_pairwise_inner_eq_zero hpair (s := {0, 1}) (by simpa)
      (c := 0) fun i hi ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi; rw [hnorm i]
        fin_cases i <;> [exact absurd rfl hi.1; exact absurd rfl hi.2; norm_num]
  exact ⟨h0, h1, h2⟩

/-- Joint non-vacuity witness for the data-driven calibration theorems
(`dataDriven_empiricalQuantile_bounds`, `dataDriven_empiricalQuantile_half_bounds`,
`dataDriven_empiricalQuantile_strict_lt`, and
`dataDriven_empiricalQuantile_tendsto_zero_and_top`): on `EuclideanSpace ℝ (Fin 3)` with
`witnessRKHS` and `witnessSample` (`n = 24`), `Σ̂` has simple positive eigenvalues
`(1, 1/4, 0)` and data-driven truncation `selectedTruncation 24 ... = 2 ≥ 2`. -/
theorem witness_selectedTruncation_eq_two :
    let C := empiricalWithinGroupCovOp (EuclideanSpace ℝ (Fin 3)) witnessSample witnessSample
    HasSimpleEigenvalues C ∧
      0 < opEigenvalue C 0 ∧
      0 < spectralHalfGap C 0 ∧
      selectedTruncation 24 (opEigenvalue C) (spectralHalfGap C) = 2 := by
  let C := empiricalWithinGroupCovOp (EuclideanSpace ℝ (Fin 3)) witnessSample witnessSample
  have h0 : opEigenvalue C 0 = 1 := witnessSample_opEigenvalue.1
  have h1 : opEigenvalue C 1 = 1 / 4 := witnessSample_opEigenvalue.2.1
  have h2 : ∀ t, 2 ≤ t → opEigenvalue C t = 0 := witnessSample_opEigenvalue.2.2
  have hsimple : HasSimpleEigenvalues C := by
    rw [hasSimpleEigenvalues_iff]; intro t ht
    rcases lt_trichotomy t 1 with ht0 | rfl | ht2
    · have : t = 0 := by omega
      subst this; linarith
    · linarith [h2 2 (by decide)]
    · linarith [h2 t ht2]
  have hgap0 : spectralHalfGap C 0 = 3 / 8 := by
    rw [spectralHalfGap_def, spectralHalfGapFromSeq_zero, h0, h1]; norm_num
  have hgap1 : spectralHalfGap C 1 = 1 / 8 := by
    rw [spectralHalfGap_def, spectralHalfGapFromSeq_succ, h0, h1, h2 2 (by decide)]; norm_num
  have hsqrt48 : (4 : ℝ) ≤ √(2 * ((24 : ℕ) : ℝ)) := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hgap_snr : √(spectralHalfGap C 0) / √((24 : ℕ) : ℝ) = 1 / 8 := by
    rw [hgap0, ← Real.sqrt_div (by norm_num)]
    rw [show (3 / 8 : ℝ) / ((24 : ℕ) : ℝ) = (1 / 8 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hlam_snr : √(opEigenvalue C 0) / √(2 * ((24 : ℕ) : ℝ)) ≤ 1 / 4 := by
    rw [h0, Real.sqrt_one, div_le_iff₀ (by positivity)]
    calc (1 : ℝ) = 1 / 4 * 4 := by norm_num
      _ ≤ 1 / 4 * √(2 * ((24 : ℕ) : ℝ)) := by gcongr
  let S : Set ℕ := {t : ℕ | ∀ s < t,
    √(opEigenvalue C 0) / √(2 * ((24 : ℕ) : ℝ)) ≤ opEigenvalue C s ∧
      √(spectralHalfGap C 0) / √((24 : ℕ) : ℝ) ≤ 2 * spectralHalfGap C s}
  have hbdd : BddAbove S := by
    refine ⟨2, fun t ht ↦ ?_⟩
    by_contra hgt
    have h2lt : 2 < t := Nat.lt_of_not_ge hgt
    have hcond := (ht 2 h2lt).1
    rw [h2 2 le_rfl, h0, Real.sqrt_one] at hcond
    have hpos_lhs : 0 < 1 / √(2 * ((24 : ℕ) : ℝ)) := by positivity
    linarith
  have h2_mem : (2 : ℕ) ∈ S := by
    intro s hs
    interval_cases s
    · refine ⟨?_, ?_⟩
      · linarith [h0]
      · rw [hgap_snr, hgap0]; norm_num
    · refine ⟨?_, ?_⟩
      · linarith [h1]
      · rw [hgap_snr, hgap1]; norm_num
  have hT_eq : selectedTruncation 24 (opEigenvalue C) (spectralHalfGap C) = 2 := by
    rw [selectedTruncation_def]
    refine le_antisymm ?_ (le_csSup hbdd h2_mem)
    exact csSup_le ⟨2, h2_mem⟩ fun t ht ↦ by
      by_contra hgt
      have h2lt : 2 < t := Nat.lt_of_not_ge hgt
      have hcond := (ht 2 h2lt).1
      rw [h2 2 le_rfl, h0, Real.sqrt_one] at hcond
      have hpos_lhs : 0 < 1 / √(2 * ((24 : ℕ) : ℝ)) := by positivity
      linarith
  exact ⟨hsimple, by linarith, by linarith, hT_eq⟩

end NonVacuityWitness

end Papers.arxiv_2604_07153
