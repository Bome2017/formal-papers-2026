module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanjie Dong, "Notes on Uniform Policy Score
   Bounds and Lipschitz Continuity for Truncated Gaussian, Product Cauchy, Boltzmann, and
   Softmax Policies", arXiv:2610.15690 (v1), https://arxiv.org/abs/2610.15690v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_15690.TruncatedGaussian
public import Papers.arxiv_2610_15690.ProductCauchy
public import Papers.arxiv_2610_15690.Softmax
public import Papers.arxiv_2610_15690.BoltzmannLipschitz

/-!
# Unconditional Non-Degenerate Joint-Hypothesis Witnesses

This module constructs explicit, non-degenerate joint-hypothesis witness theorems instantiating
Propositions 1–4 and the Section 6 comparison summary (`four_policy_score_regularity_comparison`)
of Yanjie Dong, *"Notes on Uniform Policy Score Bounds and Lipschitz Continuity for Truncated
Gaussian, Product Cauchy, Boltzmann, and Softmax Policies"* (`arXiv:2610.15690v1`), under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `exists_truncGauss_score_regularity_witness`: non-degenerate witness for Section 2 (Proposition 1)
  with bounded Lebesgue-measurable non-convex disconnected two-square support
  $[0, 1]^2 \cup [2, 3]^2 \subset \mathbb{R}^2$ of positive volume and positive diameter,
  non-diagonal symmetric positive definite covariance matrix
  $\Sigma = \begin{pmatrix} 2 & 1 \\ 1 & 2 \end{pmatrix}$, and orthonormal state features.
- `exists_scalar_truncGauss_score_regularity_witness`: non-degenerate witness for the scalar
  truncated Gaussian specialization (Corollary 1) on $[\ell, u] = [-1, 1]$ with $\sigma = 2$,
  $B = 1$, and orthonormal state features.
- `exists_productCauchy_score_regularity_witness`: non-degenerate witness for Section 3
  (Proposition 2) with distinct coordinate scale parameters $\gamma = (1, 2)$ on $\mathbb{R}^2$.
- `exists_boltzmann_score_regularity_rank_two_witness`: non-degenerate witness for Section 4
  (Proposition 3) on a three-action counting-measure space with bounded $2 \times 2$ matrix
  features realizing a full-rank ($\mathrm{rank} = 2$) score matrix at $W = 0$.
- `exists_softmax_score_regularity_witness`: non-degenerate witness for Section 5 (Proposition 4)
  with $K = 3$ actions and $d = 2$ state features.
- `exists_binaryLogit_score_regularity_witness`: non-degenerate witness for the single free
  binary logit specialization (Corollary 2) with $\tau = 2$, $B = 1$, and uniform action
  probabilities $(1/2, 1/2)$ at $w = 0$.
- `exists_four_policy_comparison_witness`: joint non-degenerate witness instantiating
  `four_policy_score_regularity_comparison` across all four policy classes in Section 6 (Table 1).
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset Metric
open scoped BigOperators Matrix Matrix.Norms.L2Operator RealInnerProductSpace ENNReal Topology

namespace Papers.arxiv_2610_15690

/-! ### 1. Truncated Gaussian Non-Convex Support and Non-Diagonal Covariance Witness -/

section TruncatedGaussianWitness

private def unitSquareSupport : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x 1 ∈ Set.Icc (0 : ℝ) 1}

private def shiftedSquareSupport : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Icc (2 : ℝ) 3 ∧ x 1 ∈ Set.Icc (2 : ℝ) 3}

private def twoSquareSupport : Set (EuclideanSpace ℝ (Fin 2)) :=
  unitSquareSupport ∪ shiftedSquareSupport

private lemma norm_sq_fin_two (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
  simp [sq]

private lemma isBounded_twoSquareSupport : Bornology.IsBounded twoSquareSupport := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))]
  refine ⟨6, fun x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖x‖ ^ 2 ≤ 6 ^ 2 := by
    rw [norm_sq_fin_two]
    rcases hx with ⟨hx0, hx1⟩ | ⟨hx0, hx1⟩ <;> nlinarith [hx0.1, hx0.2, hx1.1, hx1.2]
  nlinarith [norm_nonneg x]

private lemma measurableSet_squareBox (a b : ℝ) :
    MeasurableSet {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Icc a b ∧ x 1 ∈ Set.Icc a b} := by
  have h0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    (continuous_apply 0).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℝ))
  have h1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    (continuous_apply 1).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℝ))
  exact (measurableSet_Icc.preimage h0.measurable).inter
    (measurableSet_Icc.preimage h1.measurable)

private lemma measurableSet_unitSquareSupport : MeasurableSet unitSquareSupport :=
  measurableSet_squareBox 0 1

private lemma measurableSet_shiftedSquareSupport : MeasurableSet shiftedSquareSupport :=
  measurableSet_squareBox 2 3

private lemma measurableSet_twoSquareSupport : MeasurableSet twoSquareSupport :=
  measurableSet_unitSquareSupport.union measurableSet_shiftedSquareSupport

private lemma volume_unitSquareSupport : volume unitSquareSupport = 1 := by
  have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)) volume volume :=
    PiLp.volume_preserving_toLp (Fin 2)
  have hpre : (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)) ⁻¹' unitSquareSupport =
      Set.univ.pi (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) := by
    ext x
    change (x 0 ∈ Set.Icc 0 1 ∧ x 1 ∈ Set.Icc 0 1) ↔
      x ∈ Set.univ.pi (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1)
    simp only [Set.mem_univ_pi, Fin.forall_fin_two]
  rw [← hmp.measure_preimage measurableSet_unitSquareSupport.nullMeasurableSet,
    hpre, volume_pi, Measure.pi_pi]
  simp [Real.volume_Icc]

private lemma volume_twoSquareSupport_pos : 0 < volume twoSquareSupport := by
  have hle : volume unitSquareSupport ≤ volume twoSquareSupport :=
    measure_mono Set.subset_union_left
  rw [volume_unitSquareSupport] at hle
  exact lt_of_lt_of_le zero_lt_one hle

private noncomputable def originPointFinTwo : EuclideanSpace ℝ (Fin 2) := 0

private noncomputable def cornerPointFinTwo : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun _ : Fin 2 ↦ (3 : ℝ))

private lemma originPointFinTwo_mem : originPointFinTwo ∈ twoSquareSupport :=
  Or.inl ⟨by simp [originPointFinTwo], by simp [originPointFinTwo]⟩

private lemma cornerPointFinTwo_mem : cornerPointFinTwo ∈ twoSquareSupport :=
  Or.inr
    ⟨⟨by simp [cornerPointFinTwo]; norm_num, by simp [cornerPointFinTwo]⟩,
     ⟨by simp [cornerPointFinTwo]; norm_num, by simp [cornerPointFinTwo]⟩⟩

private lemma not_convex_twoSquareSupport : ¬ Convex ℝ twoSquareSupport := by
  intro hconv
  have hm := hconv originPointFinTwo_mem cornerPointFinTwo_mem
    (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  have hcoord : ((1 / 2 : ℝ) • originPointFinTwo + (1 / 2 : ℝ) • cornerPointFinTwo) 0 =
      (3 / 2 : ℝ) := by
    simp [originPointFinTwo, cornerPointFinTwo]
    norm_num
  rcases hm with ⟨hm0, _⟩ | ⟨hm0, _⟩ <;>
    · rw [hcoord] at hm0
      norm_num at hm0

private lemma diam_twoSquareSupport_pos : 0 < Metric.diam twoSquareSupport := by
  have hne : originPointFinTwo ≠ cornerPointFinTwo := by
    intro h
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
    simp [originPointFinTwo, cornerPointFinTwo] at h0
  exact (dist_pos.mpr hne).trans_le
    (Metric.dist_le_diam_of_mem isBounded_twoSquareSupport
      originPointFinTwo_mem cornerPointFinTwo_mem)

private def nonDiagPosDefMat : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(2 : ℝ), 1; 1, 2]

private lemma nonDiagPosDefMat_offDiag_ne_zero : nonDiagPosDefMat 0 1 ≠ 0 := by
  simp [nonDiagPosDefMat]

private lemma posDef_nonDiagPosDefMat : nonDiagPosDefMat.PosDef := by
  let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  have hB_psd : (B * Bᴴ).PosSemidef := Matrix.posSemidef_self_mul_conjTranspose B
  have heq : (1 : Matrix (Fin 2) (Fin 2) ℝ) + B * Bᴴ = nonDiagPosDefMat := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [nonDiagPosDefMat, B, Matrix.mul_apply] <;>
      norm_num
  rw [← heq]
  exact Matrix.PosDef.one.add_posSemidef hB_psd

private noncomputable def basisFeatureMap : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  fun s ↦ EuclideanSpace.single s (1 : ℝ)

private lemma norm_basisFeatureMap_le (s : Fin 2) : ‖basisFeatureMap s‖ ≤ 1 := by
  have hsq : ‖basisFeatureMap s‖ ^ 2 = 1 := by
    rw [basisFeatureMap, ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_single_left]
    simp
  nlinarith [norm_nonneg (basisFeatureMap s)]

/-- Unconditional non-degenerate witness for Section 2 (Proposition 1) with a bounded
Lebesgue-measurable non-convex two-square support and a non-diagonal symmetric positive definite
covariance matrix. -/
theorem exists_truncGauss_score_regularity_witness :
    ∃ (A : Set (EuclideanSpace ℝ (Fin 2))) (S : Matrix (Fin 2) (Fin 2) ℝ)
      (φ : Fin 2 → EuclideanSpace ℝ (Fin 2)) (B : ℝ),
      Bornology.IsBounded A ∧ MeasurableSet A ∧ 0 < volume A ∧ ¬ Convex ℝ A ∧
      S.PosDef ∧ S 0 1 ≠ 0 ∧ 0 < B ∧ (∀ s, ‖φ s‖ ≤ B) ∧ 0 < Metric.diam A ∧
      SatisfiesScoreRegularity (policyScore (truncGaussPolicyDensity A S φ)) A
        (truncGaussRadius B (Metric.diam A) S)
        (truncGaussLipschitzConst B (Metric.diam A) S) :=
  ⟨twoSquareSupport, nonDiagPosDefMat, basisFeatureMap, 1,
    isBounded_twoSquareSupport, measurableSet_twoSquareSupport, volume_twoSquareSupport_pos,
    not_convex_twoSquareSupport, posDef_nonDiagPosDefMat, nonDiagPosDefMat_offDiag_ne_zero,
    zero_lt_one, norm_basisFeatureMap_le, diam_twoSquareSupport_pos,
    satisfiesScoreRegularity_truncGauss_diam isBounded_twoSquareSupport
      measurableSet_twoSquareSupport volume_twoSquareSupport_pos posDef_nonDiagPosDefMat
      basisFeatureMap norm_basisFeatureMap_le⟩

/-- Unconditional non-degenerate witness for the scalar truncated Gaussian specialization
(Corollary 1) on `[ℓ, u] = [-1, 1]` with `σ = 2` (`σ ≠ 0` and `σ ≠ 1`), `B = 1`, and
`φ = basisFeatureMap`. -/
theorem exists_scalar_truncGauss_score_regularity_witness :
    ∃ (ℓ u σ B : ℝ) (φ : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      ℓ < u ∧ σ ≠ 0 ∧ σ ≠ 1 ∧ 0 < B ∧ B ≤ 1 ∧ (∀ s, ‖φ s‖ ≤ B) ∧
      SatisfiesScoreRegularity
        (policyScore (truncGaussPolicyDensity (scalarIntervalSupport ℓ u) (scalarVarMatrix σ) φ))
        (scalarIntervalSupport ℓ u) (B * (u - ℓ) / σ ^ 2) (B ^ 2 * (u - ℓ) ^ 2 / (4 * σ ^ 4)) ∧
      SatisfiesScoreRegularity
        (policyScore
          (truncGaussPolicyDensity (scalarIntervalSupport (-1) 1) (scalarVarMatrix σ) φ))
        (scalarIntervalSupport (-1) 1) (2 / σ ^ 2) (1 / σ ^ 4) :=
  ⟨-1, 1, 2, 1, basisFeatureMap,
    by norm_num, by norm_num, by norm_num, zero_lt_one, le_rfl, norm_basisFeatureMap_le,
    satisfiesScoreRegularity_scalar_truncGauss (by norm_num : (-1 : ℝ) < 1)
      (by norm_num : (2 : ℝ) ≠ 0) basisFeatureMap norm_basisFeatureMap_le,
    satisfiesScoreRegularity_scalar_unitInterval_truncGauss le_rfl
      (by norm_num : (2 : ℝ) ≠ 0) basisFeatureMap norm_basisFeatureMap_le⟩

end TruncatedGaussianWitness

/-! ### 2. Product Cauchy Distinct-Scale Witness -/

section ProductCauchyWitness

private def distinctCauchyScales : Fin 2 → ℝ := ![1, 2]

private lemma distinctCauchyScales_pos (i : Fin 2) : 0 < distinctCauchyScales i := by
  fin_cases i <;> norm_num [distinctCauchyScales]

private lemma distinctCauchyScales_ne : distinctCauchyScales 0 ≠ distinctCauchyScales 1 := by
  norm_num [distinctCauchyScales]

/-- Unconditional non-degenerate witness for Section 3 (Proposition 2) on `Fin 2 × Fin 2` with
distinct positive coordinate scales. -/
theorem exists_productCauchy_score_regularity_witness :
    ∃ (γ : Fin 2 → ℝ) (φ : Fin 2 → EuclideanSpace ℝ (Fin 2)) (B : ℝ),
      (∀ i, 0 < γ i) ∧ γ 0 ≠ γ 1 ∧ 0 < B ∧ (∀ s, ‖φ s‖ ≤ B) ∧
      SatisfiesScoreRegularity (policyScore (productCauchyDensity γ φ)) Set.univ
        (productCauchyRadius B γ) (productCauchyLipschitzConst B γ) :=
  ⟨distinctCauchyScales, basisFeatureMap, 1,
    distinctCauchyScales_pos, distinctCauchyScales_ne, zero_lt_one, norm_basisFeatureMap_le,
    satisfiesScoreRegularity_productCauchy distinctCauchyScales_pos norm_basisFeatureMap_le⟩

end ProductCauchyWitness

/-! ### 3. Boltzmann Rank-Two Score Witness -/

section BoltzmannRankTwoWitness

private noncomputable abbrev uniformFinThreeMeasure : Fin 2 → Measure (Fin 3) :=
  fun _ ↦ (Measure.count : Measure (Fin 3))

private lemma isFiniteMeasure_uniformFinThree (s : Fin 2) :
    IsFiniteMeasure (uniformFinThreeMeasure s) :=
  inferInstance

private lemma measureReal_uniformFinThree_univ (s : Fin 2) :
    (uniformFinThreeMeasure s).real Set.univ = 3 := by
  simp [measureReal_def, Measure.count_univ, ENat.card_eq_coe_fintype_card]

private lemma measureReal_uniformFinThree_univ_pos (s : Fin 2) :
    0 < (uniformFinThreeMeasure s).real Set.univ := by
  rw [measureReal_uniformFinThree_univ]
  norm_num

private def rankTwoBoltzmannFeature : Fin 2 → Fin 3 → Matrix (Fin 2) (Fin 2) ℝ :=
  fun _ a ↦
    if a = 0 then (1 : Matrix (Fin 2) (Fin 2) ℝ)
    else if a = 1 then -(1 : Matrix (Fin 2) (Fin 2) ℝ)
    else 0

private lemma measurable_rankTwoBoltzmannFeature (s : Fin 2) :
    Measurable (rankTwoBoltzmannFeature s) :=
  measurable_of_finite _

private lemma nuclearNorm_rankTwoBoltzmannFeature_le (s : Fin 2) (a : Fin 3) :
    (rankTwoBoltzmannFeature s a).nuclearNorm ≤ 2 := by
  have hone : (1 : Matrix (Fin 2) (Fin 2) ℝ).nuclearNorm = 2 := by
    rw [← Matrix.diagonal_one, Matrix.nuclearNorm_diagonal]
    simp
  fin_cases a
  · simp [rankTwoBoltzmannFeature, hone]
  · simp [rankTwoBoltzmannFeature, Matrix.nuclearNorm_neg, hone]
  · simp [rankTwoBoltzmannFeature]

private lemma boltzmannExpectFeature_rankTwo_zero :
    boltzmannExpectFeature uniformFinThreeMeasure 1 rankTwoBoltzmannFeature 0 0 = 0 := by
  ext i j
  rw [boltzmannExpectFeature_apply, Matrix.zero_apply,
    integral_fintype Integrable.of_finite, Fin.sum_univ_three]
  simp [boltzmannDensity_zero_left, rankTwoBoltzmannFeature, measureReal_def]

private lemma policyScore_rankTwo_zero :
    policyScore (boltzmannDensity uniformFinThreeMeasure 1 rankTwoBoltzmannFeature) 0 0 0 =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [policyScore_boltzmannDensity uniformFinThreeMeasure 0 0 0
    (measureReal_uniformFinThree_univ_pos 0) zero_lt_one
    (measurable_rankTwoBoltzmannFeature 0) (nuclearNorm_rankTwoBoltzmannFeature_le 0),
    boltzmannScoreFormula_def, boltzmannExpectFeature_rankTwo_zero]
  simp [rankTwoBoltzmannFeature]

/-- Unconditional non-degenerate witness for Section 4 (Proposition 3) realizing a full-rank
(`rank = 2`) Boltzmann policy score matrix at `W = 0`. -/
theorem exists_boltzmann_score_regularity_rank_two_witness :
    ∃ (ν : Fin 2 → Measure (Fin 3)) (τ B : ℝ)
      (F : Fin 2 → Fin 3 → Matrix (Fin 2) (Fin 2) ℝ),
      (∀ s, IsFiniteMeasure (ν s)) ∧ (∀ s, 0 < (ν s).real Set.univ) ∧
      0 < τ ∧ 0 < B ∧ (∀ s, Measurable (F s)) ∧
      (∀ s a, (F s a).nuclearNorm ≤ B) ∧
      (∃ W s a, 2 ≤ (policyScore (boltzmannDensity ν τ F) W s a).rank) ∧
      SatisfiesScoreRegularity (policyScore (boltzmannDensity ν τ F)) Set.univ
        (boltzmannRadius B τ) (boltzmannLipschitzConst B τ) :=
  ⟨uniformFinThreeMeasure, 1, 2, rankTwoBoltzmannFeature,
    isFiniteMeasure_uniformFinThree, measureReal_uniformFinThree_univ_pos,
    zero_lt_one, zero_lt_two, measurable_rankTwoBoltzmannFeature,
    nuclearNorm_rankTwoBoltzmannFeature_le,
    ⟨0, 0, 0, by rw [policyScore_rankTwo_zero, Matrix.rank_one, Fintype.card_fin]⟩,
    satisfiesScoreRegularity_boltzmann uniformFinThreeMeasure
      measureReal_uniformFinThree_univ_pos zero_lt_one
      measurable_rankTwoBoltzmannFeature nuclearNorm_rankTwoBoltzmannFeature_le⟩

end BoltzmannRankTwoWitness

/-! ### 4. Finite-Action Softmax Witness -/

section SoftmaxWitness

/-- Unconditional non-degenerate witness for Section 5 (Proposition 4) with `K = 3` actions and
`d = 2` state features. -/
theorem exists_softmax_score_regularity_witness :
    ∃ (τ B : ℝ) (φ : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      0 < τ ∧ 0 < B ∧ (∀ s, ‖φ s‖ ≤ B) ∧
      SatisfiesScoreRegularity (policyScore (softmaxProb (α := Fin 3) τ φ)) Set.univ
        (softmaxRadius B τ) (softmaxLipschitzConst B τ) :=
  ⟨1, 1, basisFeatureMap, zero_lt_one, zero_lt_one, norm_basisFeatureMap_le,
    satisfiesScoreRegularity_softmax (α := Fin 3) zero_lt_one
      basisFeatureMap norm_basisFeatureMap_le⟩

/-- Unconditional non-degenerate witness for the single free binary logit specialization
(Corollary 2) with `τ = 2`, `B = 1`, and `φ = basisFeatureMap`, verifying balanced action
probabilities `1 / 2` at `w = 0`. -/
theorem exists_binaryLogit_score_regularity_witness :
    ∃ (τ B : ℝ) (φ : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      0 < τ ∧ 0 < B ∧ (∀ s, ‖φ s‖ ≤ B) ∧
      binaryLogitPolicy τ φ 0 0 0 = 1 / 2 ∧
      binaryLogitPolicy τ φ 0 0 1 = 1 / 2 ∧
      ((∀ (w : EuclideanSpace ℝ (Fin 2)) (s : Fin 2) (y : Fin 2),
          ‖binaryLogitScore τ φ w s y‖ ≤ B / τ) ∧
        (∀ (w w' : EuclideanSpace ℝ (Fin 2)) (s : Fin 2) (y : Fin 2),
          ‖binaryLogitScore τ φ w s y - binaryLogitScore τ φ w' s y‖ ≤
            (B ^ 2 / (4 * τ ^ 2)) * ‖w - w'‖)) :=
  ⟨2, 1, basisFeatureMap, by norm_num, zero_lt_one, norm_basisFeatureMap_le,
    by simp [binaryLogitPolicy_zero, binaryLogitProb_def]; norm_num,
    by simp [binaryLogitPolicy_one, binaryLogitProb_def]; norm_num,
    binaryLogitScore_regularity (by norm_num : (0 : ℝ) < 2)
      basisFeatureMap norm_basisFeatureMap_le⟩

end SoftmaxWitness

/-! ### 5. Section 6 Four-Policy Comparison Witness -/

section FourPolicyComparisonWitness

private lemma dist_le_diam_twoSquareSupport :
    ∀ x ∈ twoSquareSupport, ∀ y ∈ twoSquareSupport, ‖x - y‖ ≤ Metric.diam twoSquareSupport :=
  fun x hx y hy ↦ by
    rw [← dist_eq_norm]
    exact Metric.dist_le_diam_of_mem isBounded_twoSquareSupport hx hy

/-- Unconditional non-degenerate joint-hypothesis witness instantiating
`four_policy_score_regularity_comparison` across all four policy families in Section 6 (Table 1).
-/
theorem exists_four_policy_comparison_witness :
    ∃ (A_gauss : Set (EuclideanSpace ℝ (Fin 2))) (S : Matrix (Fin 2) (Fin 2) ℝ)
      (φ : Fin 2 → EuclideanSpace ℝ (Fin 2)) (B D : ℝ)
      (γ : Fin 2 → ℝ) (ν : Fin 2 → Measure (Fin 3))
      (τ B_boltz : ℝ) (F : Fin 2 → Fin 3 → Matrix (Fin 2) (Fin 2) ℝ),
      Bornology.IsBounded A_gauss ∧ MeasurableSet A_gauss ∧ 0 < volume A_gauss ∧
      ¬ Convex ℝ A_gauss ∧ S.PosDef ∧ 0 < B ∧ (∀ s, ‖φ s‖ ≤ B) ∧
      0 < D ∧ (∀ x ∈ A_gauss, ∀ y ∈ A_gauss, ‖x - y‖ ≤ D) ∧
      (∀ i, 0 < γ i) ∧ (∀ s, IsFiniteMeasure (ν s)) ∧ (∀ s, 0 < (ν s).real Set.univ) ∧
      0 < τ ∧ 0 < B_boltz ∧ (∀ s, Measurable (F s)) ∧
      (∀ s a, (F s a).nuclearNorm ≤ B_boltz) ∧
      (SatisfiesScoreRegularity (policyScore (truncGaussPolicyDensity A_gauss S φ)) A_gauss
        (truncGaussRadius B D S) (truncGaussLipschitzConst B D S) ∧
      SatisfiesScoreRegularity (policyScore (productCauchyDensity γ φ)) Set.univ
        (productCauchyRadius B γ) (productCauchyLipschitzConst B γ) ∧
      SatisfiesScoreRegularity (policyScore (boltzmannDensity ν τ F)) Set.univ
        (boltzmannRadius B_boltz τ) (boltzmannLipschitzConst B_boltz τ) ∧
      SatisfiesScoreRegularity (policyScore (softmaxProb (α := Fin 3) τ φ)) Set.univ
        (softmaxRadius B τ) (softmaxLipschitzConst B τ)) :=
  ⟨twoSquareSupport, nonDiagPosDefMat, basisFeatureMap, 1, Metric.diam twoSquareSupport,
    distinctCauchyScales, uniformFinThreeMeasure, 1, 2, rankTwoBoltzmannFeature,
    isBounded_twoSquareSupport, measurableSet_twoSquareSupport, volume_twoSquareSupport_pos,
    not_convex_twoSquareSupport, posDef_nonDiagPosDefMat, zero_lt_one, norm_basisFeatureMap_le,
    diam_twoSquareSupport_pos, dist_le_diam_twoSquareSupport, distinctCauchyScales_pos,
    isFiniteMeasure_uniformFinThree, measureReal_uniformFinThree_univ_pos,
    zero_lt_one, zero_lt_two, measurable_rankTwoBoltzmannFeature,
    nuclearNorm_rankTwoBoltzmannFeature_le,
    four_policy_score_regularity_comparison isBounded_twoSquareSupport
      measurableSet_twoSquareSupport volume_twoSquareSupport_pos posDef_nonDiagPosDefMat
      basisFeatureMap norm_basisFeatureMap_le dist_le_diam_twoSquareSupport
      distinctCauchyScales_pos uniformFinThreeMeasure measureReal_uniformFinThree_univ_pos
      zero_lt_one measurable_rankTwoBoltzmannFeature nuclearNorm_rankTwoBoltzmannFeature_le⟩

end FourPolicyComparisonWitness

end Papers.arxiv_2610_15690
