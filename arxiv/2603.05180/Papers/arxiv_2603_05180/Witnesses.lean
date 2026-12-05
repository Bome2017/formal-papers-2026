module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Dimitropoulos, Achilleas
   Michalopoulos, Dimitrios Tsitsigkos, Nikos Mamoulis, "CRISP: Correlation-Resilient Indexing
   via Subspace Partitioning", arXiv:2603.05180, https://arxiv.org/abs/2603.05180. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_05180.ConditionalRecall
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Bernoulli

import Mathlib.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic

/-!
# Non-Degenerate Intended-Domain Witnesses (`arXiv:2603.05180`)

Unconditional joint-hypothesis non-vacuity witnesses instantiating CRISP's preprocessing, CSR
indexing, Algorithm 1 Guaranteed Mode, and Theorem 1 on a
concrete non-degenerate intended-domain configuration (`D = 10`, `N = 4`, `M = 10`, `K = 2`,
`p* = 4/5`, `α = 1/2`, `τ = 5`, non-identity orthogonal rotation `R ≠ I`).

## Main definitions

- `Papers.arxiv_2603_05180.witnessDataset`, `witnessQuery`, `witnessRotation`: Concrete
  4-point dataset in `EuclideanSpace ℝ (Fin 10)` with unique nearest neighbor `0` and
  non-identity orthogonal reflection `R ∈ O(10)`.
- `Papers.arxiv_2603_05180.witnessProductMeasure`: Product Bernoulli(`4/5`) probability measure
  on `Fin 10 → Bool` modeling `M = 10` independent subspace collision trials.
- `Papers.arxiv_2603_05180.witnessAssign`, `witnessCSRIndex`, `witnessActivated`: Concrete
  stochastic cell assignment, CSR index, and duplicate-free activated cell lists.

## Main results

- `Papers.arxiv_2603_05180.witness_isUniqueNearestNeighbor`,
  `witnessRotation_ne_one`: Concrete unique nearest neighbor and non-trivial orthogonal matrix.
- `Papers.arxiv_2603_05180.witness_isotropic_bypasses_rotation`,
  `witness_correlated_triggers_rotation`: Concrete `10 × 10` isotropic vs. correlated empirical
  covariance matrices demonstrating both branches of CRISP's CEV threshold rule (`τ_CEV = 0.85`).
- `Papers.arxiv_2603_05180.witness_conditional_recall_nonvacuous`,
  `witness_crisp_guaranteed_mode_nonvacuous`: Unconditional joint-hypothesis witnesses for
  Theorem 1 and end-to-end rotated CRISP Guaranteed Mode yielding the concrete recall lower
  bound `1 - exp(-9/5)`.
-/

public section

namespace Papers.arxiv_2603_05180

open MeasureTheory ProbabilityTheory

/-! ### Concrete 10-Dimensional Dataset, Unique Nearest Neighbor, and Orthogonal Rotation -/

/-- Concrete 4-point dataset in `EuclideanSpace ℝ (Fin 10)`: point `i` sits at `(i, …, i)`. -/
noncomputable def witnessDataset : Fin 4 → EuclideanSpace ℝ (Fin 10) :=
  fun i ↦ WithLp.toLp 2 (fun _ : Fin 10 ↦ (i.val : ℝ))

/-- Concrete query vector `(1/4, …, 1/4) ∈ ℝ¹⁰`. -/
noncomputable def witnessQuery : EuclideanSpace ℝ (Fin 10) :=
  WithLp.toLp 2 (fun _ : Fin 10 ↦ (1 / 4 : ℝ))

/-- Non-identity orthogonal matrix in `O(10)` negating coordinate `0`, built via
`TauCeti.orthogonalDiagonalReflection`. -/
noncomputable def witnessRotation : Matrix.orthogonalGroup (Fin 10) ℝ :=
  TauCeti.orthogonalDiagonalReflection ℝ (0 : Fin 10)

/-- `witnessRotation` is genuinely distinct from the identity matrix `1`. -/
theorem witnessRotation_ne_one :
    (witnessRotation : Matrix (Fin 10) (Fin 10) ℝ) ≠ 1 := by
  intro h
  have h00 : (witnessRotation : Matrix (Fin 10) (Fin 10) ℝ) 0 0 =
      (1 : Matrix (Fin 10) (Fin 10) ℝ) 0 0 := congrFun (congrFun h 0) 0
  rw [witnessRotation, TauCeti.coe_orthogonalDiagonalReflection] at h00
  norm_num at h00

/-- Point `0` is the unique Euclidean nearest neighbor of `witnessQuery` in `witnessDataset`. -/
theorem witness_isUniqueNearestNeighbor :
    IsUniqueNearestNeighbor witnessDataset witnessQuery 0 := by
  rw [isUniqueNearestNeighbor_iff]
  intro i hi
  have hsq : dist witnessQuery (witnessDataset 0) ^ 2 <
      dist witnessQuery (witnessDataset i) ^ 2 := by
    rw [dist_eq_norm, dist_eq_norm, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hval : (1 : ℝ) ≤ (i.val : ℝ) := by
      have : 1 ≤ i.val := Nat.pos_of_ne_zero (fun h0 ↦ hi (Fin.ext h0))
      exact_mod_cast this
    simp only [witnessQuery, witnessDataset, PiLp.sub_apply, Real.norm_eq_abs, sq_abs,
      Fin.val_zero, Nat.cast_zero, sub_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    nlinarith
  nlinarith [dist_nonneg (x := witnessQuery) (y := witnessDataset 0),
    dist_nonneg (x := witnessQuery) (y := witnessDataset i)]

/-! ### Concrete Isotropic vs. Correlated `10 × 10` Covariance Witnesses -/

/-- Concrete isotropic `10 × 10` covariance matrix `2 • I₁₀` satisfies `CEV = 1/5 < 0.85` and
bypasses orthogonal rotation (`main.tex:323`). -/
theorem witness_isotropic_bypasses_rotation :
    ∃ (hI : ((2 : ℝ) • (1 : Matrix (Fin 10) (Fin 10) ℝ)).PosSemidef),
      cumulativeExplainedVariance hI = 1 / 5 ∧ ¬ shouldRotate hI defaultCevThreshold := by
  have hHerm : ((2 : ℝ) • (1 : Matrix (Fin 10) (Fin 10) ℝ)).IsHermitian := by
    ext a b
    by_cases h : a = b
    · subst h; simp
    · simp [Matrix.one_apply_ne h, Matrix.one_apply_ne (Ne.symm h)]
  have hI : ((2 : ℝ) • (1 : Matrix (Fin 10) (Fin 10) ℝ)).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun v ↦ ?_
    simp only [star_trivial, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct, Pi.smul_apply,
      smul_eq_mul]
    exact Finset.sum_nonneg fun i _ ↦ by nlinarith [sq_nonneg (v i)]
  refine ⟨hI, ?_, not_shouldRotate_isotropic (by norm_num) (by norm_num) hI⟩
  rw [cumulativeExplainedVariance_smul_one (by norm_num) (by norm_num) hI, cevCutoff_eq_div]
  norm_num

/-- Two-point strongly correlated sample in `ℝ¹⁰` whose variance lies entirely along axis `0`. -/
noncomputable def correlatedSample : Fin 2 → EuclideanSpace ℝ (Fin 10) :=
  fun i ↦ WithLp.toLp 2 (fun j : Fin 10 ↦ if j = 0 then (if i = 0 then (1 : ℝ) else -1) else 0)

/-- The empirical covariance matrix of `correlatedSample` is nonzero, has rank `≤ 1 ≤ ⌊0.2 · 10⌋`,
satisfies `CEV = 1`, and triggers CRISP's variance-redistribution rotation (`main.tex:320-321`). -/
theorem witness_correlated_triggers_rotation :
    sampleCovariance correlatedSample ≠ 0 ∧
      cumulativeExplainedVariance (sampleCovariance_posSemidef correlatedSample) = 1 ∧
      shouldRotate (sampleCovariance_posSemidef correlatedSample) defaultCevThreshold := by
  have hmean : ∀ a : Fin 10, sampleMean correlatedSample a = 0 := by
    intro a
    rw [sampleMean_apply, Fin.sum_univ_two]
    by_cases ha : a = 0 <;> simp [correlatedSample, ha]
  have hcov : sampleCovariance correlatedSample =
      Matrix.of fun a b : Fin 10 ↦ if a = 0 ∧ b = 0 then (1 : ℝ) else 0 := by
    ext a b
    rw [sampleCovariance_apply, hmean a, hmean b, Fin.sum_univ_two]
    by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [correlatedSample, ha, hb]
    norm_num
  have hne : sampleCovariance correlatedSample ≠ 0 := by
    intro h0
    have h00 : sampleCovariance correlatedSample 0 0 = 0 := by rw [h0]; rfl
    rw [hcov] at h00
    norm_num at h00
  have hrank : (sampleCovariance correlatedSample).rank ≤ cevCutoff 10 := by
    have hdiag : sampleCovariance correlatedSample =
        Matrix.diagonal (fun a : Fin 10 ↦ if a = 0 then (1 : ℝ) else 0) := by
      rw [hcov]
      ext a b
      by_cases ha : a = 0
      · subst ha
        by_cases hb : b = 0
        · subst hb; simp
        · simp [Matrix.diagonal_apply_ne _ (Ne.symm hb), hb]
      · by_cases hb : b = 0
        · subst hb; simp [ha]
        · by_cases hab : a = b <;> simp [Matrix.diagonal, ha, hb, hab]
    rw [hdiag, Matrix.rank_diagonal, cevCutoff_eq_div]
    have hcard : Fintype.card {a : Fin 10 // (if a = 0 then (1 : ℝ) else 0) ≠ 0} = 1 := by
      have heq : {a : Fin 10 // (if a = 0 then (1 : ℝ) else 0) ≠ 0} ≃ Unit :=
        { toFun := fun _ ↦ ()
          invFun := fun _ ↦ ⟨0, by norm_num⟩
          left_inv := by
            rintro ⟨a, ha⟩
            apply Subtype.ext
            by_contra hne0
            have ha0 : a ≠ 0 := fun h ↦ hne0 h.symm
            simp [ha0] at ha
          right_inv := fun _ ↦ rfl }
      rw [Fintype.card_congr heq, Fintype.card_unit]
    omega
  refine ⟨hne,
    cumulativeExplainedVariance_eq_one_of_rank_le (sampleCovariance_posSemidef correlatedSample)
      hne hrank,
    shouldRotate_of_rank_le (sampleCovariance_posSemidef correlatedSample) hne hrank⟩

/-! ### Concrete Product Bernoulli Space (`M = 10`, `p* = 4/5`, `α = 1/2`) -/

private noncomputable def bernoulliFourFifths : Measure Bool :=
  bernoulliMeasure true false ⟨4 / 5, by constructor <;> norm_num⟩

private instance instIsProbabilityMeasureBernoulliFourFifths :
    IsProbabilityMeasure bernoulliFourFifths := by
  unfold bernoulliFourFifths
  infer_instance

/-- Product probability measure on `Fin 10 → Bool` modeling `M = 10` independent subspace
collision trials each succeeding with probability `p* = 4/5`. -/
noncomputable def witnessProductMeasure : Measure (Fin 10 → Bool) :=
  Measure.pi fun _ : Fin 10 ↦ bernoulliFourFifths

private instance instIsProbabilityMeasureWitnessProductMeasure :
    IsProbabilityMeasure witnessProductMeasure := by
  unfold witnessProductMeasure
  infer_instance

private theorem bernoulliFourFifths_singleton_true :
    bernoulliFourFifths {true} = ENNReal.ofReal (4 / 5 : ℝ) := by
  unfold bernoulliFourFifths
  rw [bernoulliMeasure_apply_of_mem_of_notMem _ (MeasurableSet.singleton true)
    (by simp) (by simp), ENNReal.ofReal]
  congr 1
  ext
  simp [Real.toNNReal_of_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 5)]

private theorem witnessProductMeasure_coord_prob (m : Fin 10) :
    witnessProductMeasure.real {ω : Fin 10 → Bool | ω m = true} = 4 / 5 := by
  have hset :
      {ω : Fin 10 → Bool | ω m = true} =
        Set.pi Set.univ (Function.update (fun _ : Fin 10 ↦ (Set.univ : Set Bool)) m {true}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_univ_pi]
    constructor
    · intro h i
      by_cases hi : i = m
      · subst hi; simp [h]
      · simp [hi]
    · intro h
      simpa using h m
  have hmeas : witnessProductMeasure {ω : Fin 10 → Bool | ω m = true} =
      ENNReal.ofReal (4 / 5 : ℝ) := by
    rw [hset, witnessProductMeasure, Measure.pi_pi]
    have hprod :
        ∏ i : Fin 10,
            bernoulliFourFifths
              (Function.update (fun _ : Fin 10 ↦ (Set.univ : Set Bool)) m {true} i) =
          bernoulliFourFifths {true} := by
      rw [Finset.prod_eq_single m]
      · simp
      · intro i _ him
        rw [Function.update_of_ne him, measure_univ]
      · intro hm
        exact absurd (Finset.mem_univ m) hm
    rw [hprod, bernoulliFourFifths_singleton_true]
  rw [Measure.real, hmeas, ENNReal.toReal_ofReal (by norm_num)]

private theorem witnessProductMeasure_iIndepSet :
    iIndepSet (fun m : Fin 10 ↦ {ω : Fin 10 → Bool | ω m = true}) witnessProductMeasure := by
  have hmeas : ∀ m : Fin 10, MeasurableSet {ω : Fin 10 → Bool | ω m = true} :=
    fun m ↦ MeasurableSet.preimage (MeasurableSet.singleton true) (measurable_pi_apply m)
  rw [iIndepSet_iff_iIndepSets_singleton hmeas, iIndepSets_iff]
  intro s f hf
  have hfi : ∀ i ∈ s, f i = {ω : Fin 10 → Bool | ω i = true} := fun i hi ↦ by
    simpa using hf i hi
  have hinter :
      (⋂ i ∈ s, f i) =
        Set.pi Set.univ (fun i : Fin 10 ↦ if i ∈ s then ({true} : Set Bool) else Set.univ) := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_univ_pi]
    constructor
    · intro h i
      by_cases hi : i ∈ s
      · have h1 := h i hi
        rw [hfi i hi] at h1
        simpa [hi] using h1
      · simp [hi]
    · intro h i hi
      rw [hfi i hi]
      simpa [hi] using h i
  rw [hinter, witnessProductMeasure, Measure.pi_pi]
  have hlhs :
      (∏ i : Fin 10, bernoulliFourFifths (if i ∈ s then ({true} : Set Bool) else Set.univ)) =
        ∏ _i ∈ s, bernoulliFourFifths {true} := by
    rw [← Finset.prod_subset (Finset.subset_univ s)]
    · refine Finset.prod_congr rfl fun _i hi ↦ by simp only [hi, ↓reduceIte]
    · intro _i _ hi
      simp only [hi, ↓reduceIte, measure_univ]
  rw [hlhs]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [hfi i hi]
  have hsingle : witnessProductMeasure {ω : Fin 10 → Bool | ω i = true} =
      bernoulliFourFifths {true} := by
    have hprob := witnessProductMeasure_coord_prob i
    rw [Measure.real] at hprob
    have hfin : witnessProductMeasure {ω : Fin 10 → Bool | ω i = true} ≠ ⊤ := measure_ne_top _ _
    rw [bernoulliFourFifths_singleton_true, ← hprob, ENNReal.ofReal_toReal hfin]
  exact hsingle.symm

/-- Unconditional joint-hypothesis witness for **Theorem 1 (`conditional_recall_lower_bound`)**
on a non-degenerate `M = 10` product Bernoulli(`4/5`) probability space with `α = 1/2`, `τ = 5`,
establishing the concrete numerical bound `1 - exp(-9/5) ≤ P(S_col ≥ 5)`. -/
theorem witness_conditional_recall_nonvacuous :
    1 - Real.exp (-9 / 5) ≤
      witnessProductMeasure.real
        {ω : Fin 10 → Bool | (5 : ℝ) ≤
          stochasticCollisionCount (fun m : Fin 10 ↦ {ω' | ω' m = true}) ω} := by
  have hmeas : ∀ m : Fin 10, MeasurableSet {ω : Fin 10 → Bool | ω m = true} :=
    fun m ↦ MeasurableSet.preimage (MeasurableSet.singleton true) (measurable_pi_apply m)
  have h := conditional_recall_lower_bound (μ := witnessProductMeasure) (M := 10)
    (collide := fun m : Fin 10 ↦ {ω : Fin 10 → Bool | ω m = true})
    (pStar := 4 / 5) (α := 1 / 2) (τ := 5)
    hmeas witnessProductMeasure_iIndepSet witnessProductMeasure_coord_prob
    (by norm_num) (by norm_num)
  have hnum : -(2 * (((10 : ℕ) : ℝ) * (4 / 5) - 5) ^ 2 / ((10 : ℕ) : ℝ)) = -9 / 5 := by norm_num
  rwa [hnum] at h

/-- Concrete stochastic cell assignment for `N = 4` points across `M = 10` subspaces with
`2 × 2` IMI grid cells: nearest neighbor `0` lands in activated cell `0` iff `ω m = true`. -/
def witnessAssign (ω : Fin 10 → Bool) (m : Fin 10) (x : Fin 4) : Fin (2 * 2) :=
  if x = 0 then (if ω m then 0 else 1) else 2

/-- Concrete multi-subspace CSR index built from `witnessAssign`. -/
def witnessCSRIndex (ω : Fin 10 → Bool) : CrispCSRIndex 10 4 2 :=
  buildCrispCSRIndex (witnessAssign ω)

/-- Concrete duplicate-free activated cell list `[0, 3]` per subspace for `witnessQuery`. -/
def witnessActivated (_ω : Fin 10 → Bool) (_m : Fin 10) : List (Fin (2 * 2)) :=
  [0, 3]

/-- Unconditional end-to-end non-vacuity witness for CRISP Guaranteed Mode with CSR indexing
(`M = 10`, `N = 4`, `D = 10`, `K = 2`, non-identity orthogonal rotation `R ≠ 1`, `p* = 4/5`,
`α = 1/2`, `τ = 5`): instantiates `crisp_guaranteed_mode_recall_lower_bound_rotated` cleanly
with zero extra hypotheses. -/
theorem witness_crisp_guaranteed_mode_nonvacuous :
    1 - Real.exp (-9 / 5) ≤
      witnessProductMeasure.real {ω |
        ∃ hC : (candidateSet
            (accumulateScores (witnessCSRIndex ω) .guaranteed 1 (witnessActivated ω)) 5).Nonempty,
          (0 : Fin 4) ∈ candidateSet
              (accumulateScores (witnessCSRIndex ω) .guaranteed 1 (witnessActivated ω)) 5 ∧
            dist witnessQuery (witnessDataset (exactVerifyNearest
              (rotateDataset witnessRotation witnessDataset)
              (rotateVec witnessRotation witnessQuery)
              (candidateSet
                (accumulateScores (witnessCSRIndex ω) .guaranteed 1 (witnessActivated ω)) 5) hC)) =
              dist witnessQuery (witnessDataset 0)} := by
  have hev : ∀ m : Fin 10,
      {ω : Fin 10 → Bool | witnessAssign ω m 0 ∈ witnessActivated ω m} =
        {ω : Fin 10 → Bool | ω m = true} := by
    intro m
    ext ω
    cases h : ω m <;> simp [witnessAssign, witnessActivated, h]
  have hmeas : ∀ m : Fin 10,
      MeasurableSet {ω : Fin 10 → Bool | witnessAssign ω m 0 ∈ witnessActivated ω m} := by
    intro m
    rw [hev m]
    exact MeasurableSet.preimage (MeasurableSet.singleton true) (measurable_pi_apply m)
  have hind : iIndepSet (fun m : Fin 10 ↦ {ω | witnessAssign ω m 0 ∈ witnessActivated ω m})
      witnessProductMeasure := by
    have hfun :
        (fun m : Fin 10 ↦ {ω : Fin 10 → Bool | witnessAssign ω m 0 ∈ witnessActivated ω m}) =
          (fun m : Fin 10 ↦ {ω : Fin 10 → Bool | ω m = true}) := funext hev
    rw [hfun]
    exact witnessProductMeasure_iIndepSet
  have hprob : ∀ m : Fin 10,
      witnessProductMeasure.real
          {ω : Fin 10 → Bool | witnessAssign ω m 0 ∈ witnessActivated ω m} = 4 / 5 := by
    intro m
    rw [hev m]
    exact witnessProductMeasure_coord_prob m
  have hnodup : ∀ (ω : Fin 10 → Bool) (m : Fin 10), (witnessActivated ω m).Nodup := by
    intro _ _
    simp [witnessActivated]
  have h := crisp_guaranteed_mode_recall_lower_bound_rotated
    (μ := witnessProductMeasure) witnessRotation witnessDataset witnessQuery 0
    witness_isUniqueNearestNeighbor.isNearestNeighbor
    witnessAssign witnessCSRIndex (fun ω ↦ buildCrispCSRIndex_represents (witnessAssign ω))
    1 witnessActivated hnodup hmeas hind hprob (α := 1 / 2) (τ := 5) (by norm_num) (by norm_num)
  have hnum : -(2 * (((10 : ℕ) : ℝ) * (4 / 5) - 5) ^ 2 / ((10 : ℕ) : ℝ)) = -9 / 5 := by norm_num
  rwa [hnum] at h

end Papers.arxiv_2603_05180

end
