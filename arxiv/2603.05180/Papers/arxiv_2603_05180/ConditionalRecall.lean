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

public import Papers.arxiv_2603_05180.CSRIndex
public import Papers.arxiv_2603_05180.Preprocessing
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Moments.SubGaussian

/-!
# Theoretical Analysis: Conditional Recall Lower Bound (`arXiv:2603.05180`, Section 5)

Formalization of Section 5 of *CRISP: Correlation-Resilient Indexing via
Subspace Partitioning* (`main.tex`, `arXiv:2603.05180`), centered
on **Theorem 1 (Conditional Recall Lower Bound)** (`\label{theorem:conditionalrecall}`,
`main.tex:524-554`):

## Main results

- `Papers.arxiv_2603_05180.hoeffding_lower_tail_unit`: Hoeffding's lower-tail inequality for
  sums of `M` independent `[0, 1]`-valued random variables (`main.tex:543-545`), derived from
  `Mathlib.Probability.Moments.SubGaussian`.
- `Papers.arxiv_2603_05180.integral_stochasticCollisionCount`,
  `retrieval_failure_prob_le`: Expectation `E[S_col] = M · p*` and exponential failure bound
  `P(S_col < τ) ≤ exp(-2 (M p* - τ)² / M)` (`main.tex:538-553`).
- `Papers.arxiv_2603_05180.conditional_recall_lower_bound`,
  `conditional_recall_lower_bound_exp_form`: **Theorem 1**
  (`main.tex:524-532`, `559`).
- `Papers.arxiv_2603_05180.crisp_guaranteed_mode_recall_lower_bound`,
  `crisp_guaranteed_mode_recall_lower_bound_rotated`: End-to-end Guaranteed Mode exact-retrieval
  probability lower bound connecting CSR indexing, Algorithm 1 (`φ = 0`), orthogonal rotation
  invariance, exact `L²` verification, and Theorem 1.
- `Papers.arxiv_2603_05180.chebyshev_failure_prob_le`, `hoeffding_isLittleO_chebyshev`,
  `hoeffding_eventually_lt_chebyshev`: Chebyshev polynomial baseline and proof that Hoeffding's
  exponential failure bound is asymptotically strictly tighter (`main.tex:186`, `269`, `559`).
- `Papers.arxiv_2603_05180.recall_bound_eq_zero_at_mean`,
  `recall_bound_strictly_fails_above_mean`: Boundary vacuity at `τ = M p*` and sharpness of the
  condition `τ < M p*` (`main.tex:531`, `559`).
-/

public section

namespace Papers.arxiv_2603_05180

open MeasureTheory ProbabilityTheory Filter

/-! ### Hoeffding Lower-Tail Inequality and Collision-Count Moments -/

/-- Hoeffding's lower-tail inequality (`main.tex:543-545`) for a sum of `M > 0` mutually
independent `[0, 1]`-valued random variables on a probability space:
`P(E[S] - S ≥ t) ≤ exp(-2 t² / M)` for all `t ≥ 0`. -/
theorem hoeffding_lower_tail_unit
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {M : ℕ} (hM : 0 < M) {Y : Fin M → Ω → ℝ}
    (h_meas : ∀ m, AEMeasurable (Y m) μ)
    (h_bdd : ∀ m, ∀ᵐ ω ∂μ, Y m ω ∈ Set.Icc (0 : ℝ) 1)
    (h_indep : iIndepFun Y μ)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ (∑ m : Fin M, ∫ ω', Y m ω' ∂μ) - ∑ m : Fin M, Y m ω} ≤
      Real.exp (-(2 * t ^ 2 / (M : ℝ))) := by
  let Z : Fin M → Ω → ℝ := fun m ω ↦ (∫ ω', Y m ω' ∂μ) - Y m ω
  have hZ_subG : ∀ m : Fin M, HasSubgaussianMGF (Z m) ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2) μ := by
    intro m
    have h1 := hasSubgaussianMGF_of_mem_Icc (h_meas m) (h_bdd m)
    have hneg := h1.neg
    have heq : (-(fun ω ↦ Y m ω - ∫ ω', Y m ω' ∂μ)) = Z m := by
      ext ω
      simp [Z]
    rwa [heq] at hneg
  have hZ_indep : iIndepFun Z μ := by
    have hcomp := h_indep.comp (fun m (x : ℝ) ↦ (∫ ω', Y m ω' ∂μ) - x)
      (fun m ↦ measurable_const.sub measurable_id)
    exact hcomp
  have htail := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hZ_indep
    (s := Finset.univ) (c := fun _ : Fin M ↦ (‖(1 : ℝ) - 0‖₊ / 2) ^ 2)
    (fun m _ ↦ hZ_subG m) ht
  have hset :
      {ω | t ≤ (∑ m : Fin M, ∫ ω', Y m ω' ∂μ) - ∑ m : Fin M, Y m ω} =
        {ω | t ≤ ∑ m : Fin M, Z m ω} := by
    ext ω
    simp [Z, Finset.sum_sub_distrib]
  rw [hset]
  refine htail.trans_eq ?_
  congr 1
  have hsum_c :
      (∑ _m : Fin M, (((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : NNReal) : ℝ)) = (M : ℝ) / 4 := by
    simp
    ring
  have hcast :
      ((∑ _m : Fin M, ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : NNReal) : NNReal) : ℝ) = (M : ℝ) / 4 := by
    rw [NNReal.coe_sum]
    exact hsum_c
  rw [hcast]
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hM)
  field_simp [hMne]
  ring

/-- Expected value of `stochasticCollisionCount` across `M` subspaces each having collision
probability `p*`: `E[S_col] = M · p*` (`main.tex:547`). -/
theorem integral_stochasticCollisionCount
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {M : ℕ} {collide : Fin M → Set Ω} {pStar : ℝ}
    (h_meas : ∀ m, MeasurableSet (collide m))
    (h_prob : ∀ m, μ.real (collide m) = pStar) :
    ∫ ω, stochasticCollisionCount collide ω ∂μ = (M : ℝ) * pStar := by
  have hint : ∀ m : Fin M, Integrable ((collide m).indicator (fun _ ↦ (1 : ℝ))) μ :=
    fun m ↦ (integrable_const (1 : ℝ)).indicator (h_meas m)
  have hsum_int : ∀ s : Finset (Fin M),
      Integrable (fun ω ↦ ∑ m ∈ s, (collide m).indicator (fun _ ↦ (1 : ℝ)) ω) μ := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | insert b t hb iht =>
      simpa [Finset.sum_insert hb, Pi.add_def] using (hint b).add iht
  have hsum :
      ∫ ω, stochasticCollisionCount collide ω ∂μ =
        ∑ m : Fin M, ∫ ω, (collide m).indicator (fun _ ↦ (1 : ℝ)) ω ∂μ := by
    have hfun : stochasticCollisionCount collide =
        fun ω ↦ ∑ m ∈ (Finset.univ : Finset (Fin M)),
          (collide m).indicator (fun _ ↦ (1 : ℝ)) ω := by
      ext ω
      exact stochasticCollisionCount_eq_sum collide ω
    rw [hfun]
    clear hfun
    induction (Finset.univ : Finset (Fin M)) using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      simpa [Finset.sum_insert ha, ih] using integral_add (hint a) (hsum_int s)
  rw [hsum]
  have hterm : ∀ m : Fin M,
      ∫ ω, (collide m).indicator (fun _ ↦ (1 : ℝ)) ω ∂μ = pStar := by
    intro m
    rw [integral_indicator_const (1 : ℝ) (h_meas m), smul_eq_mul, mul_one, h_prob m]
  simp [hterm]

/-- Measurability of `stochasticCollisionCount` when all subspace collision events are
measurable. -/
theorem measurable_stochasticCollisionCount
    {Ω : Type*} [MeasurableSpace Ω] {M : ℕ} {collide : Fin M → Set Ω}
    (h_meas : ∀ m, MeasurableSet (collide m)) :
    Measurable (stochasticCollisionCount collide) := by
  have hfun : stochasticCollisionCount collide =
      fun ω ↦ ∑ m : Fin M, (collide m).indicator (fun _ ↦ (1 : ℝ)) ω := by
    ext ω
    exact stochasticCollisionCount_eq_sum collide ω
  rw [hfun]
  exact Finset.measurable_sum Finset.univ fun m _ ↦
    measurable_const.indicator (h_meas m)

/-! ### Theorem 1: Conditional Recall Lower Bound -/

/-- Retrieval failure probability upper bound (`main.tex:538`, `550-553`):
`P(S_col < τ) ≤ P(S_col ≤ τ) ≤ exp(-2 (M p* - τ)² / M)` whenever `τ = α · M < M · p*`. -/
theorem retrieval_failure_prob_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {M : ℕ} {collide : Fin M → Set Ω} {pStar α τ : ℝ}
    (h_meas : ∀ m, MeasurableSet (collide m))
    (h_indep : iIndepSet collide μ)
    (h_prob : ∀ m, μ.real (collide m) = pStar)
    (h_tau : τ = α * (M : ℝ))
    (h_cond : τ < (M : ℝ) * pStar) :
    μ.real {ω | stochasticCollisionCount collide ω < τ} ≤
      Real.exp (-(2 * ((M : ℝ) * pStar - τ) ^ 2 / (M : ℝ))) := by
  have hM : 0 < M := by
    by_contra hM0
    have hMeq : M = 0 := by omega
    subst hMeq
    simp [h_tau] at h_cond
  let Y : Fin M → Ω → ℝ := fun m ↦ (collide m).indicator (fun _ ↦ (1 : ℝ))
  have hY_meas : ∀ m, AEMeasurable (Y m) μ :=
    fun m ↦ (measurable_const.indicator (h_meas m)).aemeasurable
  have hY_bdd : ∀ m, ∀ᵐ ω ∂μ, Y m ω ∈ Set.Icc (0 : ℝ) 1 := by
    intro m
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    by_cases h : ω ∈ collide m <;> simp [Y, h]
  have hY_indep : iIndepFun Y μ := h_indep.iIndepFun_indicator
  have hY_int : ∀ m, ∫ ω', Y m ω' ∂μ = pStar := by
    intro m
    simp [Y, integral_indicator_const (1 : ℝ) (h_meas m), h_prob m]
  have ht : 0 ≤ (M : ℝ) * pStar - τ := sub_nonneg.mpr (le_of_lt h_cond)
  have hhoeff := hoeffding_lower_tail_unit hM hY_meas hY_bdd hY_indep ht
  have hsub :
      {ω | stochasticCollisionCount collide ω < τ} ⊆
        {ω | (M : ℝ) * pStar - τ ≤ (∑ m : Fin M, ∫ ω', Y m ω' ∂μ) - ∑ m : Fin M, Y m ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, hY_int, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hω ⊢
    rw [← stochasticCollisionCount_eq_sum]
    linarith
  exact (measureReal_mono hsub).trans hhoeff

/-- **Theorem 1 (Conditional Recall Lower Bound)** (`\label{theorem:conditionalrecall}`,
`main.tex:524-554`): Let `x*` be the true nearest neighbor of query `q` with independent
single-subspace collision events of probability `p*`, and let `τ = α · M` satisfy `τ < M · p*`.
In Guaranteed Mode (`φ = 0`), the probability that `x*` is retrieved into the candidate set
`C = {x | S_col(q, x) ≥ τ}` satisfies
`P(x* ∈ C) ≥ 1 - exp(-2 (M p* - τ)² / M)`. -/
theorem conditional_recall_lower_bound
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {M : ℕ} {collide : Fin M → Set Ω} {pStar α τ : ℝ}
    (h_meas : ∀ m, MeasurableSet (collide m))
    (h_indep : iIndepSet collide μ)
    (h_prob : ∀ m, μ.real (collide m) = pStar)
    (h_tau : τ = α * (M : ℝ))
    (h_cond : τ < (M : ℝ) * pStar) :
    1 - Real.exp (-(2 * ((M : ℝ) * pStar - τ) ^ 2 / (M : ℝ))) ≤
      μ.real {ω | τ ≤ stochasticCollisionCount collide ω} := by
  have hS_meas : Measurable (stochasticCollisionCount collide) :=
    measurable_stochasticCollisionCount h_meas
  have hA_meas : MeasurableSet {ω | τ ≤ stochasticCollisionCount collide ω} :=
    measurableSet_le measurable_const hS_meas
  have hcompl_eq :
      {ω | τ ≤ stochasticCollisionCount collide ω}ᶜ =
        {ω | stochasticCollisionCount collide ω < τ} := by
    ext ω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
  have hcompl := measureReal_compl hA_meas (μ := μ)
  rw [probReal_univ, hcompl_eq] at hcompl
  have hfail := retrieval_failure_prob_le h_meas h_indep h_prob h_tau h_cond
  linarith

/-- Simplified exponential form of Theorem 1 with `τ = α · M` substituted explicitly
(`main.tex:559`): `P(S_col ≥ α M) ≥ 1 - exp(-2 M (p* - α)²)`. -/
theorem conditional_recall_lower_bound_exp_form
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {M : ℕ} {collide : Fin M → Set Ω} {pStar α : ℝ}
    (h_meas : ∀ m, MeasurableSet (collide m))
    (h_indep : iIndepSet collide μ)
    (h_prob : ∀ m, μ.real (collide m) = pStar)
    (h_cond : α * (M : ℝ) < (M : ℝ) * pStar) :
    1 - Real.exp (-2 * (M : ℝ) * (pStar - α) ^ 2) ≤
      μ.real {ω | α * (M : ℝ) ≤ stochasticCollisionCount collide ω} := by
  have hM : 0 < M := by
    by_contra hM0
    have hMeq : M = 0 := by omega
    subst hMeq
    simp at h_cond
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hM)
  have h := conditional_recall_lower_bound h_meas h_indep h_prob rfl h_cond
  have hexp :
      -(2 * ((M : ℝ) * pStar - α * (M : ℝ)) ^ 2 / (M : ℝ)) =
        -2 * (M : ℝ) * (pStar - α) ^ 2 := by
    field_simp [hMne]
  rwa [hexp] at h

/-! ### End-to-End CRISP Guaranteed Mode Exact-Retrieval Guarantee -/

/-- End-to-end Guaranteed Mode theorem connecting CRISP's CSR index (`Section 4.2`), Algorithm 1
(`alg:dual_query`, `φ = 0`), Stage 3 exact `L²` verification (`Section 4.3`), and Theorem 1
(`\label{theorem:conditionalrecall}`, `main.tex:524-554`): with probability at least
`1 - exp(-2 (M p* - τ)² / M)`, the true nearest neighbor `iStar` enters the CSR-accumulated
candidate set `C` and exact `L²` verification returns a point achieving the exact minimum
Euclidean distance `dist q (X iStar)`. -/
theorem crisp_guaranteed_mode_recall_lower_bound
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {N D M K : ℕ}
    (X : Fin N → EuclideanSpace ℝ (Fin D)) (q : EuclideanSpace ℝ (Fin D)) (iStar : Fin N)
    (hnn : IsNearestNeighbor X q iStar)
    (assign : Ω → Fin M → Fin N → Fin (K * K))
    (idx : Ω → CrispCSRIndex M N K)
    (hrep : ∀ ω, (idx ω).Represents (assign ω))
    (kSize : ℕ)
    (activated : Ω → Fin M → List (Fin (K * K)))
    (hnodup : ∀ ω m, (activated ω m).Nodup)
    {pStar α τ : ℝ}
    (h_meas : ∀ m, MeasurableSet {ω | assign ω m iStar ∈ activated ω m})
    (h_indep : iIndepSet (fun m ↦ {ω | assign ω m iStar ∈ activated ω m}) μ)
    (h_prob : ∀ m, μ.real {ω | assign ω m iStar ∈ activated ω m} = pStar)
    (h_tau : τ = α * (M : ℝ))
    (h_cond : τ < (M : ℝ) * pStar) :
    1 - Real.exp (-(2 * ((M : ℝ) * pStar - τ) ^ 2 / (M : ℝ))) ≤
      μ.real {ω |
        ∃ hC : (candidateSet
            (accumulateScores (idx ω) .guaranteed kSize (activated ω)) τ).Nonempty,
          iStar ∈ candidateSet
              (accumulateScores (idx ω) .guaranteed kSize (activated ω)) τ ∧
            dist q (X (exactVerifyNearest X q
              (candidateSet (accumulateScores (idx ω) .guaranteed kSize (activated ω)) τ) hC)) =
              dist q (X iStar)} := by
  let collide : Fin M → Set Ω := fun m ↦ {ω | assign ω m iStar ∈ activated ω m}
  have hbase := conditional_recall_lower_bound h_meas h_indep h_prob h_tau h_cond
  refine hbase.trans (measureReal_mono ?_)
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have hscore_eq :
      (accumulateScores (idx ω) .guaranteed kSize (activated ω) iStar : ℝ) =
        stochasticCollisionCount collide ω := by
    rw [accumulateScores_guaranteed_eq_collisionCount (hrep ω) kSize (hnodup ω) iStar]
    have hbridge := stochasticCollisionCount_eq_collisionCount
      (fun ω' m ↦ assign ω' m iStar) (fun ω' m ↦ (activated ω' m).toFinset) ω
    have hset_eq :
        (fun m ↦ {ω' | assign ω' m iStar ∈ (activated ω' m).toFinset}) = collide := by
      ext m ω'
      simp [collide]
    rw [hset_eq] at hbridge
    exact hbridge.symm
  have hmem :
      iStar ∈ candidateSet (accumulateScores (idx ω) .guaranteed kSize (activated ω)) τ := by
    rw [mem_candidateSet_iff, hscore_eq]
    exact hω
  exact ⟨⟨iStar, hmem⟩, hmem, guaranteed_exactVerify_of_mem_candidateSet hnn hmem⟩

/-- Rotated-space end-to-end Guaranteed Mode theorem: applying an orthogonal rotation `R ∈ O(D)`
in CRISP's correlation-aware preprocessing preserves exact `L²` distances, so exact verification
on the rotated dataset recovers a true nearest neighbor of the original query with the same
conditional recall lower bound (`main.tex:321`, `524-557`). -/
theorem crisp_guaranteed_mode_recall_lower_bound_rotated
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {N D M K : ℕ} (R : Matrix.orthogonalGroup (Fin D) ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin D)) (q : EuclideanSpace ℝ (Fin D)) (iStar : Fin N)
    (hnn : IsNearestNeighbor X q iStar)
    (assign : Ω → Fin M → Fin N → Fin (K * K))
    (idx : Ω → CrispCSRIndex M N K)
    (hrep : ∀ ω, (idx ω).Represents (assign ω))
    (kSize : ℕ)
    (activated : Ω → Fin M → List (Fin (K * K)))
    (hnodup : ∀ ω m, (activated ω m).Nodup)
    {pStar α τ : ℝ}
    (h_meas : ∀ m, MeasurableSet {ω | assign ω m iStar ∈ activated ω m})
    (h_indep : iIndepSet (fun m ↦ {ω | assign ω m iStar ∈ activated ω m}) μ)
    (h_prob : ∀ m, μ.real {ω | assign ω m iStar ∈ activated ω m} = pStar)
    (h_tau : τ = α * (M : ℝ))
    (h_cond : τ < (M : ℝ) * pStar) :
    1 - Real.exp (-(2 * ((M : ℝ) * pStar - τ) ^ 2 / (M : ℝ))) ≤
      μ.real {ω |
        ∃ hC : (candidateSet
            (accumulateScores (idx ω) .guaranteed kSize (activated ω)) τ).Nonempty,
          iStar ∈ candidateSet
              (accumulateScores (idx ω) .guaranteed kSize (activated ω)) τ ∧
            dist q (X (exactVerifyNearest (rotateDataset R X) (rotateVec R q)
              (candidateSet (accumulateScores (idx ω) .guaranteed kSize (activated ω)) τ) hC)) =
              dist q (X iStar)} := by
  have hnn' : IsNearestNeighbor (rotateDataset R X) (rotateVec R q) iStar :=
    (isNearestNeighbor_rotateDataset_iff R X q iStar).mpr hnn
  have hrot := crisp_guaranteed_mode_recall_lower_bound
    (rotateDataset R X) (rotateVec R q) iStar hnn'
    assign idx hrep kSize activated hnodup h_meas h_indep h_prob h_tau h_cond
  refine hrot.trans (measureReal_mono ?_)
  intro ω ⟨hC, hmem, hdist⟩
  refine ⟨hC, hmem, ?_⟩
  simpa only [rotateDataset_apply, dist_rotateVec] using hdist

/-! ### Chebyshev Polynomial Baseline and Asymptotic Dominance (`main.tex:186`, `269`, `559`) -/

private theorem memLp_indicator_one
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {E : Set Ω} (hE : MeasurableSet E) :
    MemLp (E.indicator (fun _ ↦ (1 : ℝ))) 2 μ := by
  refine MemLp.of_bound (measurable_const.indicator hE).aestronglyMeasurable 1 ?_
  refine Filter.Eventually.of_forall fun ω ↦ ?_
  by_cases h : ω ∈ E <;> simp [Set.indicator, h]

private theorem variance_indicator_one
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {E : Set Ω} (hE : MeasurableSet E) :
    variance (E.indicator (fun _ ↦ (1 : ℝ))) μ = μ.real E * (1 - μ.real E) := by
  rw [variance_eq_sub (memLp_indicator_one hE)]
  have hsq : (E.indicator (fun _ ↦ (1 : ℝ))) ^ 2 = E.indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω
    by_cases h : ω ∈ E <;> simp [Set.indicator, h]
  rw [hsq, integral_indicator_const (1 : ℝ) hE, smul_eq_mul, mul_one]
  ring

/-- Variance of `stochasticCollisionCount` under independent subspace collisions:
`Var[S_col] = M · p* (1 - p*)`. -/
theorem variance_stochasticCollisionCount
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {M : ℕ} {collide : Fin M → Set Ω} {pStar : ℝ}
    (h_meas : ∀ m, MeasurableSet (collide m))
    (h_indep : iIndepSet collide μ)
    (h_prob : ∀ m, μ.real (collide m) = pStar) :
    variance (stochasticCollisionCount collide) μ = (M : ℝ) * (pStar * (1 - pStar)) := by
  let Y : Fin M → Ω → ℝ := fun m ↦ (collide m).indicator (fun _ ↦ (1 : ℝ))
  have hY_mem : ∀ m, MemLp (Y m) 2 μ := fun m ↦ memLp_indicator_one (h_meas m)
  have hfun : stochasticCollisionCount collide = fun ω ↦ ∑ m : Fin M, Y m ω := by
    ext ω
    exact stochasticCollisionCount_eq_sum collide ω
  rw [hfun, variance_fun_sum hY_mem]
  have hY_indep : iIndepFun Y μ := h_indep.iIndepFun_indicator
  have hcov : ∀ i j : Fin M,
      covariance (Y i) (Y j) μ = if i = j then pStar * (1 - pStar) else 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      rw [covariance_self (hY_mem i).aestronglyMeasurable.aemeasurable,
        variance_indicator_one (h_meas i), h_prob i]
    · simp only [hij, ↓reduceIte]
      exact (hY_indep.indepFun hij).covariance_eq_zero (hY_mem i) (hY_mem j)
  simp [hcov]

/-- Chebyshev polynomial failure-probability bound (`main.tex:186`, `269`, `559`) for independent
subspace collisions: `P(S_col < τ) ≤ p* (1 - p*) / (M (p* - α)²)` whenever `τ = α · M < M · p*`. -/
theorem chebyshev_failure_prob_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {M : ℕ} {collide : Fin M → Set Ω} {pStar α τ : ℝ}
    (h_meas : ∀ m, MeasurableSet (collide m))
    (h_indep : iIndepSet collide μ)
    (h_prob : ∀ m, μ.real (collide m) = pStar)
    (h_tau : τ = α * (M : ℝ))
    (h_cond : τ < (M : ℝ) * pStar) :
    μ.real {ω | stochasticCollisionCount collide ω < τ} ≤
      pStar * (1 - pStar) / ((M : ℝ) * (pStar - α) ^ 2) := by
  have hM : 0 < M := by
    by_contra hM0
    have hMeq : M = 0 := by omega
    subst hMeq
    simp [h_tau] at h_cond
  have hS_memLp : MemLp (stochasticCollisionCount collide) 2 μ := by
    refine MemLp.of_bound (measurable_stochasticCollisionCount h_meas).aestronglyMeasurable
      (M : ℝ) (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (stochasticCollisionCount_nonneg collide ω)]
    exact stochasticCollisionCount_le collide ω
  have hmean := integral_stochasticCollisionCount h_meas h_prob
  have hvar := variance_stochasticCollisionCount h_meas h_indep h_prob
  have hc : 0 < (M : ℝ) * pStar - τ := sub_pos.mpr h_cond
  have hcheb := meas_ge_le_variance_div_sq hS_memLp hc
  have hsub :
      {ω | stochasticCollisionCount collide ω < τ} ⊆
        {ω | (M : ℝ) * pStar - τ ≤
          |stochasticCollisionCount collide ω - ∫ ω', stochasticCollisionCount collide ω' ∂μ|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [hmean, abs_of_neg (by linarith)]
    linarith
  have hle_enn :
      μ {ω | stochasticCollisionCount collide ω < τ} ≤
        ENNReal.ofReal
          (variance (stochasticCollisionCount collide) μ / ((M : ℝ) * pStar - τ) ^ 2) :=
    (measure_mono hsub).trans hcheb
  have hreal :
      μ.real {ω | stochasticCollisionCount collide ω < τ} ≤
        variance (stochasticCollisionCount collide) μ / ((M : ℝ) * pStar - τ) ^ 2 := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn
    rwa [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))] at h1
  refine hreal.trans_eq ?_
  rw [hvar, h_tau]
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hM)
  have hdiff_ne : pStar - α ≠ 0 := by
    intro h0
    have heq : pStar = α := sub_eq_zero.mp h0
    rw [heq, h_tau] at h_cond
    linarith
  field_simp [hMne, hdiff_ne]

/-- Hoeffding's exponential failure bound `exp(-2 M (p* - α)²)` is asymptotically strictly smaller
(`o(...)`) than Chebyshev's polynomial bound `p* (1 - p*) / (M (p* - α)²)` as the number of
subspaces `M → ∞` (`main.tex:186`, `559`). -/
theorem hoeffding_isLittleO_chebyshev {pStar α : ℝ}
    (hp0 : 0 < pStar) (hp1 : pStar < 1) (hα : α < pStar) :
    (fun M : ℕ ↦ Real.exp (-2 * (M : ℝ) * (pStar - α) ^ 2)) =o[atTop]
      (fun M : ℕ ↦ pStar * (1 - pStar) / ((M : ℝ) * (pStar - α) ^ 2)) := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have hd : 0 < (pStar - α) ^ 2 := sq_pos_of_pos (sub_pos.mpr hα)
  have hv : 0 < pStar * (1 - pStar) := mul_pos hp0 (sub_pos.mpr hp1)
  let c : ℝ := 2 * (pStar - α) ^ 2
  have hc : 0 < c := by positivity
  -- Choose M large enough that `2 / (c^2 * M) ≤ ε * (pStar * (1 - pStar)) / (pStar - α)^2`.
  let threshold : ℝ := 2 * (pStar - α) ^ 2 / (ε * c ^ 2 * (pStar * (1 - pStar)))
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt threshold
  rw [Filter.eventually_atTop]
  refine ⟨max N₀ 1, fun M hM ↦ ?_⟩
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_trans (le_max_right N₀ 1) hM
  have hMpos : (0 : ℝ) < (M : ℝ) := by linarith
  have hMgt : threshold < (M : ℝ) :=
    lt_of_lt_of_le hN₀ (by exact_mod_cast le_trans (le_max_left N₀ 1) hM)
  have hx_nonneg : 0 ≤ c * (M : ℝ) := mul_nonneg (le_of_lt hc) (le_of_lt hMpos)
  have hexp_ge : (c * (M : ℝ)) ^ 2 / 2 ≤ Real.exp (c * (M : ℝ)) := by
    have hsum := Real.sum_le_exp_of_nonneg hx_nonneg 3
    simp [Finset.sum_range_succ, Nat.factorial] at hsum
    linarith
  have hexp_le : Real.exp (-2 * (M : ℝ) * (pStar - α) ^ 2) ≤ 2 / ((c * (M : ℝ)) ^ 2) := by
    have heq : -2 * (M : ℝ) * (pStar - α) ^ 2 = -(c * (M : ℝ)) := by
      simp only [c]; ring
    rw [heq, Real.exp_neg]
    have hpos_lhs : 0 < (c * (M : ℝ)) ^ 2 / 2 := by positivity
    calc
      (Real.exp (c * (M : ℝ)))⁻¹ ≤ ((c * (M : ℝ)) ^ 2 / 2)⁻¹ :=
        inv_anti₀ hpos_lhs hexp_ge
      _ = 2 / ((c * (M : ℝ)) ^ 2) := by field_simp
  rw [Real.norm_of_nonneg (Real.exp_nonneg _),
    Real.norm_of_nonneg (div_nonneg (le_of_lt hv) (mul_nonneg (le_of_lt hMpos) (le_of_lt hd)))]
  refine hexp_le.trans ?_
  have hden_pos : 0 < ε * c ^ 2 * (pStar * (1 - pStar)) := by positivity
  have hmul : 2 * (pStar - α) ^ 2 < (M : ℝ) * (ε * c ^ 2 * (pStar * (1 - pStar))) := by
    rwa [div_lt_iff₀ hden_pos] at hMgt
  rw [mul_div_assoc', le_div_iff₀ (mul_pos hMpos hd), div_mul_eq_mul_div,
    div_le_iff₀ (by positivity)]
  have hkey : 2 * ((M : ℝ) * (pStar - α) ^ 2) ≤
      ε * (pStar * (1 - pStar)) * (c * (M : ℝ)) ^ 2 := by
    have : 2 * (pStar - α) ^ 2 * (M : ℝ) ≤
        (M : ℝ) * (ε * c ^ 2 * (pStar * (1 - pStar))) * (M : ℝ) :=
      mul_le_mul_of_nonneg_right (le_of_lt hmul) (le_of_lt hMpos)
    linarith
  linarith

/-- For all sufficiently large numbers of subspaces `M`, Hoeffding's exponential failure bound is
strictly tighter than Chebyshev's polynomial bound (`main.tex:186`, `559`). -/
theorem hoeffding_eventually_lt_chebyshev {pStar α : ℝ}
    (hp0 : 0 < pStar) (hp1 : pStar < 1) (hα : α < pStar) :
    ∀ᶠ M : ℕ in atTop,
      Real.exp (-2 * (M : ℝ) * (pStar - α) ^ 2) <
        pStar * (1 - pStar) / ((M : ℝ) * (pStar - α) ^ 2) := by
  have hlo := (Asymptotics.isLittleO_iff.mp (hoeffding_isLittleO_chebyshev hp0 hp1 hα))
    (c := 1 / 2) (by norm_num)
  filter_upwards [hlo, Filter.eventually_ge_atTop 1] with M hM hM1
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hd : 0 < (pStar - α) ^ 2 := sq_pos_of_pos (sub_pos.mpr hα)
  have hv : 0 < pStar * (1 - pStar) := mul_pos hp0 (sub_pos.mpr hp1)
  have hcheb_pos : 0 < pStar * (1 - pStar) / ((M : ℝ) * (pStar - α) ^ 2) :=
    div_pos hv (mul_pos hMpos hd)
  rw [Real.norm_of_nonneg (Real.exp_nonneg _),
    Real.norm_of_nonneg (le_of_lt hcheb_pos)] at hM
  linarith

/-! ### Boundary Vacuity and Sharpness of the Condition `τ < M · p*` (`main.tex:531`, `559`) -/

/-- At the boundary `τ = M · p*`, the recall lower bound evaluates to `0` (vacuous,
`main.tex:559`). -/
theorem recall_bound_eq_zero_at_mean (M : ℕ) (pStar : ℝ) :
    1 - Real.exp (-(2 * ((M : ℝ) * pStar - (M : ℝ) * pStar) ^ 2 / (M : ℝ))) = 0 := by
  simp

/-- Sharpness of the condition `τ < M · p*` (`main.tex:531`, `559`): when `τ > M · p*`, the
formula `1 - exp(-2 (M p* - τ)² / M)` strictly exceeds the true retrieval probability on a
valid independent probability space (`M = 1`, `p* = 0`, `α = 1`, `τ = 1`). -/
theorem recall_bound_strictly_fails_above_mean :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (M : ℕ) (collide : Fin M → Set Ω) (pStar α τ : ℝ),
      (∀ m, MeasurableSet (collide m)) ∧
      iIndepSet collide μ ∧
      (∀ m, μ.real (collide m) = pStar) ∧
      τ = α * (M : ℝ) ∧
      (M : ℝ) * pStar < τ ∧
      μ.real {ω | τ ≤ stochasticCollisionCount collide ω} <
        1 - Real.exp (-(2 * ((M : ℝ) * pStar - τ) ^ 2 / (M : ℝ))) := by
  refine ⟨Unit, inferInstance, Measure.dirac (), inferInstance, 1, fun _ ↦ ∅, 0, 1, 1, ?_⟩
  refine ⟨fun _ ↦ MeasurableSet.empty, ?_, ?_, by norm_num, by norm_num, ?_⟩
  · rw [iIndepSet_iff_iIndepSets_singleton (fun _ ↦ MeasurableSet.empty)]
    rw [iIndepSets_iff]
    intro s f hf
    by_cases hs : s.Nonempty
    · obtain ⟨m, hm⟩ := hs
      have hfm : f m = ∅ := by simpa using hf m hm
      have hinter : (⋂ i ∈ s, f i) = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
          have hxm : x ∈ f m := Set.mem_iInter₂.mp hx m hm
          rw [hfm] at hxm
          exact hxm
      have hprod : (∏ i ∈ s, Measure.dirac () (f i)) = 0 :=
        Finset.prod_eq_zero hm (by simp [hfm])
      rw [hinter, hprod, measure_empty]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
      simp
  · intro _
    simp
  · have hzero :
        {ω : Unit | (1 : ℝ) ≤ stochasticCollisionCount (fun _ : Fin 1 ↦ (∅ : Set Unit)) ω} =
          ∅ := by
      ext ω
      simp [stochasticCollisionCount_eq_sum]
    rw [hzero]
    simp only [measureReal_empty, Nat.cast_one, mul_zero, zero_sub, neg_sq, one_pow, mul_one,
      div_one]
    have hlt : Real.exp (-2 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith

end Papers.arxiv_2603_05180

end
