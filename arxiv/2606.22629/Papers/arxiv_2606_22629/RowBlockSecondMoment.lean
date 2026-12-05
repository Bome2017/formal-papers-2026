module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soumyadip Ghosh, Lior Horesh, Vasileios
   Kalantzis, Yingdong Lu, Tomasz Nowicki, Shashanka Ubaru, "Counting Triangles of Graphs via
   Randomized Trace Estimation with Incomplete Matrix-Vector Products", arXiv:2606.22629 (v1),
   https://arxiv.org/abs/2606.22629. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_22629/README.md.
-/

public import Papers.arxiv_2606_22629.Estimator

/-!
# General Row-Block Rademacher Second Moment

Formalizes the second-moment identity for row-block projected Rademacher quadratic forms from
Soumyadip Ghosh, Lior Horesh, Vasileios Kalantzis, Yingdong Lu, Tomasz Nowicki, and Shashanka
Ubaru, *Counting Triangles of Graphs via Randomized Trace Estimation with Incomplete Matrix-Vector
Products* (`arXiv:2606.22629v1`, compiled text of
`Triangle_Counting_submission.tex` strictly before
`\end{document}`, Section 3.2.1, lines 555–582):

1. **Row-block trace expectation identities**:
   establishes `isPairwiseSymmSubset_map`, `integral_trace_rowBlockProj_mul_eq`,
   `integral_trace_rowBlockProj_mul_diagonal_eq`, and `integral_sq_trace_rowBlockProj_mul_eq` for
   pairwise-symmetric random subsets.
2. **Row-block Rademacher second moment**:
   proves `integrable_quadForm_rowBlockProj_sq_prod`, `integral_sq_quadForm_rowBlockProj_prod_eval`,
   `integral_sq_quadForm_rowBlockProj_eq`, and `integral_sq_quadForm_rowBlockProj_mul_eq` via
   Fubini factorization and `Matrix.matrixExpectation_rademacher_outer_sandwich`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2606_22629.isPairwiseSymmSubset_map`,
  `Papers.arxiv_2606_22629.integral_trace_rowBlockProj_mul_eq`,
  `Papers.arxiv_2606_22629.integral_trace_rowBlockProj_mul_diagonal_eq`,
  `Papers.arxiv_2606_22629.integral_sq_trace_rowBlockProj_mul_eq`,
  `Papers.arxiv_2606_22629.integrable_quadForm_rowBlockProj_sq_prod`,
  `Papers.arxiv_2606_22629.integral_sq_quadForm_rowBlockProj_prod_eval`,
  `Papers.arxiv_2606_22629.integral_sq_quadForm_rowBlockProj_eq`,
  `Papers.arxiv_2606_22629.integral_sq_quadForm_rowBlockProj_mul_eq`.

## Source correspondence

Corresponds to `Triangle_Counting_submission.tex`
(`arXiv:2606.22629v1`, Section 3.2.1, `lines 555–582`): Lemma 5 (Eq. (2)) and the subsequent
remark (Eq. (3)).
-/

public section

namespace Papers.arxiv_2606_22629

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Matrix

section RowBlockSecondMoment

/-- Pushing a measure `μ` forward along an `IsPairwiseSymmSubset` map `T : Ω → Finset V` yields
an `IsPairwiseSymmSubset` law on `Finset V` with respect to `id`. -/
theorem isPairwiseSymmSubset_map {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {T : Ω → Finset V} {p₁ p₂ : ℝ} (hT : IsPairwiseSymmSubset μ T p₁ p₂) :
    IsPairwiseSymmSubset (μ.map T) id p₁ p₂ := by
  have hm := hT.measurable
  refine ⟨fun i ↦ measurableSet_setOfPred.2 (measurable_finset_mem i), fun i ↦ ?_,
    fun {i j} hij ↦ ?_⟩
  · change (μ.map T).real {t : Finset V | i ∈ t} = p₁
    rw [map_measureReal_apply hm (measurableSet_setOfPred.2 (measurable_finset_mem i))]
    exact hT.prob_mem i
  · change (μ.map T).real ({t : Finset V | i ∈ t} ∩ {t : Finset V | j ∈ t}) = p₂
    rw [map_measureReal_apply hm ((measurableSet_setOfPred.2 (measurable_finset_mem i)).inter
      (measurableSet_setOfPred.2 (measurable_finset_mem j)))]
    exact hT.prob_pair_mem hij

private lemma quadForm_sq_eq_trace_vecMulVec {V : Type*} [Fintype V]
    (M : Matrix V V ℝ) (v : V → ℝ) :
    (quadForm M (fun i (_ : V → ℝ) ↦ v i) v) ^ 2 =
      (M * (Matrix.vecMulVec v v * M * Matrix.vecMulVec v v)).trace := by
  simp only [quadForm_def, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.vecMulVec_apply, sq, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

private lemma integral_trace_mul_eq {Ω V : Type*} [Fintype V] [MeasurableSpace Ω]
    {μ : Measure Ω} (U : Matrix V V ℝ) {B : Ω → Matrix V V ℝ}
    (hB : ∀ i j, Integrable (fun ω ↦ B ω i j) μ) :
    ∫ ω, (U * B ω).trace ∂μ = (U * Matrix.matrixExpectation μ B).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.matrixExpectation_apply]
  rw [integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ (hB j i).const_mul (U i j)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun j _ ↦ (hB j i).const_mul (U i j)]
  exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul (U i j) (fun ω ↦ B ω j i)

/-- Expectation of `(U * (rowBlockProj V t * Z * rowBlockProj V t)).trace` under an
`IsPairwiseSymmSubset` law `ν` on `Finset V`. -/
theorem integral_trace_rowBlockProj_mul_eq {V : Type*} [Fintype V] [DecidableEq V]
    {ν : Measure (Finset V)} [IsProbabilityMeasure ν] {p₁ p₂ : ℝ}
    (hν : IsPairwiseSymmSubset ν id p₁ p₂) (U Z : Matrix V V ℝ) :
    ∫ t, (U * (Matrix.rowBlockProj V t * Z * Matrix.rowBlockProj V t)).trace ∂ν =
      p₂ * (U * Z).trace + (p₁ - p₂) * (U * Matrix.diagonal Z.diag).trace := by
  change ∫ t, (U * (Matrix.rowBlockProj V (id t) * Z * Matrix.rowBlockProj V (id t))).trace ∂ν = _
  rw [integral_trace_mul_eq U fun _ _ ↦ Integrable.of_finite,
    Matrix.matrixExpectation_rowBlockProj_mul hν Z, Matrix.mul_add, Matrix.mul_smul,
    Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul,
    smul_eq_mul]

/-- Expectation of
`(L * (rowBlockProj V t * U * diagonal (Vmat * rowBlockProj V t * W).diag)).trace`
under an `IsPairwiseSymmSubset` law `ν` on `Finset V`. -/
theorem integral_trace_rowBlockProj_mul_diagonal_eq {V : Type*} [Fintype V]
    [DecidableEq V] {ν : Measure (Finset V)} [IsProbabilityMeasure ν] {p₁ p₂ : ℝ}
    (hν : IsPairwiseSymmSubset ν id p₁ p₂) (L U Vmat W : Matrix V V ℝ) :
    ∫ t, (L * (Matrix.rowBlockProj V t * U *
        Matrix.diagonal (Vmat * Matrix.rowBlockProj V t * W).diag)).trace ∂ν =
      p₂ * (L * (U * Matrix.diagonal (Vmat * W).diag)).trace +
        (p₁ - p₂) * (L * (U ⊙ Vmatᵀ ⊙ W)).trace := by
  change ∫ t, (L * (Matrix.rowBlockProj V (id t) * U *
      Matrix.diagonal (Vmat * Matrix.rowBlockProj V (id t) * W).diag)).trace ∂ν = _
  rw [integral_trace_mul_eq L fun _ _ ↦ Integrable.of_finite,
    Matrix.matrixExpectation_rowBlockProj_mul_diagonal hν U Vmat W, Matrix.mul_add,
    Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
    smul_eq_mul, smul_eq_mul]

private lemma sum_ite_split {V : Type*} [Fintype V] [DecidableEq V] (p₁ p₂ : ℝ)
    (f : V → V → ℝ) :
    (∑ i : V, ∑ j : V, f i j * (if i = j then p₁ else p₂)) =
      p₂ * (∑ i : V, ∑ j : V, f i j) + (p₁ - p₂) * (∑ i : V, f i i) := by
  have hrow (i : V) : (∑ j : V, f i j * (if i = j then p₁ else p₂)) =
      p₂ * (∑ j : V, f i j) + (p₁ - p₂) * f i i := by
    rw [show (∑ j : V, f i j * (if i = j then p₁ else p₂)) =
        ∑ j : V, (p₂ * f i j + if j = i then (p₁ - p₂) * f i i else 0) from
        Finset.sum_congr rfl fun j _ ↦ by
          rcases eq_or_ne j i with rfl | hji
          · simp; ring
          · simp [hji, hji.symm]; ring,
      Finset.sum_add_distrib]
    simp [Finset.mul_sum]
  simp_rw [hrow, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Expectation of `((rowBlockProj V (T ω) * C).trace) ^ 2` for an `IsPairwiseSymmSubset`
selection `T`. -/
theorem integral_sq_trace_rowBlockProj_mul_eq {Ω V : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {T : Ω → Finset V} {p₁ p₂ : ℝ}
    (hT : IsPairwiseSymmSubset μ T p₁ p₂) (C : Matrix V V ℝ) :
    ∫ ω, ((Matrix.rowBlockProj V (T ω) * C).trace) ^ 2 ∂μ =
      p₂ * (C.trace) ^ 2 + (p₁ - p₂) * (Matrix.diagonal C.diag * C).trace := by
  have hent (ω : Ω) :
      ((Matrix.rowBlockProj V (T ω) * C).trace) ^ 2 = ∑ i : V, ∑ j : V, (C i i * C j j) *
        ({ω' | i ∈ T ω'}.indicator (fun _ ↦ (1 : ℝ)) ω *
          {ω' | j ∈ T ω'}.indicator (fun _ ↦ (1 : ℝ)) ω) := by
    have htr : (Matrix.rowBlockProj V (T ω) * C).trace =
        ∑ i : V, C i i * {ω' | i ∈ T ω'}.indicator (fun _ ↦ (1 : ℝ)) ω := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.rowBlockProj_def, Matrix.diagonal_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [Set.indicator_apply, mul_comm]
    rw [htr, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hint (i j : V) :
      Integrable (fun ω ↦ (C i i * C j j) *
        ({ω' | i ∈ T ω'}.indicator (fun _ ↦ (1 : ℝ)) ω *
          {ω' | j ∈ T ω'}.indicator (fun _ ↦ (1 : ℝ)) ω)) μ := by
    refine Integrable.of_bound (((hT.measurable_indicator i).mul
        (hT.measurable_indicator j)).const_mul _).aestronglyMeasurable |C i i * C j j|
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_of_le_one_right (abs_nonneg _) ?_
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]; split_ifs <;> norm_num
  simp_rw [hent]
  rw [integral_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ hint i j]
  have hsum :
      (∑ i : V, ∫ ω, ∑ j : V, (C i i * C j j) *
          ({ω' | i ∈ T ω'}.indicator (fun _ ↦ (1 : ℝ)) ω *
            {ω' | j ∈ T ω'}.indicator (fun _ ↦ (1 : ℝ)) ω) ∂μ) =
        ∑ i : V, ∑ j : V, (C i i * C j j) * (if i = j then p₁ else p₂) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun j _ ↦ hint i j]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul, hT.integral_indicator_mul i j]
  rw [hsum, sum_ite_split p₁ p₂ (fun i j ↦ C i i * C j j)]
  have htr_sq : (∑ i : V, ∑ j : V, C i i * C j j) = (C.trace) ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
  have hdiag : (∑ i : V, C i i * C i i) = (Matrix.diagonal C.diag * C).trace := by
    simp [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul]
  rw [htr_sq, hdiag]

private lemma rademacher_pi_ae_one_or_neg_one {V : Type*} [Fintype V] :
    ∀ᵐ v ∂(Measure.pi fun _ : V ↦ TauCeti.Probability.rademacherMeasure),
      ∀ i : V, v i = 1 ∨ v i = -1 :=
  ae_all_iff.mpr fun i ↦
    TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
      (measurePreserving_eval (fun _ : V ↦ TauCeti.Probability.rademacherMeasure) i).map_eq

private lemma rademacher_pi_quadForm_sq_integral {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) :
    ∫ v : V → ℝ, (quadForm M (fun i (_ : V → ℝ) ↦ v i) v) ^ 2
        ∂(Measure.pi fun _ : V ↦ TauCeti.Probability.rademacherMeasure) =
      (M ^ 2).trace + (M.trace) ^ 2 + (M * Mᵀ).trace -
        2 * (Matrix.diagonal M.diag * M).trace := by
  let μx : Measure (V → ℝ) := Measure.pi fun _ : V ↦ TauCeti.Probability.rademacherMeasure
  have hind : iIndepFun (fun i (v : V → ℝ) ↦ v i) μx :=
    iIndepFun_pi (X := fun _ (r : ℝ) ↦ r) fun _ ↦ aemeasurable_id
  have hy : ∀ i : V, HasLaw (fun v : V → ℝ ↦ v i) TauCeti.Probability.rademacherMeasure μx :=
    fun i ↦ ⟨(measurable_pi_apply i).aemeasurable,
      (measurePreserving_eval (fun _ : V ↦ TauCeti.Probability.rademacherMeasure) i).map_eq⟩
  have hint (i j : V) :
      Integrable (fun v : V → ℝ ↦ (Matrix.vecMulVec v v * M * Matrix.vecMulVec v v) i j) μx := by
    have hm : Measurable (fun v : V → ℝ ↦
        (Matrix.vecMulVec v v * M * Matrix.vecMulVec v v) i j) := by
      simp only [Matrix.mul_apply, Matrix.vecMulVec_apply]
      refine Finset.measurable_sum Finset.univ fun l _ ↦
        (Finset.measurable_sum Finset.univ fun k _ ↦
          (((measurable_pi_apply i).mul (measurable_pi_apply k)).mul measurable_const)).mul
          ((measurable_pi_apply l).mul (measurable_pi_apply j))
    refine Integrable.of_bound hm.aestronglyMeasurable (∑ k : V, ∑ l : V, |M k l|)
      (rademacher_pi_ae_one_or_neg_one.mono fun v hv ↦ ?_)
    have habs (r : V) : |v r| = 1 := by rcases hv r with h | h <;> simp [h]
    simp only [Real.norm_eq_abs, Matrix.mul_apply, Matrix.vecMulVec_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ by
      simp [abs_mul, habs])
  rw [show (fun v : V → ℝ ↦ (quadForm M (fun i (_ : V → ℝ) ↦ v i) v) ^ 2) =
      fun v ↦ (M * (Matrix.vecMulVec v v * M * Matrix.vecMulVec v v)).trace from
      funext (quadForm_sq_eq_trace_vecMulVec M),
    integral_trace_mul_eq M hint, Matrix.matrixExpectation_rademacher_outer_sandwich hind hy M]
  simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub,
    Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
  rw [← sq, Matrix.trace_mul_comm M (Matrix.diagonal M.diag)]; ring

private lemma measurable_quadForm_rowBlockProj_sq {V : Type*} [Fintype V] [DecidableEq V]
    (C : Matrix V V ℝ) :
    Measurable (fun p : (V → ℝ) × Finset V ↦
      (quadForm (Matrix.rowBlockProj V p.2 * C) (fun i (_ : V → ℝ) ↦ p.1 i) p.1) ^ 2) := by
  simp only [quadForm_def]
  refine (Finset.measurable_sum Finset.univ fun i _ ↦
    Finset.measurable_sum Finset.univ fun j _ ↦ ?_).pow_const 2
  let g : Finset V → ℝ := fun t ↦ (Matrix.rowBlockProj V t * C) i j
  exact (((Measurable.of_discrete (f := g)).comp measurable_snd).mul
    ((measurable_pi_apply i).comp measurable_fst)).mul
    ((measurable_pi_apply j).comp measurable_fst)

/-- Product-measure integrability of `(quadForm (rowBlockProj V p.2 * C) p.1) ^ 2` under product
Rademacher coordinates and any probability law `ν` on `Finset V`. -/
theorem integrable_quadForm_rowBlockProj_sq_prod {V : Type*} [Fintype V] [DecidableEq V]
    (C : Matrix V V ℝ) (ν : Measure (Finset V)) [IsProbabilityMeasure ν] :
    Integrable (fun p : (V → ℝ) × Finset V ↦
        (quadForm (Matrix.rowBlockProj V p.2 * C) (fun i (_ : V → ℝ) ↦ p.1 i) p.1) ^ 2)
      ((Measure.pi fun _ : V ↦ TauCeti.Probability.rademacherMeasure).prod ν) := by
  have hae : ∀ᵐ p ∂((Measure.pi fun _ : V ↦ TauCeti.Probability.rademacherMeasure).prod ν),
      ∀ i : V, p.1 i = 1 ∨ p.1 i = -1 :=
    Measure.quasiMeasurePreserving_fst.ae rademacher_pi_ae_one_or_neg_one
  refine Integrable.of_bound (measurable_quadForm_rowBlockProj_sq C).aestronglyMeasurable
    ((∑ i : V, ∑ j : V, |C i j|) ^ 2) (hae.mono fun p hv ↦ ?_)
  rcases p with ⟨v, t⟩; dsimp only at hv
  have habs (r : V) : |v r| = 1 := by rcases hv r with h | h <;> (rw [h]; norm_num)
  have hq : |quadForm (Matrix.rowBlockProj V t * C) (fun i (_ : V → ℝ) ↦ v i) v| ≤
      ∑ i : V, ∑ j : V, |C i j| := by
    rw [quadForm_def]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul, abs_mul, habs i, habs j, mul_one]
    simp only [Matrix.rowBlockProj_def, Matrix.diagonal_mul]; split_ifs <;> simp [abs_nonneg]
  rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hq 2

private lemma integral_linComb4_finset {α : Type*} [Finite α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] {ν : Measure α} [IsFiniteMeasure ν] (a b c d : ℝ)
    (f₁ f₂ f₃ f₄ : α → ℝ) :
    ∫ s, (a * f₁ s + b * f₂ s + c * f₃ s - d * f₄ s) ∂ν =
      a * (∫ s, f₁ s ∂ν) + b * (∫ s, f₂ s ∂ν) + c * (∫ s, f₃ s ∂ν) - d * (∫ s, f₄ s ∂ν) := by
  rw [integral_sub (f := fun s ↦ a * f₁ s + b * f₂ s + c * f₃ s)
      Integrable.of_finite Integrable.of_finite,
    integral_add (f := fun s ↦ a * f₁ s + b * f₂ s) Integrable.of_finite Integrable.of_finite,
    integral_add (f := fun s ↦ a * f₁ s) Integrable.of_finite Integrable.of_finite,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]

/-- Product-space expectation of `(quadForm (rowBlockProj V p.2 * C) p.1) ^ 2` under product
Rademacher coordinates and an `IsPairwiseSymmSubset` law `ν` on `Finset V`. -/
theorem integral_sq_quadForm_rowBlockProj_prod_eval {V : Type*} [Fintype V] [DecidableEq V]
    (C : Matrix V V ℝ) {ν : Measure (Finset V)} [IsProbabilityMeasure ν] {p₁ p₂ : ℝ}
    (hν : IsPairwiseSymmSubset ν id p₁ p₂) :
    ∫ p : (V → ℝ) × Finset V,
        (quadForm (Matrix.rowBlockProj V p.2 * C) (fun i (_ : V → ℝ) ↦ p.1 i) p.1) ^ 2
        ∂((Measure.pi fun _ : V ↦ TauCeti.Probability.rademacherMeasure).prod ν) =
      p₂ * (C ^ 2).trace + p₂ * (C.trace) ^ 2 + p₁ * (C * Cᵀ).trace -
        2 * p₂ * (Matrix.diagonal C.diag * C).trace := by
  rw [integral_prod_symm _ (integrable_quadForm_rowBlockProj_sq_prod C ν)]
  simp_rw [rademacher_pi_quadForm_sq_integral]
  have hlin := integral_linComb4_finset (ν := ν) 1 1 1 2
    (fun t ↦ ((Matrix.rowBlockProj V t * C) ^ 2).trace)
    (fun t ↦ ((Matrix.rowBlockProj V t * C).trace) ^ 2)
    (fun t ↦ ((Matrix.rowBlockProj V t * C) * (Matrix.rowBlockProj V t * C)ᵀ).trace)
    (fun t ↦ (Matrix.diagonal (Matrix.rowBlockProj V t * C).diag *
      (Matrix.rowBlockProj V t * C)).trace)
  simp only [one_mul] at hlin
  rw [hlin]
  have h1 : ∫ t : Finset V, ((Matrix.rowBlockProj V t * C) ^ 2).trace ∂ν =
      p₂ * (C ^ 2).trace + (p₁ - p₂) * (Matrix.diagonal C.diag * C).trace := by
    simp_rw [show ∀ t : Finset V, ((Matrix.rowBlockProj V t * C) ^ 2).trace =
        (C * (Matrix.rowBlockProj V t * C * Matrix.rowBlockProj V t)).trace from fun t ↦ by
      rw [sq, Matrix.mul_assoc, Matrix.trace_mul_comm (Matrix.rowBlockProj V t)]
      simp only [Matrix.mul_assoc]]
    rw [integral_trace_rowBlockProj_mul_eq hν C C, ← sq,
      Matrix.trace_mul_comm C (Matrix.diagonal C.diag)]
  have h3 : ∫ t : Finset V, ((Matrix.rowBlockProj V t * C) *
      (Matrix.rowBlockProj V t * C)ᵀ).trace ∂ν = p₁ * (C * Cᵀ).trace := by
    simp_rw [show ∀ t : Finset V,
        ((Matrix.rowBlockProj V t * C) * (Matrix.rowBlockProj V t * C)ᵀ).trace =
          ((1 : Matrix V V ℝ) *
            (Matrix.rowBlockProj V t * (C * Cᵀ) * Matrix.rowBlockProj V t)).trace from fun t ↦ by
      rw [Matrix.one_mul, Matrix.transpose_mul, Matrix.transpose_rowBlockProj]
      simp only [Matrix.mul_assoc]]
    rw [integral_trace_rowBlockProj_mul_eq hν 1 (C * Cᵀ), Matrix.one_mul, Matrix.one_mul,
      Matrix.trace_diagonal]
    change p₂ * (C * Cᵀ).trace + (p₁ - p₂) * (C * Cᵀ).trace = p₁ * (C * Cᵀ).trace; ring
  have h4 : ∫ t : Finset V, (Matrix.diagonal (Matrix.rowBlockProj V t * C).diag *
        (Matrix.rowBlockProj V t * C)).trace ∂ν = p₁ * (Matrix.diagonal C.diag * C).trace := by
    simp_rw [show ∀ t : Finset V,
        (Matrix.diagonal (Matrix.rowBlockProj V t * C).diag *
            (Matrix.rowBlockProj V t * C)).trace =
          ((1 : Matrix V V ℝ) * (Matrix.rowBlockProj V t * C *
            Matrix.diagonal ((1 : Matrix V V ℝ) * Matrix.rowBlockProj V t * C).diag)).trace
      from fun t ↦ by rw [Matrix.one_mul, Matrix.one_mul, Matrix.trace_mul_comm]]
    rw [integral_trace_rowBlockProj_mul_diagonal_eq hν 1 C 1 C, Matrix.one_mul, Matrix.one_mul,
      Matrix.one_mul, show (C ⊙ (1 : Matrix V V ℝ)ᵀ ⊙ C).trace =
        (Matrix.diagonal C.diag * C).trace from by
        simp [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, Matrix.hadamard_apply],
      Matrix.trace_mul_comm C (Matrix.diagonal C.diag)]
    ring
  have h2 := integral_sq_trace_rowBlockProj_mul_eq hν C
  simp only [id_eq] at h2
  rw [h1, h2, h3, h4]; ring

/-- **General row-block Rademacher second moment**:
for any `C : Matrix V V ℝ`, pairwise-symmetric `T`, and Rademacher `x` independent of `T`,
`quadForm (rowBlockProj V (T ω) * C) x ω ^ 2` is integrable with expectation
`p₂ * (C ^ 2).trace + p₂ * (C.trace) ^ 2 + p₁ * (C * Cᵀ).trace -`
`2 * p₂ * (Matrix.diagonal C.diag * C).trace`. -/
theorem integral_sq_quadForm_rowBlockProj_eq {V Ω : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace Ω] {μ : Measure Ω} (C : Matrix V V ℝ) {T : Ω → Finset V} {p₁ p₂ : ℝ}
    (hT : IsPairwiseSymmSubset μ T p₁ p₂) {x : V → Ω → ℝ} (hx_ind : iIndepFun x μ)
    (hx_law : ∀ i, HasLaw (x i) TauCeti.Probability.rademacherMeasure μ)
    (hxT : IndepFun (fun ω i ↦ x i ω) T μ) :
    Integrable (fun ω ↦ (quadForm (Matrix.rowBlockProj V (T ω) * C) x ω) ^ 2) μ ∧
      ∫ ω, (quadForm (Matrix.rowBlockProj V (T ω) * C) x ω) ^ 2 ∂μ =
        p₂ * (C ^ 2).trace + p₂ * (C.trace) ^ 2 + p₁ * (C * Cᵀ).trace -
          2 * p₂ * (Matrix.diagonal C.diag * C).trace := by
  have : IsProbabilityMeasure μ := hx_ind.isProbabilityMeasure
  have hT_meas : Measurable T := hT.measurable
  let vx : Ω → (V → ℝ) := fun ω i ↦ x i ω
  have hvx_meas : AEMeasurable vx μ := aemeasurable_pi_iff.mpr fun i ↦ (hx_law i).aemeasurable
  let ν : Measure (Finset V) := μ.map T
  have hν_prob : IsProbabilityMeasure ν :=
    ⟨by rw [Measure.map_apply hT_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hmap_pair : μ.map (fun ω ↦ (vx ω, T ω)) =
      (Measure.pi fun _ : V ↦ TauCeti.Probability.rademacherMeasure).prod ν := by
    rw [hxT.map_prod_eq_prod_map_map hvx_meas hT_meas.aemeasurable,
      (iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hx_law i).aemeasurable).mp hx_ind]
    congr 2; funext i; exact (hx_law i).map_eq
  let F : (V → ℝ) × Finset V → ℝ := fun p ↦
    (quadForm (Matrix.rowBlockProj V p.2 * C) (fun i (_ : V → ℝ) ↦ p.1 i) p.1) ^ 2
  have hcomp_eq : (fun ω ↦ F (vx ω, T ω)) =
      fun ω ↦ (quadForm (Matrix.rowBlockProj V (T ω) * C) x ω) ^ 2 := by
    funext ω; simp [F, vx, quadForm_def]
  have hint_μ : Integrable (fun ω ↦ (quadForm (Matrix.rowBlockProj V (T ω) * C) x ω) ^ 2) μ := by
    rw [← hcomp_eq]
    exact (show Integrable F (μ.map (fun ω ↦ (vx ω, T ω))) from
      hmap_pair ▸ integrable_quadForm_rowBlockProj_sq_prod C ν).comp_aemeasurable
      (hvx_meas.prodMk hT_meas.aemeasurable)
  refine ⟨hint_μ, ?_⟩
  rw [← hcomp_eq, ← integral_map (hvx_meas.prodMk hT_meas.aemeasurable)
      (measurable_quadForm_rowBlockProj_sq C).aestronglyMeasurable,
    hmap_pair, integral_sq_quadForm_rowBlockProj_prod_eval C (isPairwiseSymmSubset_map hT)]

/-- **Row-block Rademacher second moment for `C = A * B`**:
under pairwise symmetry of `T` and Rademacher `x` independent of `T`,
`∫ ω, (quadForm (Matrix.rowBlockProj V (T ω) * (A * B)) x ω) ^ 2 ∂μ =`
`p₂ * (A * B * (A * B)).trace + p₂ * ((A * B).trace) ^ 2 +`
`p₁ * (A * B * Bᵀ * Aᵀ).trace - 2 * p₂ * (Matrix.diagonal (A * B).diag * (A * B)).trace`. -/
theorem integral_sq_quadForm_rowBlockProj_mul_eq {V Ω : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace Ω] {μ : Measure Ω} (A B : Matrix V V ℝ) {T : Ω → Finset V} {p₁ p₂ : ℝ}
    (hT : IsPairwiseSymmSubset μ T p₁ p₂) {x : V → Ω → ℝ} (hx_ind : iIndepFun x μ)
    (hx_law : ∀ i, HasLaw (x i) TauCeti.Probability.rademacherMeasure μ)
    (hxT : IndepFun (fun ω i ↦ x i ω) T μ) :
    ∫ ω, (quadForm (Matrix.rowBlockProj V (T ω) * (A * B)) x ω) ^ 2 ∂μ =
      p₂ * (A * B * (A * B)).trace + p₂ * ((A * B).trace) ^ 2 + p₁ * (A * B * Bᵀ * Aᵀ).trace -
        2 * p₂ * (Matrix.diagonal (A * B).diag * (A * B)).trace := by
  have h := (integral_sq_quadForm_rowBlockProj_eq (A * B) hT hx_ind hx_law hxT).2
  simpa only [sq, Matrix.transpose_mul, Matrix.mul_assoc] using h

end RowBlockSecondMoment

end Papers.arxiv_2606_22629
