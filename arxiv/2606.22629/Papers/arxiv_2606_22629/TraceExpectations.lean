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

public import Papers.arxiv_2606_22629.RowBlockSecondMoment

/-!
# Four Trace Expectations for Random Row-Block Matrix Products

Formalizes the four trace expectations over two independent pairwise-symmetric random row-selection
subsets `(T₂, T₃)` for `B ω = rowBlockProj V (T₂ ω) * A * rowBlockProj V (T₃ ω) * A` from
Soumyadip Ghosh, Lior Horesh, Vasileios Kalantzis, Yingdong Lu, Tomasz Nowicki, and Shashanka
Ubaru, *Counting Triangles of Graphs via Randomized Trace Estimation with Incomplete Matrix-Vector
Products* (`arXiv:2606.22629v1`, compiled text of
`Triangle_Counting_submission.tex` strictly before
`\end{document}`, Section 3.2.2, lines 584–698):

1. `integral_trace_ABAB_eq`: expectation of `(A * B ω * (A * B ω)).trace`.
2. `integral_trace_AB_sq_eq`: expectation of `((A * B ω).trace) ^ 2`.
3. `integral_trace_ABBtAt_eq`: repaired expectation of `(A * B ω * (B ω)ᵀ * Aᵀ).trace` keeping
   `(Matrix.diagonal (A * Matrix.diagonal (A ^ 2).diag * A).diag * A ^ 2).trace` distinct from
   `(A ^ 2 * Matrix.diagonal (A ^ 4).diag).trace`.
4. `integral_trace_diag_AB_mul_AB_eq`: expectation of
   `(Matrix.diagonal (A * B ω).diag * (A * B ω)).trace`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2606_22629.integral_trace_ABAB_eq`,
  `Papers.arxiv_2606_22629.integral_trace_AB_sq_eq`,
  `Papers.arxiv_2606_22629.integral_trace_ABBtAt_eq`,
  `Papers.arxiv_2606_22629.integral_trace_diag_AB_mul_AB_eq`.

## Source correspondence

Corresponds to `Triangle_Counting_submission.tex`
(`arXiv:2606.22629v1`, Section 3.2.2, `lines 597–698`): Term 1 (`lines 597–618`), Term 2
(`lines 620–644`), Term 3 (`lines 646–659`), and Term 4 (`lines 661–698`).

## Formalization Notes

In `arXiv:2606.22629v1` Section 3.2.2 (`lines 655–658`), Term 3 identifies
$\mathrm{Tr}(\mathrm{Diag}(\mathbf{A} \mathrm{Diag}(\mathbf{A}^2) \mathbf{A}) \mathbf{A}^2)$ with
$\mathrm{Tr}(\mathrm{Diag}(\mathbf{A}^4) \mathbf{A}^2)$; `integral_trace_ABBtAt_eq` proves the
exact formula keeping both traces distinct.
-/

public section

namespace Papers.arxiv_2606_22629

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Matrix

section TraceExpectations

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

private lemma integral_indep_finset_eq {Ω V : Type*} [Finite V] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T₂ T₃ : Ω → Finset V} {p₁ p₂ : ℝ}
    (hT₂ : IsPairwiseSymmSubset μ T₂ p₁ p₂) (hT₃ : IsPairwiseSymmSubset μ T₃ p₁ p₂)
    (hT₂₃ : IndepFun T₂ T₃ μ) (f : Finset V → Finset V → ℝ) {rhs : ℝ}
    (h : ∀ (ν₂ ν₃ : Measure (Finset V)) [IsProbabilityMeasure ν₂] [IsProbabilityMeasure ν₃],
      IsPairwiseSymmSubset ν₂ id p₁ p₂ → IsPairwiseSymmSubset ν₃ id p₁ p₂ →
      ∫ t₂, (∫ t₃, f t₂ t₃ ∂ν₃) ∂ν₂ = rhs) :
    ∫ ω, f (T₂ ω) (T₃ ω) ∂μ = rhs := by
  have h2m : Measurable T₂ := hT₂.measurable
  have h3m : Measurable T₃ := hT₃.measurable
  have h2_prob : IsProbabilityMeasure (μ.map T₂) :=
    ⟨by rw [Measure.map_apply h2m MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have h3_prob : IsProbabilityMeasure (μ.map T₃) :=
    ⟨by rw [Measure.map_apply h3m MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hmap : μ.map (fun ω ↦ (T₂ ω, T₃ ω)) = (μ.map T₂).prod (μ.map T₃) :=
    hT₂₃.map_prod_eq_prod_map_map h2m.aemeasurable h3m.aemeasurable
  let g : Finset V × Finset V → ℝ := fun q ↦ f q.1 q.2
  have hg : AEStronglyMeasurable g (μ.map (fun ω ↦ (T₂ ω, T₃ ω))) :=
    (Measurable.of_discrete (f := g)).aestronglyMeasurable
  change ∫ ω, g (T₂ ω, T₃ ω) ∂μ = rhs
  rw [← integral_map (h2m.prodMk h3m).aemeasurable hg, hmap, integral_prod _ Integrable.of_finite]
  exact h (μ.map T₂) (μ.map T₃) (isPairwiseSymmSubset_map hT₂) (isPairwiseSymmSubset_map hT₃)

private lemma integral_linComb_finset {V : Type*} [Finite V] {ν : Measure (Finset V)}
    [IsFiniteMeasure ν] (a b : ℝ) (f g : Finset V → ℝ) :
    ∫ t, (a * f t + b * g t) ∂ν = a * (∫ t, f t ∂ν) + b * (∫ t, g t ∂ν) := by
  rw [integral_add (Integrable.of_finite.const_mul _) (Integrable.of_finite.const_mul _),
    integral_const_mul, integral_const_mul]

private lemma trace_mul_diagonal_diag_comm {V : Type*} [Fintype V] [DecidableEq V]
    (M N : Matrix V V ℝ) :
    (M * Matrix.diagonal N.diag).trace = (N * Matrix.diagonal M.diag).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma trace_mul_hadamard_triple_eq {V : Type*} [Fintype V] [DecidableEq V]
    {M N : Matrix V V ℝ} (hM : M.IsSymm) (hN : N.IsSymm) :
    (M * (N ⊙ Mᵀ ⊙ N)).trace = ((N ⊙ M) ^ 2).trace := by
  rw [hM.eq, Matrix.trace]; simp_rw [Matrix.diag_apply]; rw [sq (N ⊙ M)]
  simp only [Matrix.mul_apply]; simp_rw [Matrix.hadamard_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hMji : M j i = M i j := by simpa [Matrix.IsSymm] using congr_fun (congr_fun hM i) j
  have hNji : N j i = N i j := by simpa [Matrix.IsSymm] using congr_fun (congr_fun hN i) j
  simp [Matrix.hadamard, hMji, hNji]; ring

private lemma trace_sq_mul_hadamard_sq_eq {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsSymm) :
    (A ^ 2 * (A ⊙ (A ^ 2)ᵀ ⊙ A)).trace = ((A ⊙ (A ^ 2)) ^ 2).trace :=
  trace_mul_hadamard_triple_eq (hA.pow 2) hA

private lemma trace_mul_hadamard_sq_symm_eq {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsSymm) :
    (A * ((A ^ 2) ⊙ Aᵀ ⊙ (A ^ 2))).trace = ((A ⊙ (A ^ 2)) ^ 2).trace := by
  rw [trace_mul_hadamard_triple_eq hA (hA.pow 2), Matrix.hadamard_comm]

private lemma integral_trace_A2_P_A_diag_eq {V : Type*} [Fintype V] [DecidableEq V]
    {ν : Measure (Finset V)} [IsProbabilityMeasure ν] {p₁ p₂ : ℝ}
    (hν : IsPairwiseSymmSubset ν id p₁ p₂) {A : Matrix V V ℝ} (hA : A.IsSymm) :
    ∫ t₂, ((A ^ 2 * Matrix.rowBlockProj V t₂ * A) *
        Matrix.diagonal (A ^ 2 * Matrix.rowBlockProj V t₂ * A).diag).trace ∂ν =
      p₂ * (A ^ 3 * Matrix.diagonal (A ^ 3).diag).trace +
        (p₁ - p₂) * ((A ⊙ (A ^ 2)) ^ 2).trace := by
  simp_rw [show ∀ t₂, ((A ^ 2 * Matrix.rowBlockProj V t₂ * A) *
      Matrix.diagonal (A ^ 2 * Matrix.rowBlockProj V t₂ * A).diag).trace =
      (A ^ 2 * (Matrix.rowBlockProj V t₂ * A *
        Matrix.diagonal (A ^ 2 * Matrix.rowBlockProj V t₂ * A).diag)).trace from
    fun _ ↦ by simp only [Matrix.mul_assoc]]
  rw [integral_trace_rowBlockProj_mul_diagonal_eq hν (A ^ 2) A (A ^ 2) A,
    show A ^ 2 * A = A ^ 3 from by rw [← pow_succ], ← Matrix.mul_assoc,
    show A ^ 2 * A = A ^ 3 from by rw [← pow_succ], trace_sq_mul_hadamard_sq_eq hA]

/-- **First trace expectation**: for symmetric `A` and independent pairwise-symmetric random
subsets `T₂, T₃`, computes `∫ ω, (A * B ω * (A * B ω)).trace ∂μ`. -/
theorem integral_trace_ABAB_eq {V Ω : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A : Matrix V V ℝ} (hA : A.IsSymm) {T₂ T₃ : Ω → Finset V} {p₁ p₂ : ℝ}
    (hT₂ : IsPairwiseSymmSubset μ T₂ p₁ p₂) (hT₃ : IsPairwiseSymmSubset μ T₃ p₁ p₂)
    (hT₂₃ : IndepFun T₂ T₃ μ) :
    ∫ ω, (A * (Matrix.rowBlockProj V (T₂ ω) * A * Matrix.rowBlockProj V (T₃ ω) * A) *
        (A * (Matrix.rowBlockProj V (T₂ ω) * A * Matrix.rowBlockProj V (T₃ ω) * A))).trace ∂μ =
      p₂ ^ 2 * (A ^ 6).trace +
        2 * p₂ * (p₁ - p₂) * (A ^ 3 * Matrix.diagonal (A ^ 3).diag).trace +
        (p₁ - p₂) ^ 2 * ((A ⊙ (A ^ 2)) ^ 2).trace := by
  refine integral_indep_finset_eq hT₂ hT₃ hT₂₃ (fun t₂ t₃ ↦
      (A * (Matrix.rowBlockProj V t₂ * A * Matrix.rowBlockProj V t₃ * A) *
        (A * (Matrix.rowBlockProj V t₂ * A * Matrix.rowBlockProj V t₃ * A))).trace)
    fun ν₂ ν₃ _ _ h2_law h3_law ↦ ?_
  have hinner (t₂ : Finset V) :
      ∫ t₃, (A * (Matrix.rowBlockProj V t₂ * A * Matrix.rowBlockProj V t₃ * A) *
          (A * (Matrix.rowBlockProj V t₂ * A * Matrix.rowBlockProj V t₃ * A))).trace ∂ν₃ =
        p₂ * ((A ^ 2 * Matrix.rowBlockProj V t₂ * A) *
            (A ^ 2 * Matrix.rowBlockProj V t₂ * A)).trace +
          (p₁ - p₂) * ((A ^ 2 * Matrix.rowBlockProj V t₂ * A) *
            Matrix.diagonal (A ^ 2 * Matrix.rowBlockProj V t₂ * A).diag).trace := by
    simp_rw [show ∀ t₃, (A * (Matrix.rowBlockProj V t₂ * A * Matrix.rowBlockProj V t₃ * A) *
        (A * (Matrix.rowBlockProj V t₂ * A * Matrix.rowBlockProj V t₃ * A))).trace =
        ((A ^ 2 * Matrix.rowBlockProj V t₂ * A) * (Matrix.rowBlockProj V t₃ *
          (A ^ 2 * Matrix.rowBlockProj V t₂ * A) * Matrix.rowBlockProj V t₃)).trace from
      fun t₃ ↦ by
        rw [show A * (Matrix.rowBlockProj V t₂ * A * Matrix.rowBlockProj V t₃ * A) *
            (A * (Matrix.rowBlockProj V t₂ * A * Matrix.rowBlockProj V t₃ * A)) =
            (A * Matrix.rowBlockProj V t₂ * A * Matrix.rowBlockProj V t₃ *
              (A ^ 2 * Matrix.rowBlockProj V t₂ * A) * Matrix.rowBlockProj V t₃) * A from by
            simp only [sq, Matrix.mul_assoc], Matrix.trace_mul_comm]
        simp only [sq, Matrix.mul_assoc]]
    exact integral_trace_rowBlockProj_mul_eq h3_law _ _
  simp_rw [hinner]
  rw [integral_linComb_finset]
  have ht1 :
      ∫ t₂, ((A ^ 2 * Matrix.rowBlockProj V t₂ * A) *
          (A ^ 2 * Matrix.rowBlockProj V t₂ * A)).trace ∂ν₂ =
        p₂ * (A ^ 6).trace + (p₁ - p₂) * (A ^ 3 * Matrix.diagonal (A ^ 3).diag).trace := by
    simp_rw [show ∀ t₂, ((A ^ 2 * Matrix.rowBlockProj V t₂ * A) *
        (A ^ 2 * Matrix.rowBlockProj V t₂ * A)).trace =
        (A ^ 3 * (Matrix.rowBlockProj V t₂ * A ^ 3 * Matrix.rowBlockProj V t₂)).trace from
      fun t₂ ↦ by
        rw [show (A ^ 2 * Matrix.rowBlockProj V t₂ * A) * (A ^ 2 * Matrix.rowBlockProj V t₂ * A) =
            (A ^ 2 * Matrix.rowBlockProj V t₂ * A ^ 3 * Matrix.rowBlockProj V t₂) * A from by
            simp only [pow_three, sq, Matrix.mul_assoc], Matrix.trace_mul_comm]
        simp only [pow_three, sq, Matrix.mul_assoc]]
    rw [integral_trace_rowBlockProj_mul_eq h2_law (A ^ 3) (A ^ 3),
      show A ^ 3 * A ^ 3 = A ^ 6 from by rw [← pow_add]]
  rw [ht1, integral_trace_A2_P_A_diag_eq h2_law hA]; ring

/-- **Second trace expectation**: for symmetric `A` and independent pairwise-symmetric random
subsets `T₂, T₃`, computes `∫ ω, ((A * B ω).trace) ^ 2 ∂μ`. -/
theorem integral_trace_AB_sq_eq {V Ω : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A : Matrix V V ℝ} (hA : A.IsSymm) {T₂ T₃ : Ω → Finset V} {p₁ p₂ : ℝ}
    (hT₂ : IsPairwiseSymmSubset μ T₂ p₁ p₂) (hT₃ : IsPairwiseSymmSubset μ T₃ p₁ p₂)
    (hT₂₃ : IndepFun T₂ T₃ μ) :
    ∫ ω, ((A * (Matrix.rowBlockProj V (T₂ ω) * A *
        Matrix.rowBlockProj V (T₃ ω) * A)).trace) ^ 2 ∂μ =
      p₂ ^ 2 * ((A ^ 3).trace) ^ 2 +
        2 * p₂ * (p₁ - p₂) * (A ^ 3 * Matrix.diagonal (A ^ 3).diag).trace +
        (p₁ - p₂) ^ 2 * ((A ⊙ (A ^ 2)) ^ 2).trace := by
  refine integral_indep_finset_eq hT₂ hT₃ hT₂₃ (fun t₂ t₃ ↦
      ((A * (Matrix.rowBlockProj V t₂ * A * Matrix.rowBlockProj V t₃ * A)).trace) ^ 2)
    fun ν₂ ν₃ _ _ h2_law h3_law ↦ ?_
  have hinner (t₂ : Finset V) :
      ∫ t₃, ((A * (Matrix.rowBlockProj V t₂ * A * Matrix.rowBlockProj V t₃ * A)).trace) ^ 2 ∂ν₃ =
        p₂ * ((A ^ 2 * Matrix.rowBlockProj V t₂ * A).trace) ^ 2 +
          (p₁ - p₂) * (Matrix.diagonal (A ^ 2 * Matrix.rowBlockProj V t₂ * A).diag *
            (A ^ 2 * Matrix.rowBlockProj V t₂ * A)).trace := by
    simp_rw [show ∀ t₃, (A * (Matrix.rowBlockProj V t₂ * A * Matrix.rowBlockProj V t₃ * A)).trace =
        (Matrix.rowBlockProj V t₃ * (A ^ 2 * Matrix.rowBlockProj V t₂ * A)).trace from fun t₃ ↦ by
      rw [show A * (Matrix.rowBlockProj V t₂ * A * Matrix.rowBlockProj V t₃ * A) =
          (A * Matrix.rowBlockProj V t₂ * A) * (Matrix.rowBlockProj V t₃ * A) from by
          simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
      simp only [sq, Matrix.mul_assoc]]
    exact integral_sq_trace_rowBlockProj_mul_eq h3_law _
  simp_rw [hinner]
  rw [integral_linComb_finset]
  have ht1 :
      ∫ t₂, ((A ^ 2 * Matrix.rowBlockProj V t₂ * A).trace) ^ 2 ∂ν₂ =
        p₂ * ((A ^ 3).trace) ^ 2 + (p₁ - p₂) * (A ^ 3 * Matrix.diagonal (A ^ 3).diag).trace := by
    simp_rw [show ∀ t₂, (A ^ 2 * Matrix.rowBlockProj V t₂ * A).trace =
        (Matrix.rowBlockProj V t₂ * A ^ 3).trace from fun t₂ ↦ by
      rw [Matrix.mul_assoc, Matrix.trace_mul_comm (A ^ 2) (Matrix.rowBlockProj V t₂ * A),
        Matrix.mul_assoc, show A * A ^ 2 = A ^ 3 from by rw [← pow_succ']]]
    change ∫ t₂, ((Matrix.rowBlockProj V (id t₂) * A ^ 3).trace) ^ 2 ∂ν₂ = _
    rw [integral_sq_trace_rowBlockProj_mul_eq h2_law (A ^ 3),
      Matrix.trace_mul_comm (Matrix.diagonal (A ^ 3).diag) (A ^ 3)]
  simp_rw [Matrix.trace_mul_comm (Matrix.diagonal (A ^ 2 * Matrix.rowBlockProj V _ * A).diag)]
  rw [ht1, integral_trace_A2_P_A_diag_eq h2_law hA]; ring

/-- **Third trace expectation**: for symmetric `A` and independent pairwise-symmetric random
subsets `T₂, T₃`, computes `∫ ω, (A * B ω * (B ω)ᵀ * Aᵀ).trace ∂μ`. -/
theorem integral_trace_ABBtAt_eq {V Ω : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A : Matrix V V ℝ} (hA : A.IsSymm) {T₂ T₃ : Ω → Finset V} {p₁ p₂ : ℝ}
    (hT₂ : IsPairwiseSymmSubset μ T₂ p₁ p₂) (hT₃ : IsPairwiseSymmSubset μ T₃ p₁ p₂)
    (hT₂₃ : IndepFun T₂ T₃ μ) :
    ∫ ω, (A * (Matrix.rowBlockProj V (T₂ ω) * A * Matrix.rowBlockProj V (T₃ ω) * A) *
        (Matrix.rowBlockProj V (T₂ ω) * A * Matrix.rowBlockProj V (T₃ ω) * A)ᵀ * Aᵀ).trace ∂μ =
      p₂ ^ 2 * (A ^ 6).trace +
        2 * p₂ * (p₁ - p₂) * (A ^ 2 * Matrix.diagonal (A ^ 4).diag).trace +
        (p₁ - p₂) ^ 2 *
          (Matrix.diagonal (A * Matrix.diagonal (A ^ 2).diag * A).diag * A ^ 2).trace := by
  refine integral_indep_finset_eq hT₂ hT₃ hT₂₃ (fun t₂ t₃ ↦
      (A * (Matrix.rowBlockProj V t₂ * A * Matrix.rowBlockProj V t₃ * A) *
        (Matrix.rowBlockProj V t₂ * A * Matrix.rowBlockProj V t₃ * A)ᵀ * Aᵀ).trace)
    fun ν₂ ν₃ _ _ h2_law h3_law ↦ ?_
  have hinner (t₂ : Finset V) :
      ∫ t₃, (A * (Matrix.rowBlockProj V t₂ * A * Matrix.rowBlockProj V t₃ * A) *
          (Matrix.rowBlockProj V t₂ * A * Matrix.rowBlockProj V t₃ * A)ᵀ * Aᵀ).trace ∂ν₃ =
        p₂ * (((A * Matrix.rowBlockProj V t₂ * A) * (A * Matrix.rowBlockProj V t₂ * A)) *
            A ^ 2).trace +
          (p₁ - p₂) * (((A * Matrix.rowBlockProj V t₂ * A) *
            (A * Matrix.rowBlockProj V t₂ * A)) * Matrix.diagonal (A ^ 2).diag).trace := by
    simp_rw [show ∀ t₃, (A * (Matrix.rowBlockProj V t₂ * A * Matrix.rowBlockProj V t₃ * A) *
        (Matrix.rowBlockProj V t₂ * A * Matrix.rowBlockProj V t₃ * A)ᵀ * Aᵀ).trace =
        (((A * Matrix.rowBlockProj V t₂ * A) * (A * Matrix.rowBlockProj V t₂ * A)) *
          (Matrix.rowBlockProj V t₃ * A ^ 2 * Matrix.rowBlockProj V t₃)).trace from fun t₃ ↦ by
      rw [show (Matrix.rowBlockProj V t₂ * A * Matrix.rowBlockProj V t₃ * A)ᵀ =
          A * Matrix.rowBlockProj V t₃ * A * Matrix.rowBlockProj V t₂ from by
          simp only [Matrix.transpose_mul, hA.eq, Matrix.transpose_rowBlockProj, Matrix.mul_assoc],
        hA.eq, show A * (Matrix.rowBlockProj V t₂ * A * Matrix.rowBlockProj V t₃ * A) *
          (A * Matrix.rowBlockProj V t₃ * A * Matrix.rowBlockProj V t₂) * A =
          (A * Matrix.rowBlockProj V t₂ * A) *
            (Matrix.rowBlockProj V t₃ * A ^ 2 * Matrix.rowBlockProj V t₃) *
            (A * Matrix.rowBlockProj V t₂ * A) from by simp only [sq, Matrix.mul_assoc]]
      exact Matrix.trace_mul_cycle _ _ _]
    exact integral_trace_rowBlockProj_mul_eq h3_law _ _
  simp_rw [hinner]; rw [integral_linComb_finset]
  have ht1 :
      ∫ t₂, (((A * Matrix.rowBlockProj V t₂ * A) * (A * Matrix.rowBlockProj V t₂ * A)) *
          A ^ 2).trace ∂ν₂ =
        p₂ * (A ^ 6).trace + (p₁ - p₂) * (A ^ 2 * Matrix.diagonal (A ^ 4).diag).trace := by
    simp_rw [show ∀ t₂, (((A * Matrix.rowBlockProj V t₂ * A) * (A * Matrix.rowBlockProj V t₂ * A)) *
        A ^ 2).trace =
        (A ^ 4 * (Matrix.rowBlockProj V t₂ * A ^ 2 * Matrix.rowBlockProj V t₂)).trace from
      fun t₂ ↦ by
        rw [show (A * Matrix.rowBlockProj V t₂ * A) * (A * Matrix.rowBlockProj V t₂ * A) * A ^ 2 =
            A * (Matrix.rowBlockProj V t₂ * A ^ 2 * Matrix.rowBlockProj V t₂) * A ^ 3 from by
            simp only [pow_three, sq, Matrix.mul_assoc], Matrix.trace_mul_cycle,
          show A ^ 3 * A = A ^ 4 from by rw [← pow_succ]]]
    rw [integral_trace_rowBlockProj_mul_eq h2_law (A ^ 4) (A ^ 2),
      show A ^ 4 * A ^ 2 = A ^ 6 from by rw [← pow_add],
      trace_mul_diagonal_diag_comm (A ^ 4) (A ^ 2)]
  have ht2 :
      ∫ t₂, (((A * Matrix.rowBlockProj V t₂ * A) * (A * Matrix.rowBlockProj V t₂ * A)) *
          Matrix.diagonal (A ^ 2).diag).trace ∂ν₂ =
        p₂ * (A ^ 2 * Matrix.diagonal (A ^ 4).diag).trace +
          (p₁ - p₂) *
            (Matrix.diagonal (A * Matrix.diagonal (A ^ 2).diag * A).diag * A ^ 2).trace := by
    simp_rw [show ∀ t₂, (((A * Matrix.rowBlockProj V t₂ * A) * (A * Matrix.rowBlockProj V t₂ * A)) *
        Matrix.diagonal (A ^ 2).diag).trace =
        ((A * Matrix.diagonal (A ^ 2).diag * A) *
          (Matrix.rowBlockProj V t₂ * A ^ 2 * Matrix.rowBlockProj V t₂)).trace from fun t₂ ↦ by
      rw [show (A * Matrix.rowBlockProj V t₂ * A) * (A * Matrix.rowBlockProj V t₂ * A) *
          Matrix.diagonal (A ^ 2).diag =
          A * (Matrix.rowBlockProj V t₂ * A ^ 2 * Matrix.rowBlockProj V t₂) *
            (A * Matrix.diagonal (A ^ 2).diag) from by simp only [sq, Matrix.mul_assoc],
        Matrix.trace_mul_cycle]]
    rw [integral_trace_rowBlockProj_mul_eq h2_law (A * Matrix.diagonal (A ^ 2).diag * A) (A ^ 2),
      show ((A * Matrix.diagonal (A ^ 2).diag * A) * A ^ 2).trace =
          (A ^ 2 * Matrix.diagonal (A ^ 4).diag).trace from by
        rw [show A * Matrix.diagonal (A ^ 2).diag * A * A ^ 2 =
            A * Matrix.diagonal (A ^ 2).diag * A ^ 3 from by
            simp only [pow_three, sq, Matrix.mul_assoc], Matrix.trace_mul_cycle,
          show A ^ 3 * A = A ^ 4 from by rw [← pow_succ], Matrix.trace_mul_comm,
          Matrix.trace_mul_comm (Matrix.diagonal (A ^ 2).diag),
          trace_mul_diagonal_diag_comm (A ^ 4) (A ^ 2)],
      show ((A * Matrix.diagonal (A ^ 2).diag * A) * Matrix.diagonal (A ^ 2).diag).trace =
          (Matrix.diagonal (A * Matrix.diagonal (A ^ 2).diag * A).diag * A ^ 2).trace from by
        rw [trace_mul_diagonal_diag_comm (A * Matrix.diagonal (A ^ 2).diag * A) (A ^ 2),
          Matrix.trace_mul_comm]]
  rw [ht1, ht2]; ring

private lemma integral_trace_AB_hadamard_eq {V : Type*} [Fintype V] [DecidableEq V]
    {ν : Measure (Finset V)} [IsProbabilityMeasure ν] {p₁ p₂ : ℝ}
    (hν : IsPairwiseSymmSubset ν id p₁ p₂) {A : Matrix V V ℝ} (hA : A.IsSymm) :
    ∫ t₂, ((A * Matrix.rowBlockProj V t₂ * A) *
        (A ⊙ (A * Matrix.rowBlockProj V t₂ * A)ᵀ ⊙ A)).trace ∂ν =
      p₂ * ((A ⊙ (A ^ 2)) ^ 2).trace + (p₁ - p₂) * ((A ⊙ A) ^ 3).trace := by
  have hent (t₂ : Finset V) :
      ((A * Matrix.rowBlockProj V t₂ * A) *
          (A ⊙ (A * Matrix.rowBlockProj V t₂ * A)ᵀ ⊙ A)).trace =
        ∑ i : V, ∑ k : V, ∑ j : V, ∑ l : V, (A i k ^ 2 * (A i j * A j k * A i l * A l k)) *
          ({t : Finset V | j ∈ t}.indicator (fun _ ↦ (1 : ℝ)) t₂ *
            {t : Finset V | l ∈ t}.indicator (fun _ ↦ (1 : ℝ)) t₂) := by
    have hsymm : (A * Matrix.rowBlockProj V t₂ * A)ᵀ = A * Matrix.rowBlockProj V t₂ * A := by
      simp only [Matrix.transpose_mul, hA.eq, Matrix.transpose_rowBlockProj, Matrix.mul_assoc]
    have hmat (i k : V) : (A * Matrix.rowBlockProj V t₂ * A) i k =
        ∑ j : V, (A i j * A j k) * {t : Finset V | j ∈ t}.indicator (fun _ ↦ (1 : ℝ)) t₂ := by
      rw [Matrix.mul_assoc, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.rowBlockProj_def, Matrix.diagonal_mul]
      simp only [Set.indicator_apply, Set.mem_ofPred_eq]; ring
    rw [hsymm, Matrix.trace]; simp_rw [Matrix.diag_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.hadamard_apply, Matrix.hadamard_apply]
    have hki_symm : (A * Matrix.rowBlockProj V t₂ * A) k i =
        (A * Matrix.rowBlockProj V t₂ * A) i k := by
      simpa [Matrix.transpose_apply] using (congr_fun (congr_fun hsymm k) i).symm
    have hAki : A k i = A i k := by simpa [Matrix.IsSymm] using congr_fun (congr_fun hA i) k
    rw [hki_symm, hAki, hmat i k, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
  simp_rw [hent]
  rw [integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
  have hsum_int :
      (∑ i : V, ∫ t₂, ∑ k : V, ∑ j : V, ∑ l : V, (A i k ^ 2 * (A i j * A j k * A i l * A l k)) *
          ({t : Finset V | j ∈ t}.indicator (fun _ ↦ (1 : ℝ)) t₂ *
            {t : Finset V | l ∈ t}.indicator (fun _ ↦ (1 : ℝ)) t₂) ∂ν) =
        ∑ i : V, ∑ k : V, ∑ j : V, ∑ l : V,
          (A i k ^ 2 * (A i j * A j k * A i l * A l k)) * (if j = l then p₁ else p₂) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
    exact Finset.sum_congr rfl fun l _ ↦ by
      rw [integral_const_mul]; simpa only [id_eq] using
        congrArg (A i k ^ 2 * (A i j * A j k * A i l * A l k) * ·) (hν.integral_indicator_mul j l)
  rw [hsum_int]
  simp_rw [show ∀ i k : V, (∑ j : V, ∑ l : V, (A i k ^ 2 * (A i j * A j k * A i l * A l k)) *
      (if j = l then p₁ else p₂)) =
      p₂ * (∑ j : V, ∑ l : V, A i k ^ 2 * (A i j * A j k * A i l * A l k)) +
        (p₁ - p₂) * (∑ j : V, A i k ^ 2 * (A i j * A j k * A i j * A j k)) from
    fun i k ↦ sum_ite_split p₁ p₂ (fun j l ↦ A i k ^ 2 * (A i j * A j k * A i l * A l k)),
    Finset.sum_add_distrib]
  simp_rw [← Finset.mul_sum Finset.univ _ p₂, ← Finset.mul_sum Finset.univ _ (p₁ - p₂)]
  have hfirst : (∑ i : V, ∑ k : V, ∑ j : V, ∑ l : V,
      A i k ^ 2 * (A i j * A j k * A i l * A l k)) = ((A ⊙ (A ^ 2)) ^ 2).trace := by
    rw [Matrix.trace]; simp_rw [Matrix.diag_apply]; rw [sq (A ⊙ (A ^ 2))]
    simp only [Matrix.mul_apply]; simp_rw [Matrix.hadamard_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    have hAki : A k i = A i k := by simpa [Matrix.IsSymm] using congr_fun (congr_fun hA i) k
    have hA2ki : (A ^ 2) k i = (A ^ 2) i k := by
      simpa [Matrix.IsSymm] using congr_fun (congr_fun (hA.pow 2) i) k
    rw [hAki, hA2ki, sq A, Matrix.mul_apply]; simp only [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  have hsecond : (∑ i : V, ∑ k : V, ∑ j : V, A i k ^ 2 * (A i j * A j k * A i j * A j k)) =
      ((A ⊙ A) ^ 3).trace := by
    rw [Matrix.trace]; simp_rw [Matrix.diag_apply]; rw [pow_three (A ⊙ A)]
    simp only [Matrix.mul_apply]; simp_rw [Matrix.hadamard_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_; simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hAki : A k i = A i k := by simpa [Matrix.IsSymm] using congr_fun (congr_fun hA i) k
    rw [hAki]; ring
  rw [hfirst, hsecond]

/-- **Fourth trace expectation**: for symmetric `A` and independent pairwise-symmetric random
subsets `T₂, T₃`, computes `∫ ω, (Matrix.diagonal (A * B ω).diag * (A * B ω)).trace ∂μ`. -/
theorem integral_trace_diag_AB_mul_AB_eq {V Ω : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A : Matrix V V ℝ} (hA : A.IsSymm) {T₂ T₃ : Ω → Finset V} {p₁ p₂ : ℝ}
    (hT₂ : IsPairwiseSymmSubset μ T₂ p₁ p₂) (hT₃ : IsPairwiseSymmSubset μ T₃ p₁ p₂)
    (hT₂₃ : IndepFun T₂ T₃ μ) :
    ∫ ω, (Matrix.diagonal
        (A * (Matrix.rowBlockProj V (T₂ ω) * A * Matrix.rowBlockProj V (T₃ ω) * A)).diag *
        (A * (Matrix.rowBlockProj V (T₂ ω) * A * Matrix.rowBlockProj V (T₃ ω) * A))).trace ∂μ =
      p₂ ^ 2 * (A ^ 3 * Matrix.diagonal (A ^ 3).diag).trace +
        2 * p₂ * (p₁ - p₂) * ((A ⊙ (A ^ 2)) ^ 2).trace +
        (p₁ - p₂) ^ 2 * ((A ⊙ A) ^ 3).trace := by
  refine integral_indep_finset_eq hT₂ hT₃ hT₂₃ (fun t₂ t₃ ↦
      (Matrix.diagonal
        (A * (Matrix.rowBlockProj V t₂ * A * Matrix.rowBlockProj V t₃ * A)).diag *
        (A * (Matrix.rowBlockProj V t₂ * A * Matrix.rowBlockProj V t₃ * A))).trace)
    fun ν₂ ν₃ _ _ h2_law h3_law ↦ ?_
  have hinner (t₂ : Finset V) :
      ∫ t₃, (Matrix.diagonal
          (A * (Matrix.rowBlockProj V t₂ * A * Matrix.rowBlockProj V t₃ * A)).diag *
          (A * (Matrix.rowBlockProj V t₂ * A * Matrix.rowBlockProj V t₃ * A))).trace ∂ν₃ =
        p₂ * ((A * Matrix.rowBlockProj V t₂ * A) *
            (A * Matrix.diagonal (A * Matrix.rowBlockProj V t₂ * A ^ 2).diag)).trace +
          (p₁ - p₂) * ((A * Matrix.rowBlockProj V t₂ * A) *
            (A ⊙ (A * Matrix.rowBlockProj V t₂ * A)ᵀ ⊙ A)).trace := by
    simp_rw [show ∀ t₃, (Matrix.diagonal
        (A * (Matrix.rowBlockProj V t₂ * A * Matrix.rowBlockProj V t₃ * A)).diag *
        (A * (Matrix.rowBlockProj V t₂ * A * Matrix.rowBlockProj V t₃ * A))).trace =
        ((A * Matrix.rowBlockProj V t₂ * A) * (Matrix.rowBlockProj V t₃ * A *
          Matrix.diagonal ((A * Matrix.rowBlockProj V t₂ * A) *
            Matrix.rowBlockProj V t₃ * A).diag)).trace from
      fun _ ↦ by rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]]
    rw [integral_trace_rowBlockProj_mul_diagonal_eq h3_law (A * Matrix.rowBlockProj V t₂ * A) A
      (A * Matrix.rowBlockProj V t₂ * A) A,
      show A * Matrix.rowBlockProj V t₂ * A * A = A * Matrix.rowBlockProj V t₂ * A ^ 2 from by
        simp only [sq, Matrix.mul_assoc]]
  simp_rw [hinner]; rw [integral_linComb_finset]
  have ht1 : ∫ t₂, ((A * Matrix.rowBlockProj V t₂ * A) *
        (A * Matrix.diagonal (A * Matrix.rowBlockProj V t₂ * A ^ 2).diag)).trace ∂ν₂ =
      p₂ * (A ^ 3 * Matrix.diagonal (A ^ 3).diag).trace +
        (p₁ - p₂) * ((A ⊙ (A ^ 2)) ^ 2).trace := by
    simp_rw [show ∀ t₂, ((A * Matrix.rowBlockProj V t₂ * A) *
        (A * Matrix.diagonal (A * Matrix.rowBlockProj V t₂ * A ^ 2).diag)).trace =
        (A * (Matrix.rowBlockProj V t₂ * A ^ 2 *
          Matrix.diagonal (A * Matrix.rowBlockProj V t₂ * A ^ 2).diag)).trace from
      fun _ ↦ by simp only [sq, Matrix.mul_assoc]]
    rw [integral_trace_rowBlockProj_mul_diagonal_eq h2_law A (A ^ 2) A (A ^ 2),
      show A * (A ^ 2 * Matrix.diagonal (A * A ^ 2).diag) =
        A ^ 3 * Matrix.diagonal (A ^ 3).diag from by simp only [pow_three, sq, Matrix.mul_assoc],
      trace_mul_hadamard_sq_symm_eq hA]
  rw [ht1, integral_trace_AB_hadamard_eq h2_law hA]; ring

end TraceExpectations

end Papers.arxiv_2606_22629
