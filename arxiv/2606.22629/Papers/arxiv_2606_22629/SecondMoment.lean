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

public import Papers.arxiv_2606_22629.EstimatorSpace
public import Papers.arxiv_2606_22629.TraceExpectations

/-!
# Second Moment, Variance, and Scaling of the Partial-Trace Triangle Estimator

Formalizes the repaired second-moment and variance identities, asymptotic $O(p_1^3)$ / $O(p_1^{-3})$
scaling bounds, and concrete $K_3$ rational witnesses for the asynchronous partial-trace estimator
from Soumyadip Ghosh, Lior Horesh, Vasileios Kalantzis, Yingdong Lu, Tomasz Nowicki, and Shashanka
Ubaru, *Counting Triangles of Graphs via Randomized Trace Estimation with Incomplete Matrix-Vector
Products* (`arXiv:2606.22629v1`, compiled text of
`Triangle_Counting_submission.tex` strictly before
`\end{document}`, Section 3.2.2, lines 699–708):

1. **Repaired second-moment and variance identities**:
   defines `unscaledSecondMomentFormula`, proves `integrable_sq_partialTraceSample` and
   `integral_sq_partialTraceSample_eq`, and establishes the exact second moment and variance of
   `partialTraceEstByProb` and `partialTraceEst` (`variance_partialTraceEstByProb_eq`,
   `integral_sq_partialTraceEstByProb_eq`,
   `integral_sq_sub_trace_partialTraceEstByProb_eq_variance`,
   `integral_sq_partialTraceEst_eq`, `variance_partialTraceEst_eq`).
2. **Asymptotic $O(p_1^3)$ / $O(p_1^{-3})$ scaling**:
   defines `secondMomentScaleConst`, proves `unscaledSecondMomentFormula_le_of_pair_le_sq`,
   `variance_partialTraceEstByProb_le_of_pair_le_sq`, and `pair_le_sq_uniformBoolSubsetMeasure`.
3. **Concrete $K_3$ second-moment and variance witness**:
   verifies `142 / 9` (`unscaledSecondMomentFormula`), `5751 / 32` and `4599 / 32` (`n = 1`), and
   `6903 / 64` and `4599 / 64` (`n = 2`) on `⊤ : SimpleGraph (Fin 3)` under
   `uniformBoolSubsetMeasure (Fin 3) 2`, together with the trace discrepancy witness (`24 ≠ 36`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2606_22629.unscaledSecondMomentFormula`,
  `Papers.arxiv_2606_22629.unscaledSecondMomentFormula_def`,
  `Papers.arxiv_2606_22629.unscaledSecondMomentFormula_zero_matrix`,
  `Papers.arxiv_2606_22629.integrable_sq_partialTraceSample`,
  `Papers.arxiv_2606_22629.integral_sq_partialTraceSample_eq`,
  `Papers.arxiv_2606_22629.variance_partialTraceEstByProb_eq`,
  `Papers.arxiv_2606_22629.integral_sq_partialTraceEstByProb_eq`,
  `Papers.arxiv_2606_22629.integral_sq_sub_trace_partialTraceEstByProb_eq_variance`,
  `Papers.arxiv_2606_22629.integral_sq_partialTraceEst_eq`,
  `Papers.arxiv_2606_22629.variance_partialTraceEst_eq`.
- `Papers.arxiv_2606_22629.secondMomentScaleConst`,
  `Papers.arxiv_2606_22629.secondMomentScaleConst_def`,
  `Papers.arxiv_2606_22629.secondMomentScaleConst_nonneg`,
  `Papers.arxiv_2606_22629.unscaledSecondMomentFormula_le_of_pair_le_sq`,
  `Papers.arxiv_2606_22629.variance_partialTraceEstByProb_le_of_pair_le_sq`,
  `Papers.arxiv_2606_22629.pair_le_sq_uniformBoolSubsetMeasure`.
- `Papers.arxiv_2606_22629.completeGraph_fin_three_secondMoment_witness`,
  `Papers.arxiv_2606_22629.completeGraph_fin_three_secondMoment_erratum_witness`.

## Source correspondence

Corresponds to `Triangle_Counting_submission.tex`
(`arXiv:2606.22629v1`, Section 3.2.2, `lines 699–708`): Proposition 1 (`\label{eqn:2nd_moment}`,
`lines 699–705`) and Remark (`lines 706–708`).

## Formalization Notes

In `arXiv:2606.22629v1` Section 3.2.2 (`lines 655–658` and `\label{eqn:2nd_moment}`,
`lines 699–705`):
1. Term 3 misidentifies
   $\mathrm{Tr}(\mathrm{Diag}(\mathbf{A} \mathrm{Diag}(\mathbf{A}^2) \mathbf{A}) \mathbf{A}^2)$
   as $\mathrm{Tr}(\mathrm{Diag}(\mathbf{A}^4) \mathbf{A}^2)$, collapsing
   $2 p_2 (p_1 - p_2) + (p_1 - p_2)^2$ to $p_1^2 - p_2^2$; the repaired identity keeps these traces
   distinct (`completeGraph_fin_three_secondMoment_erratum_witness`, `24 ≠ 36`).
2. Equation `\label{eqn:2nd_moment}` writes $\mathbb{E}[L_n^2]$ on the left while equating it to
   the unscaled single-sample second moment; for `partialTraceEstByProb`, the exact second moment
   includes $(n p_1^6)^{-1}$ and $(1 - n^{-1}) \mathrm{Tr}(\mathbf{A}^3)^2$
   (`integral_sq_partialTraceEstByProb_eq`).
-/

public section

namespace Papers.arxiv_2606_22629

open Filter MeasureTheory ProbabilityTheory Set SimpleGraph
open scoped BigOperators Matrix

/-! ### 1. Repaired Second-Moment and Variance Identities -/

section SecondMomentFormula

private lemma rademacher_pi_ae_one_or_neg_one_local {V : Type*} [Fintype V] :
    ∀ᵐ v ∂(Measure.pi fun _ : V ↦ TauCeti.Probability.rademacherMeasure),
      ∀ i : V, v i = 1 ∨ v i = -1 :=
  ae_all_iff.mpr fun i ↦
    TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
      (measurePreserving_eval (fun _ : V ↦ TauCeti.Probability.rademacherMeasure) i).map_eq

private lemma integral_linComb4_finset_local {α : Type*} [Finite α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] {ν : Measure α} [IsFiniteMeasure ν] (a b c d : ℝ)
    (f₁ f₂ f₃ f₄ : α → ℝ) :
    ∫ s, (a * f₁ s + b * f₂ s + c * f₃ s - d * f₄ s) ∂ν =
      a * (∫ s, f₁ s ∂ν) + b * (∫ s, f₂ s ∂ν) + c * (∫ s, f₃ s ∂ν) - d * (∫ s, f₄ s ∂ν) := by
  rw [integral_sub (f := fun s ↦ a * f₁ s + b * f₂ s + c * f₃ s)
      Integrable.of_finite Integrable.of_finite,
    integral_add (f := fun s ↦ a * f₁ s + b * f₂ s) Integrable.of_finite Integrable.of_finite,
    integral_add (f := fun s ↦ a * f₁ s) Integrable.of_finite Integrable.of_finite,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]

/-- Repaired exact polynomial expression in `(p₁, p₂)` and seven matrix traces giving the
unscaled single-sample second moment `∫ ω, (partialTraceSample A (T 0) (T 1) (T 2) x ω) ^ 2 ∂μ`.
-/
noncomputable def unscaledSecondMomentFormula {V : Type*} [Fintype V] [DecidableEq V]
    (p₁ p₂ : ℝ) (A : Matrix V V ℝ) : ℝ :=
  (p₁ + p₂) * p₂ ^ 2 * (A ^ 6).trace +
    2 * p₁ * p₂ * (p₁ - p₂) * (A ^ 2 * Matrix.diagonal (A ^ 4).diag).trace +
    p₁ * (p₁ - p₂) ^ 2 *
      (Matrix.diagonal (A * Matrix.diagonal (A ^ 2).diag * A).diag * A ^ 2).trace +
    (4 * p₂ ^ 2 * (p₁ - p₂) - 2 * p₂ ^ 3) * (A ^ 3 * Matrix.diagonal (A ^ 3).diag).trace +
    p₂ ^ 3 * ((A ^ 3).trace) ^ 2 +
    2 * p₂ * (p₁ - p₂) * (p₁ - 3 * p₂) * ((A ⊙ (A ^ 2)) ^ 2).trace -
    2 * p₂ * (p₁ - p₂) ^ 2 * ((A ⊙ A) ^ 3).trace

/-- Definitional expansion of `unscaledSecondMomentFormula`. -/
theorem unscaledSecondMomentFormula_def {V : Type*} [Fintype V] [DecidableEq V]
    (p₁ p₂ : ℝ) (A : Matrix V V ℝ) :
    unscaledSecondMomentFormula p₁ p₂ A =
      (p₁ + p₂) * p₂ ^ 2 * (A ^ 6).trace +
        2 * p₁ * p₂ * (p₁ - p₂) * (A ^ 2 * Matrix.diagonal (A ^ 4).diag).trace +
        p₁ * (p₁ - p₂) ^ 2 *
          (Matrix.diagonal (A * Matrix.diagonal (A ^ 2).diag * A).diag * A ^ 2).trace +
        (4 * p₂ ^ 2 * (p₁ - p₂) - 2 * p₂ ^ 3) * (A ^ 3 * Matrix.diagonal (A ^ 3).diag).trace +
        p₂ ^ 3 * ((A ^ 3).trace) ^ 2 +
        2 * p₂ * (p₁ - p₂) * (p₁ - 3 * p₂) * ((A ⊙ (A ^ 2)) ^ 2).trace -
        2 * p₂ * (p₁ - p₂) ^ 2 * ((A ⊙ A) ^ 3).trace := by
  rfl

/-- `unscaledSecondMomentFormula` vanishes on the zero matrix. -/
@[simp, grind =]
theorem unscaledSecondMomentFormula_zero_matrix {V : Type*} [Fintype V] [DecidableEq V]
    (p₁ p₂ : ℝ) :
    unscaledSecondMomentFormula p₁ p₂ (0 : Matrix V V ℝ) = 0 := by
  simp [unscaledSecondMomentFormula_def]

private lemma aemeasurable_partialTraceSample {V Ω : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace Ω] {μ : Measure Ω} {A : Matrix V V ℝ} {T : Fin 3 → Ω → Finset V}
    {p₁ p₂ : ℝ} (hT : ∀ a : Fin 3, IsPairwiseSymmSubset μ (T a) p₁ p₂)
    {x : V → Ω → ℝ} (hx_law : ∀ i, HasLaw (x i) TauCeti.Probability.rademacherMeasure μ) :
    AEMeasurable (partialTraceSample A (T 0) (T 1) (T 2) x) μ := by
  have hind (a : Fin 3) (v : V) : Measurable (fun ω ↦ if v ∈ T a ω then (1 : ℝ) else 0) :=
    Measurable.ite (measurableSet_setOfPred.2 ((measurable_finset_mem v).comp (hT a).measurable))
      measurable_const measurable_const
  simp_rw [partialTraceSample_def, partialTraceQuadForm_eq_sum_four]
  refine Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
    Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦
      Finset.aemeasurable_fun_sum Finset.univ fun k _ ↦
        Finset.aemeasurable_fun_sum Finset.univ fun l _ ↦
          (((((hind 2 i).mul (hind 1 j)).mul (hind 0 k)).aemeasurable.mul_const
            (A i j * A j k * A k l)).mul ((hx_law i).aemeasurable.mul (hx_law l).aemeasurable))

/-- Square-integrability of `partialTraceSample` for pairwise-symmetric subset selections and
Rademacher probing coordinates. -/
theorem integrable_sq_partialTraceSample {V Ω : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace Ω] {μ : Measure Ω} (A : Matrix V V ℝ)
    {T : Fin 3 → Ω → Finset V} {p₁ p₂ : ℝ}
    (hT : ∀ a : Fin 3, IsPairwiseSymmSubset μ (T a) p₁ p₂)
    {x : V → Ω → ℝ} (hx_law : ∀ i, HasLaw (x i) TauCeti.Probability.rademacherMeasure μ) :
    Integrable (fun ω ↦ (partialTraceSample A (T 0) (T 1) (T 2) x ω) ^ 2) μ := by
  by_cases hV : Nonempty V
  · obtain ⟨i₀⟩ := hV
    have : IsProbabilityMeasure μ := ⟨by
      rw [← Set.preimage_univ (f := x i₀),
        ← Measure.map_apply_of_aemeasurable (hx_law i₀).aemeasurable MeasurableSet.univ,
        (hx_law i₀).map_eq, measure_univ]⟩
    have hae_all : ∀ᵐ ω ∂μ, ∀ i : V, x i ω = 1 ∨ x i ω = -1 := ae_all_iff.mpr fun i ↦
      TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure (hx_law i).map_eq
    refine Integrable.of_bound
      ((aemeasurable_partialTraceSample hT hx_law).pow_const 2).aestronglyMeasurable
      ((∑ i : V, ∑ j : V, ∑ k : V, ∑ l : V, |A i j * A j k * A k l|) ^ 2)
      (hae_all.mono fun ω hω ↦ ?_)
    have hbd : ∀ i : V, |x i ω| ≤ 1 := fun i ↦ by rcases hω i with h | h <;> simp [h]
    rw [Real.norm_eq_abs, abs_pow, partialTraceSample_apply]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_partialTraceQuadForm_le A _ _ _ hbd) 2
  · have : IsEmpty V := not_nonempty_iff.mp hV
    rw [show (fun ω ↦ (partialTraceSample A (T 0) (T 1) (T 2) x ω) ^ 2) = fun _ ↦ (0 : ℝ) from
      funext fun ω ↦ by simp [partialTraceSample_apply, partialTraceQuadForm_def]]
    exact integrable_zero _ _ _

/-- **Repaired single-sample second moment**:
under `A.IsSymm`, mutually independent pairwise-symmetric row-selection subsets
`T : Fin 3 → Ω → Finset V`, and independent Rademacher probes `x` independent of `T`,
`∫ ω, (partialTraceSample A (T 0) (T 1) (T 2) x ω) ^ 2 ∂μ = unscaledSecondMomentFormula p₁ p₂ A`.
-/
theorem integral_sq_partialTraceSample_eq {V Ω : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace Ω] {μ : Measure Ω} {A : Matrix V V ℝ} (hA : A.IsSymm)
    {T : Fin 3 → Ω → Finset V} {p₁ p₂ : ℝ}
    (hT : ∀ a : Fin 3, IsPairwiseSymmSubset μ (T a) p₁ p₂)
    (hT_ind : iIndepFun T μ) {x : V → Ω → ℝ}
    (hxT_ind : IndepFun (fun ω i ↦ x i ω) (fun ω a ↦ T a ω) μ)
    (hx_ind : iIndepFun x μ)
    (hx_law : ∀ i, HasLaw (x i) TauCeti.Probability.rademacherMeasure μ) :
    ∫ ω, (partialTraceSample A (T 0) (T 1) (T 2) x ω) ^ 2 ∂μ =
      unscaledSecondMomentFormula p₁ p₂ A := by
  have : IsProbabilityMeasure μ := hx_ind.isProbabilityMeasure
  let vx : Ω → (V → ℝ) := fun ω i ↦ x i ω
  have hvx_meas : AEMeasurable vx μ := aemeasurable_pi_iff.mpr fun i ↦ (hx_law i).aemeasurable
  have hT_meas : Measurable (fun ω a ↦ T a ω) := measurable_pi_iff.mpr fun a ↦ (hT a).measurable
  let μx : Measure (V → ℝ) := Measure.pi fun _ : V ↦ TauCeti.Probability.rademacherMeasure
  let μT : Fin 3 → Measure (Finset V) := fun a ↦ μ.map (T a)
  have hμT_prob (a : Fin 3) : IsProbabilityMeasure (μT a) :=
    ⟨by rw [Measure.map_apply (hT a).measurable .univ, Set.preimage_univ, measure_univ]⟩
  have hmap_vx : μ.map vx = μx := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hx_law i).aemeasurable).mp hx_ind]
    congr 1; funext i; exact (hx_law i).map_eq
  have hmap_T : μ.map (fun ω a ↦ T a ω) = Measure.pi μT :=
    (iIndepFun_iff_map_fun_eq_pi_map fun a ↦ (hT a).measurable.aemeasurable).mp hT_ind
  let e : (Fin 3 → Finset V) ≃ᵐ Finset V × (Fin 2 → Finset V) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ Finset V) 2
  let ν₁₀ : Measure (Fin 2 → Finset V) := Measure.pi fun j : Fin 2 ↦ μT ((2 : Fin 3).succAbove j)
  let φ : Ω → (V → ℝ) × (Finset V × (Fin 2 → Finset V)) := fun ω ↦ (vx ω, e (fun a ↦ T a ω))
  have hφ_meas : AEMeasurable φ μ :=
    hvx_meas.prodMk (e.measurable.comp_aemeasurable hT_meas.aemeasurable)
  have hmap_eT : μ.map φ = μx.prod ((μT 2).prod ν₁₀) := by
    rw [show φ = (Prod.map id e) ∘ (fun ω ↦ (vx ω, fun a ↦ T a ω)) from rfl,
      ← AEMeasurable.map_map_of_aemeasurable (measurable_id.prodMap e.measurable).aemeasurable
        (hvx_meas.prodMk hT_meas.aemeasurable),
      hxT_ind.map_prod_eq_prod_map_map hvx_meas hT_meas.aemeasurable, hmap_vx, hmap_T]
    exact (MeasurePreserving.id μx |>.prod (measurePreserving_piFinSuccAbove μT 2)).map_eq
  let Bfn : (Fin 2 → Finset V) → Matrix V V ℝ := fun s ↦
    Matrix.rowBlockProj V (s 1) * A * Matrix.rowBlockProj V (s 0) * A
  let F : (V → ℝ) × (Finset V × (Fin 2 → Finset V)) → ℝ := fun q ↦
    (quadForm (Matrix.rowBlockProj V q.2.1 * (A * Bfn q.2.2)) (fun i (_ : V → ℝ) ↦ q.1 i) q.1) ^ 2
  have hF_meas : Measurable F := by
    simp only [F, quadForm_def]
    refine (Finset.measurable_sum Finset.univ fun i _ ↦
      Finset.measurable_sum Finset.univ fun j _ ↦ ?_).pow_const 2
    let g : Finset V × (Fin 2 → Finset V) → ℝ :=
      fun r ↦ (Matrix.rowBlockProj V r.1 * (A * Bfn r.2)) i j
    exact (((Measurable.of_discrete (f := g)).comp measurable_snd).mul
      ((measurable_pi_apply i).comp measurable_fst)).mul
      ((measurable_pi_apply j).comp measurable_fst)
  have hF_int : Integrable F (μx.prod ((μT 2).prod ν₁₀)) := by
    have hae : ∀ᵐ q ∂(μx.prod ((μT 2).prod ν₁₀)), ∀ i : V, q.1 i = 1 ∨ q.1 i = -1 :=
      Measure.quasiMeasurePreserving_fst.ae rademacher_pi_ae_one_or_neg_one_local
    refine Integrable.of_bound hF_meas.aestronglyMeasurable
      ((∑ i : V, ∑ j : V, ∑ k : V, ∑ l : V, |A i j * A j k * A k l|) ^ 2)
      (hae.mono fun q hv ↦ ?_)
    rcases q with ⟨v, ⟨t₂, s⟩⟩; dsimp only at hv
    have hbd : ∀ i : V, |v i| ≤ 1 := fun i ↦ by rcases hv i with h | h <;> (rw [h]; norm_num)
    have heq_q : quadForm (Matrix.rowBlockProj V t₂ * (A * Bfn s)) (fun i (_ : V → ℝ) ↦ v i) v =
        partialTraceQuadForm A (s 0) (s 1) t₂ v := by
      simp only [partialTraceQuadForm_def, quadForm_def, Bfn, Matrix.mul_assoc]
    dsimp only [F]; rw [Real.norm_eq_abs, abs_pow, heq_q]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_partialTraceQuadForm_le A (s 0) (s 1) t₂ hbd) 2
  have hcomp_eq : (fun ω ↦ F (φ ω)) =
      fun ω ↦ (partialTraceSample A (T 0) (T 1) (T 2) x ω) ^ 2 := by
    funext ω
    simp only [F, φ, Bfn, partialTraceSample_apply, partialTraceQuadForm_def, quadForm_def, vx,
      Matrix.mul_assoc]
    rfl
  rw [← hcomp_eq, ← integral_map hφ_meas hF_meas.aestronglyMeasurable, hmap_eT,
    integral_prod_symm F hF_int, integral_prod_symm _ hF_int.integral_prod_right]
  have hinner_s (s : Fin 2 → Finset V) :
      (∫ t₂ : Finset V, (∫ v : V → ℝ, F (v, (t₂, s)) ∂μx) ∂(μT 2)) =
        p₂ * (A * Bfn s * (A * Bfn s)).trace + p₂ * ((A * Bfn s).trace) ^ 2 +
          p₁ * (A * Bfn s * (Bfn s)ᵀ * Aᵀ).trace -
          2 * p₂ * (Matrix.diagonal (A * Bfn s).diag * (A * Bfn s)).trace := by
    rw [← integral_prod_symm (fun p : (V → ℝ) × Finset V ↦ F (p.1, (p.2, s)))
        (integrable_quadForm_rowBlockProj_sq_prod (A * Bfn s) (μT 2)),
      integral_sq_quadForm_rowBlockProj_prod_eval (A * Bfn s) (isPairwiseSymmSubset_map (hT 2))]
    simp only [sq, Matrix.transpose_mul, Matrix.mul_assoc]
  simp_rw [hinner_s]
  have hs1_law : IsPairwiseSymmSubset ν₁₀ (fun s ↦ s 1) p₁ p₂ :=
    (isPairwiseSymmSubset_map (hT 1)).comp (measurable_pi_apply (1 : Fin 2))
      (measurePreserving_eval _ 1).map_eq
  have hs0_law : IsPairwiseSymmSubset ν₁₀ (fun s ↦ s 0) p₁ p₂ :=
    (isPairwiseSymmSubset_map (hT 0)).comp (measurable_pi_apply (0 : Fin 2))
      (measurePreserving_eval _ 0).map_eq
  have hs10_ind : IndepFun (fun s : Fin 2 → Finset V ↦ s 1) (fun s ↦ s 0) ν₁₀ :=
    (iIndepFun_pi (X := fun _ (s : Finset V) ↦ s) fun _ ↦ aemeasurable_id).indepFun
      (by decide : (1 : Fin 2) ≠ 0)
  rw [integral_linComb4_finset_local (ν := ν₁₀) p₂ p₂ p₁ (2 * p₂)
      (fun s ↦ (A * Bfn s * (A * Bfn s)).trace) (fun s ↦ ((A * Bfn s).trace) ^ 2)
      (fun s ↦ (A * Bfn s * (Bfn s)ᵀ * Aᵀ).trace)
      (fun s ↦ (Matrix.diagonal (A * Bfn s).diag * (A * Bfn s)).trace),
    integral_trace_ABAB_eq hA hs1_law hs0_law hs10_ind,
    integral_trace_AB_sq_eq hA hs1_law hs0_law hs10_ind,
    integral_trace_ABBtAt_eq hA hs1_law hs0_law hs10_ind,
    integral_trace_diag_AB_mul_AB_eq hA hs1_law hs0_law hs10_ind,
    unscaledSecondMomentFormula_def]
  ring

private lemma measurable_partialTraceQuadForm_prod {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) :
    Measurable (fun q : (V → ℝ) × (Fin 3 → Finset V) ↦
      partialTraceQuadForm A (q.2 0) (q.2 1) (q.2 2) q.1) := by
  simp_rw [partialTraceQuadForm_eq_sum_four]
  refine Finset.measurable_sum Finset.univ fun i _ ↦
    Finset.measurable_sum Finset.univ fun j _ ↦
      Finset.measurable_sum Finset.univ fun k _ ↦
        Finset.measurable_sum Finset.univ fun l _ ↦ ?_
  let ind (v : V) : Finset V → ℝ := fun s ↦ if v ∈ s then 1 else 0
  have hm (a : Fin 3) (v : V) :
      Measurable (fun q : (V → ℝ) × (Fin 3 → Finset V) ↦ ind v (q.2 a)) :=
    (Measurable.of_discrete (f := ind v)).comp ((measurable_pi_apply a).comp measurable_snd)
  exact ((((hm 2 i).mul (hm 1 j)).mul (hm 0 k)).mul measurable_const).mul
    (((measurable_pi_apply i).comp measurable_fst).mul
      ((measurable_pi_apply l).comp measurable_fst))

private lemma memLp_two_partialTraceSample {V Ω : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace Ω] {μ : Measure Ω} (A : Matrix V V ℝ)
    {T : Fin 3 → Ω → Finset V} {p₁ p₂ : ℝ}
    (hT : ∀ a : Fin 3, IsPairwiseSymmSubset μ (T a) p₁ p₂)
    {x : V → Ω → ℝ} (hx_law : ∀ i, HasLaw (x i) TauCeti.Probability.rademacherMeasure μ) :
    MemLp (partialTraceSample A (T 0) (T 1) (T 2) x) 2 μ := by
  rw [memLp_two_iff_integrable_sq (aemeasurable_partialTraceSample hT hx_law).aestronglyMeasurable]
  exact integrable_sq_partialTraceSample A hT hx_law

private lemma memLp_finset_sum_two {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 μ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact MemLp.zero
  | insert a s ha ih =>
    have hsum : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = f a + fun ω ↦ ∑ i ∈ s, f i ω := by
      funext ω; simp [Finset.sum_insert ha]
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma memLp_two_partialTraceEstByProb {V Ω : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace Ω] {μ : Measure Ω} (p₁ : ℝ) (n : ℕ) (A : Matrix V V ℝ)
    {T_samp : Fin n → Fin 3 → Ω → Finset V} {p₂ : ℝ}
    (hT : ∀ k a, IsPairwiseSymmSubset μ (T_samp k a) p₁ p₂)
    {x : Fin n → V → Ω → ℝ}
    (hx_law : ∀ k i, HasLaw (x k i) TauCeti.Probability.rademacherMeasure μ) :
    MemLp (partialTraceEstByProb p₁ n A T_samp x) 2 μ := by
  rw [partialTraceEstByProb_def]
  exact (memLp_finset_sum_two Finset.univ _ fun k _ ↦
    memLp_two_partialTraceSample A (hT k) (hx_law k)).const_mul _

/-- **Repaired variance of `partialTraceEstByProb`**: for `0 < n`, `p₁ ≠ 0`, symmetric `A`,
independent samples `(x k, T_samp k)` across `k : Fin n`, and per-sample independent
pairwise-symmetric selections and Rademacher probes,
`variance (partialTraceEstByProb p₁ n A T_samp x) μ =`
`(n : ℝ)⁻¹ * (p₁ ^ (-6 : ℤ) * unscaledSecondMomentFormula p₁ p₂ A - ((A ^ 3).trace) ^ 2)`. -/
theorem variance_partialTraceEstByProb_eq {V Ω : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace Ω] {μ : Measure Ω} {p₁ p₂ : ℝ} {n : ℕ} (hn : 0 < n) (hp₁ : p₁ ≠ 0)
    {A : Matrix V V ℝ} (hA : A.IsSymm)
    {T_samp : Fin n → Fin 3 → Ω → Finset V} {x : Fin n → V → Ω → ℝ}
    (hT : ∀ k a, IsPairwiseSymmSubset μ (T_samp k a) p₁ p₂)
    (h_samp_ind : iIndepFun (fun k ω ↦ (fun i ↦ x k i ω, fun a ↦ T_samp k a ω)) μ)
    (hT_ind : ∀ k, iIndepFun (T_samp k) μ)
    (hxT_ind : ∀ k, IndepFun (fun ω i ↦ x k i ω) (fun ω a ↦ T_samp k a ω) μ)
    (hx_ind : ∀ k, iIndepFun (x k) μ)
    (hx_law : ∀ k i, HasLaw (x k i) TauCeti.Probability.rademacherMeasure μ) :
    variance (partialTraceEstByProb p₁ n A T_samp x) μ =
      (n : ℝ)⁻¹ * (p₁ ^ (-6 : ℤ) * unscaledSecondMomentFormula p₁ p₂ A - ((A ^ 3).trace) ^ 2) := by
  have : IsProbabilityMeasure μ := h_samp_ind.isProbabilityMeasure
  let S : Fin n → Ω → ℝ := fun k ↦ partialTraceSample A (T_samp k 0) (T_samp k 1) (T_samp k 2) (x k)
  have hS_ind : iIndepFun S μ :=
    (h_samp_ind.comp (fun _ ↦ fun q : (V → ℝ) × (Fin 3 → Finset V) ↦
        partialTraceQuadForm A (q.2 0) (q.2 1) (q.2 2) q.1)
      (fun _ ↦ measurable_partialTraceQuadForm_prod A)).congr
      fun k ↦ Eventually.of_forall fun ω ↦ by simp [S, partialTraceSample_apply]
  have hS_memLp (k : Fin n) : MemLp (S k) 2 μ :=
    memLp_two_partialTraceSample A (hT k) (hx_law k)
  have hS_var (k : Fin n) :
      variance (S k) μ = unscaledSecondMomentFormula p₁ p₂ A - p₁ ^ 6 * ((A ^ 3).trace) ^ 2 := by
    rw [variance_eq_sub (hS_memLp k)]; dsimp only [S]; simp only [Pi.pow_apply]
    rw [integral_sq_partialTraceSample_eq hA (hT k) (hT_ind k) (hxT_ind k) (hx_ind k) (hx_law k),
      integral_partialTraceSample_eq A (hT k) (hT_ind k) (hxT_ind k) (hx_ind k) (hx_law k)]
    ring
  rw [partialTraceEstByProb_def, variance_const_mul,
    show (fun ω ↦ ∑ k : Fin n, partialTraceSample A (T_samp k 0) (T_samp k 1) (T_samp k 2)
      (x k) ω) = ∑ k : Fin n, S k from funext fun ω ↦ by simp [S],
    IndepFun.variance_sum (fun k _ ↦ hS_memLp k) (fun k _ l _ hkl ↦ hS_ind.indepFun hkl)]
  simp_rw [hS_var, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [zpow_neg, zpow_ofNat]; field_simp [hnr, hp₁]

/-- **Repaired second moment of `partialTraceEstByProb`**: under the hypotheses of
`variance_partialTraceEstByProb_eq`,
`∫ ω, (partialTraceEstByProb p₁ n A T_samp x ω) ^ 2 ∂μ =`
`(n : ℝ)⁻¹ * (p₁ ^ (-6 : ℤ) * unscaledSecondMomentFormula p₁ p₂ A) +`
`(1 - (n : ℝ)⁻¹) * ((A ^ 3).trace) ^ 2`. -/
theorem integral_sq_partialTraceEstByProb_eq {V Ω : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace Ω] {μ : Measure Ω} {p₁ p₂ : ℝ} {n : ℕ} (hn : 0 < n) (hp₁ : p₁ ≠ 0)
    {A : Matrix V V ℝ} (hA : A.IsSymm)
    {T_samp : Fin n → Fin 3 → Ω → Finset V} {x : Fin n → V → Ω → ℝ}
    (hT : ∀ k a, IsPairwiseSymmSubset μ (T_samp k a) p₁ p₂)
    (h_samp_ind : iIndepFun (fun k ω ↦ (fun i ↦ x k i ω, fun a ↦ T_samp k a ω)) μ)
    (hT_ind : ∀ k, iIndepFun (T_samp k) μ)
    (hxT_ind : ∀ k, IndepFun (fun ω i ↦ x k i ω) (fun ω a ↦ T_samp k a ω) μ)
    (hx_ind : ∀ k, iIndepFun (x k) μ)
    (hx_law : ∀ k i, HasLaw (x k i) TauCeti.Probability.rademacherMeasure μ) :
    ∫ ω, (partialTraceEstByProb p₁ n A T_samp x ω) ^ 2 ∂μ =
      (n : ℝ)⁻¹ * (p₁ ^ (-6 : ℤ) * unscaledSecondMomentFormula p₁ p₂ A) +
        (1 - (n : ℝ)⁻¹) * ((A ^ 3).trace) ^ 2 := by
  have : IsProbabilityMeasure μ := h_samp_ind.isProbabilityMeasure
  have hvar := variance_partialTraceEstByProb_eq hn hp₁ hA hT h_samp_ind hT_ind hxT_ind hx_ind
    hx_law
  rw [variance_eq_sub (memLp_two_partialTraceEstByProb p₁ n A hT hx_law),
    integral_partialTraceEstByProb_eq_trace hn hp₁ A hT hT_ind hxT_ind hx_ind hx_law] at hvar
  change (∫ ω, (partialTraceEstByProb p₁ n A T_samp x ω) ^ 2 ∂μ) - ((A ^ 3).trace) ^ 2 = _ at hvar
  linarith

/-- The mean squared error around `(A ^ 3).trace` of `partialTraceEstByProb` equals its
variance. -/
theorem integral_sq_sub_trace_partialTraceEstByProb_eq_variance {V Ω : Type*} [Fintype V]
    [DecidableEq V] [MeasurableSpace Ω] {μ : Measure Ω} {p₁ p₂ : ℝ} {n : ℕ} (hn : 0 < n)
    (hp₁ : p₁ ≠ 0) (A : Matrix V V ℝ)
    {T_samp : Fin n → Fin 3 → Ω → Finset V} {x : Fin n → V → Ω → ℝ}
    (hT : ∀ k a, IsPairwiseSymmSubset μ (T_samp k a) p₁ p₂)
    (hT_ind : ∀ k, iIndepFun (T_samp k) μ)
    (hxT_ind : ∀ k, IndepFun (fun ω i ↦ x k i ω) (fun ω a ↦ T_samp k a ω) μ)
    (hx_ind : ∀ k, iIndepFun (x k) μ)
    (hx_law : ∀ k i, HasLaw (x k i) TauCeti.Probability.rademacherMeasure μ) :
    ∫ ω, (partialTraceEstByProb p₁ n A T_samp x ω - (A ^ 3).trace) ^ 2 ∂μ =
      variance (partialTraceEstByProb p₁ n A T_samp x) μ := by
  rw [variance_eq_integral
      (memLp_two_partialTraceEstByProb p₁ n A hT hx_law).aestronglyMeasurable.aemeasurable,
    integral_partialTraceEstByProb_eq_trace hn hp₁ A hT hT_ind hxT_ind hx_ind hx_law]

private lemma partialTraceEst_card_params {V Ω : Type*} [Fintype V]
    [MeasurableSpace Ω] {μ : Measure Ω} {t_card n : ℕ} {p₁ p₂ : ℝ}
    (ht_pos : 1 ≤ t_card) (ht_le : t_card ≤ Fintype.card V) (hn : 0 < n)
    {T_samp : Fin n → Fin 3 → Ω → Finset V} {x : Fin n → V → Ω → ℝ}
    (hT : ∀ k a, IsPairwiseSymmSubset μ (T_samp k a) p₁ p₂)
    (hcard : ∀ k a, ∀ᵐ ω ∂μ, (T_samp k a ω).card = t_card)
    (hx_ind : ∀ k, iIndepFun (x k) μ) :
    Fintype.card V ≠ 0 ∧ t_card ≠ 0 ∧ p₁ = (t_card : ℝ) / Fintype.card V ∧ p₁ ≠ 0 := by
  have : Nonempty V := Fintype.card_pos_iff.mp (lt_of_lt_of_le ht_pos ht_le)
  have : IsProbabilityMeasure μ := (hx_ind ⟨0, hn⟩).isProbabilityMeasure
  have hp₁_eq : p₁ = (t_card : ℝ) / Fintype.card V :=
    (hT ⟨0, hn⟩ 0).single_eq_card_div (hcard ⟨0, hn⟩ 0)
  have hN_ne : Fintype.card V ≠ 0 := Fintype.card_ne_zero
  have ht_ne : t_card ≠ 0 := by omega
  exact ⟨hN_ne, ht_ne, hp₁_eq, by
    rw [hp₁_eq]; exact div_ne_zero (Nat.cast_ne_zero.mpr ht_ne) (Nat.cast_ne_zero.mpr hN_ne)⟩

/-- **Repaired second moment of `partialTraceEst`**: fixed-cardinality `T` companion to
`integral_sq_partialTraceEstByProb_eq`. -/
theorem integral_sq_partialTraceEst_eq {V Ω : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace Ω] {μ : Measure Ω} {t_card n : ℕ} {p₁ p₂ : ℝ}
    (ht_pos : 1 ≤ t_card) (ht_le : t_card ≤ Fintype.card V) (hn : 0 < n)
    {A : Matrix V V ℝ} (hA : A.IsSymm)
    {T_samp : Fin n → Fin 3 → Ω → Finset V} {x : Fin n → V → Ω → ℝ}
    (hT : ∀ k a, IsPairwiseSymmSubset μ (T_samp k a) p₁ p₂)
    (hcard : ∀ k a, ∀ᵐ ω ∂μ, (T_samp k a ω).card = t_card)
    (h_samp_ind : iIndepFun (fun k ω ↦ (fun i ↦ x k i ω, fun a ↦ T_samp k a ω)) μ)
    (hT_ind : ∀ k, iIndepFun (T_samp k) μ)
    (hxT_ind : ∀ k, IndepFun (fun ω i ↦ x k i ω) (fun ω a ↦ T_samp k a ω) μ)
    (hx_ind : ∀ k, iIndepFun (x k) μ)
    (hx_law : ∀ k i, HasLaw (x k i) TauCeti.Probability.rademacherMeasure μ) :
    ∫ ω, (partialTraceEst (Fintype.card V) t_card n A T_samp x ω) ^ 2 ∂μ =
      (n : ℝ)⁻¹ * (p₁ ^ (-6 : ℤ) * unscaledSecondMomentFormula p₁ p₂ A) +
        (1 - (n : ℝ)⁻¹) * ((A ^ 3).trace) ^ 2 := by
  obtain ⟨hN_ne, ht_ne, hp₁_eq, hp₁_ne⟩ :=
    partialTraceEst_card_params ht_pos ht_le hn hT hcard hx_ind
  simp_rw [partialTraceEst_eq_partialTraceEstByProb hN_ne ht_ne hp₁_eq]
  exact integral_sq_partialTraceEstByProb_eq hn hp₁_ne hA hT h_samp_ind hT_ind hxT_ind hx_ind
    hx_law

/-- **Repaired variance of `partialTraceEst`**: fixed-cardinality `T` companion to
`variance_partialTraceEstByProb_eq`. -/
theorem variance_partialTraceEst_eq {V Ω : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace Ω] {μ : Measure Ω} {t_card n : ℕ} {p₁ p₂ : ℝ}
    (ht_pos : 1 ≤ t_card) (ht_le : t_card ≤ Fintype.card V) (hn : 0 < n)
    {A : Matrix V V ℝ} (hA : A.IsSymm)
    {T_samp : Fin n → Fin 3 → Ω → Finset V} {x : Fin n → V → Ω → ℝ}
    (hT : ∀ k a, IsPairwiseSymmSubset μ (T_samp k a) p₁ p₂)
    (hcard : ∀ k a, ∀ᵐ ω ∂μ, (T_samp k a ω).card = t_card)
    (h_samp_ind : iIndepFun (fun k ω ↦ (fun i ↦ x k i ω, fun a ↦ T_samp k a ω)) μ)
    (hT_ind : ∀ k, iIndepFun (T_samp k) μ)
    (hxT_ind : ∀ k, IndepFun (fun ω i ↦ x k i ω) (fun ω a ↦ T_samp k a ω) μ)
    (hx_ind : ∀ k, iIndepFun (x k) μ)
    (hx_law : ∀ k i, HasLaw (x k i) TauCeti.Probability.rademacherMeasure μ) :
    variance (partialTraceEst (Fintype.card V) t_card n A T_samp x) μ =
      (n : ℝ)⁻¹ * (p₁ ^ (-6 : ℤ) * unscaledSecondMomentFormula p₁ p₂ A - ((A ^ 3).trace) ^ 2) := by
  obtain ⟨hN_ne, ht_ne, hp₁_eq, hp₁_ne⟩ :=
    partialTraceEst_card_params ht_pos ht_le hn hT hcard hx_ind
  rw [show partialTraceEst (Fintype.card V) t_card n A T_samp x =
      partialTraceEstByProb p₁ n A T_samp x from
    funext fun ω ↦ partialTraceEst_eq_partialTraceEstByProb hN_ne ht_ne hp₁_eq A T_samp x ω]
  exact variance_partialTraceEstByProb_eq hn hp₁_ne hA hT h_samp_ind hT_ind hxT_ind hx_ind hx_law

end SecondMomentFormula

/-! ### 2. Asymptotic $O(p_1^3)$ / $O(p_1^{-3})$ Scaling -/

section ScalingRemark

/-- Explicit nonnegative matrix-trace constant `secondMomentScaleConst A` dominating
`unscaledSecondMomentFormula p₁ p₂ A / p₁ ^ 3` when `0 ≤ p₁ ≤ 1` and `0 ≤ p₂ ≤ p₁ ^ 2`. -/
noncomputable def secondMomentScaleConst {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) : ℝ :=
  2 * |(A ^ 6).trace| + 2 * |(A ^ 2 * Matrix.diagonal (A ^ 4).diag).trace| +
    |(Matrix.diagonal (A * Matrix.diagonal (A ^ 2).diag * A).diag * A ^ 2).trace| +
    4 * |(A ^ 3 * Matrix.diagonal (A ^ 3).diag).trace| + |((A ^ 3).trace) ^ 2| +
    4 * |((A ⊙ (A ^ 2)) ^ 2).trace| + 2 * |((A ⊙ A) ^ 3).trace|

/-- Definitional expansion of `secondMomentScaleConst`. -/
theorem secondMomentScaleConst_def {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) :
    secondMomentScaleConst A =
      2 * |(A ^ 6).trace| + 2 * |(A ^ 2 * Matrix.diagonal (A ^ 4).diag).trace| +
        |(Matrix.diagonal (A * Matrix.diagonal (A ^ 2).diag * A).diag * A ^ 2).trace| +
        4 * |(A ^ 3 * Matrix.diagonal (A ^ 3).diag).trace| + |((A ^ 3).trace) ^ 2| +
        4 * |((A ⊙ (A ^ 2)) ^ 2).trace| + 2 * |((A ⊙ A) ^ 3).trace| := by rfl

/-- `secondMomentScaleConst A` is nonnegative for every `A`. -/
theorem secondMomentScaleConst_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) : 0 ≤ secondMomentScaleConst A := by
  rw [secondMomentScaleConst_def]; positivity

private lemma term_le_mul_abs_of_abs_le {c b t : ℝ} (hc : |c| ≤ b) :
    c * t ≤ b * |t| :=
  (le_abs_self _).trans ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_right hc (abs_nonneg t)))

/-- **Unscaled second-moment $O(p_1^3)$ scaling**: whenever `0 ≤ p₁ ≤ 1` and
`0 ≤ p₂ ≤ p₁ ^ 2`, `unscaledSecondMomentFormula p₁ p₂ A ≤ secondMomentScaleConst A * p₁ ^ 3`. -/
theorem unscaledSecondMomentFormula_le_of_pair_le_sq {V : Type*} [Fintype V] [DecidableEq V]
    {p₁ p₂ : ℝ} (hp₁_nonneg : 0 ≤ p₁) (hp₁_le : p₁ ≤ 1) (hp₂_nonneg : 0 ≤ p₂)
    (hp₂_le : p₂ ≤ p₁ ^ 2) (A : Matrix V V ℝ) :
    unscaledSecondMomentFormula p₁ p₂ A ≤ secondMomentScaleConst A * p₁ ^ 3 := by
  have hp₁_p₂_nonneg : 0 ≤ p₁ - p₂ := sub_nonneg.mpr (hp₂_le.trans (by nlinarith))
  have hp₁_sq_le_one : p₁ ^ 2 ≤ 1 := by nlinarith
  have hp₁_cu_nonneg : 0 ≤ p₁ ^ 3 := by positivity
  have hc1 : |(p₁ + p₂) * p₂ ^ 2| ≤ 2 * p₁ ^ 3 := by
    rw [abs_of_nonneg (by positivity)]
    have hsum : p₁ + p₂ ≤ 2 * p₁ := by linarith [hp₂_le.trans (by nlinarith : p₁ ^ 2 ≤ p₁)]
    have hp₂_sq : p₂ ^ 2 ≤ p₁ ^ 4 := by nlinarith
    have hp₁_4 : p₁ ^ 4 ≤ p₁ ^ 2 := by nlinarith
    nlinarith
  have hc2 : |2 * p₁ * p₂ * (p₁ - p₂)| ≤ 2 * p₁ ^ 3 := by
    rw [abs_of_nonneg (by positivity)]; nlinarith [mul_nonneg hp₁_nonneg hp₁_p₂_nonneg]
  have hc3 : |p₁ * (p₁ - p₂) ^ 2| ≤ p₁ ^ 3 := by
    rw [abs_of_nonneg (by positivity)]
    have hsub : (p₁ - p₂) ^ 2 ≤ p₁ ^ 2 := by nlinarith
    exact (mul_le_mul_of_nonneg_left hsub hp₁_nonneg).trans_eq (by ring)
  have hc4 : |4 * p₂ ^ 2 * (p₁ - p₂) - 2 * p₂ ^ 3| ≤ 4 * p₁ ^ 3 := by
    rw [abs_le]
    have h4a : 4 * p₂ ^ 2 * (p₁ - p₂) ≤ 4 * p₁ ^ 3 := by nlinarith
    have h4b : 2 * p₂ ^ 3 ≤ 2 * p₁ ^ 3 := by nlinarith
    have h4c : 0 ≤ 4 * p₂ ^ 2 * (p₁ - p₂) := by positivity
    have h4d : 0 ≤ 2 * p₂ ^ 3 := by positivity
    constructor <;> linarith
  have hc5 : |p₂ ^ 3| ≤ p₁ ^ 3 := by rw [abs_of_nonneg (by positivity)]; nlinarith
  have hc6 : |2 * p₂ * (p₁ - p₂) * (p₁ - 3 * p₂)| ≤ 4 * p₁ ^ 3 := by
    have h6a : |p₁ - 3 * p₂| ≤ 2 * p₁ :=
      abs_le.mpr ⟨by linarith [hp₂_le.trans (by nlinarith : p₁ ^ 2 ≤ p₁)], by linarith⟩
    have h6b : 2 * p₂ * (p₁ - p₂) ≤ 2 * p₁ ^ 2 := by nlinarith
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact (mul_le_mul h6b h6a (abs_nonneg _) (by positivity)).trans (by nlinarith)
  have hc7 : |-(2 * p₂ * (p₁ - p₂) ^ 2)| ≤ 2 * p₁ ^ 3 := by
    rw [abs_neg, abs_of_nonneg (by positivity)]
    nlinarith [show (p₁ - p₂) ^ 2 ≤ p₁ ^ 2 by nlinarith]
  rw [unscaledSecondMomentFormula_def, secondMomentScaleConst_def]
  linarith [term_le_mul_abs_of_abs_le (t := (A ^ 6).trace) hc1,
    term_le_mul_abs_of_abs_le (t := (A ^ 2 * Matrix.diagonal (A ^ 4).diag).trace) hc2,
    term_le_mul_abs_of_abs_le
      (t := (Matrix.diagonal (A * Matrix.diagonal (A ^ 2).diag * A).diag * A ^ 2).trace) hc3,
    term_le_mul_abs_of_abs_le (t := (A ^ 3 * Matrix.diagonal (A ^ 3).diag).trace) hc4,
    term_le_mul_abs_of_abs_le (t := ((A ^ 3).trace) ^ 2) hc5,
    term_le_mul_abs_of_abs_le (t := ((A ⊙ (A ^ 2)) ^ 2).trace) hc6,
    term_le_mul_abs_of_abs_le (t := ((A ⊙ A) ^ 3).trace) hc7]

/-- **Variance $O(n^{-1} p_1^{-3})$ scaling**: whenever `0 < p₁ ≤ 1`,
`0 ≤ p₂ ≤ p₁ ^ 2`, `0 < n`, and `A.IsSymm`,
`variance (partialTraceEstByProb p₁ n A T_samp x) μ ≤`
`(n : ℝ)⁻¹ * (secondMomentScaleConst A * p₁ ^ (-3 : ℤ))`. -/
theorem variance_partialTraceEstByProb_le_of_pair_le_sq {V Ω : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace Ω] {μ : Measure Ω} {p₁ p₂ : ℝ} {n : ℕ}
    (hp₁_pos : 0 < p₁) (hp₁_le : p₁ ≤ 1) (hp₂_nonneg : 0 ≤ p₂) (hp₂_le : p₂ ≤ p₁ ^ 2)
    (hn : 0 < n) {A : Matrix V V ℝ} (hA : A.IsSymm)
    {T_samp : Fin n → Fin 3 → Ω → Finset V} {x : Fin n → V → Ω → ℝ}
    (hT : ∀ k a, IsPairwiseSymmSubset μ (T_samp k a) p₁ p₂)
    (h_samp_ind : iIndepFun (fun k ω ↦ (fun i ↦ x k i ω, fun a ↦ T_samp k a ω)) μ)
    (hT_ind : ∀ k, iIndepFun (T_samp k) μ)
    (hxT_ind : ∀ k, IndepFun (fun ω i ↦ x k i ω) (fun ω a ↦ T_samp k a ω) μ)
    (hx_ind : ∀ k, iIndepFun (x k) μ)
    (hx_law : ∀ k i, HasLaw (x k i) TauCeti.Probability.rademacherMeasure μ) :
    variance (partialTraceEstByProb p₁ n A T_samp x) μ ≤
      (n : ℝ)⁻¹ * (secondMomentScaleConst A * p₁ ^ (-3 : ℤ)) := by
  rw [variance_partialTraceEstByProb_eq hn hp₁_pos.ne' hA hT h_samp_ind hT_ind hxT_ind hx_ind
    hx_law]
  have hsub : p₁ ^ (-6 : ℤ) * unscaledSecondMomentFormula p₁ p₂ A - ((A ^ 3).trace) ^ 2 ≤
      p₁ ^ (-6 : ℤ) * unscaledSecondMomentFormula p₁ p₂ A := sub_le_self _ (sq_nonneg _)
  have hbound := mul_le_mul_of_nonneg_left
    (unscaledSecondMomentFormula_le_of_pair_le_sq hp₁_pos.le hp₁_le hp₂_nonneg hp₂_le A)
    (by positivity : 0 ≤ p₁ ^ (-6 : ℤ))
  have hpow : p₁ ^ (-6 : ℤ) * (secondMomentScaleConst A * p₁ ^ 3) =
      secondMomentScaleConst A * p₁ ^ (-3 : ℤ) := by
    rw [show p₁ ^ (3 : ℕ) = p₁ ^ (3 : ℤ) from (zpow_natCast p₁ 3).symm, mul_left_comm,
      ← zpow_add₀ hp₁_pos.ne']; norm_num
  exact mul_le_mul_of_nonneg_left (hsub.trans (hbound.trans_eq hpow)) (by positivity)

/-- For uniform fixed-cardinality `t`-subsets of an `N`-element set (`t ≤ N`), the pair
inclusion probability `p₂` satisfies `p₂ ≤ p₁ ^ 2` (interpreted as `0` when `N ≤ 1`). -/
theorem pair_le_sq_uniformBoolSubsetMeasure {t N : ℕ} (ht : t ≤ N) :
    (t : ℝ) * ((t : ℝ) - 1) / ((N : ℝ) * ((N : ℝ) - 1)) ≤ ((t : ℝ) / N) ^ 2 := by
  rcases Nat.lt_or_ge N 2 with hN | hN
  · rcases (by omega : N = 0 ∨ N = 1) with rfl | rfl <;> simp
  · have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ N from by exact_mod_cast hN]
    rw [div_pow, div_le_div_iff₀ (mul_pos hN_pos hN1_pos) (sq_pos_of_pos hN_pos)]
    have ht_le : (t : ℝ) ≤ N := by exact_mod_cast ht
    nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg t) hN_pos.le) (sub_nonneg.mpr ht_le)]

end ScalingRemark

/-! ### 3. Concrete $K_3$ Second-Moment and Variance Witness -/

section SecondMomentWitness

private lemma completeGraph_fin_three_adjMatrix_entries (i j : Fin 3) :
    ((⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ) i j = if i = j then 0 else 1 := by
  fin_cases i <;> fin_cases j <;> simp [SimpleGraph.adjMatrix_apply]

private lemma completeGraph_fin_three_adjMatrix_sq_entries (i j : Fin 3) :
    (((⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ) ^ 2) i j = if i = j then 2 else 1 := by
  rw [sq, Matrix.mul_apply, Fin.sum_univ_three]; simp_rw [completeGraph_fin_three_adjMatrix_entries]
  fin_cases i <;> fin_cases j <;> norm_num

private lemma completeGraph_fin_three_adjMatrix_cube_entries (i j : Fin 3) :
    (((⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ) ^ 3) i j = if i = j then 2 else 3 := by
  rw [pow_three, Matrix.mul_apply, Fin.sum_univ_three]
  simp_rw [← sq, completeGraph_fin_three_adjMatrix_entries,
    completeGraph_fin_three_adjMatrix_sq_entries]; fin_cases i <;> fin_cases j <;> norm_num

private lemma completeGraph_fin_three_adjMatrix_pow_four_entries (i j : Fin 3) :
    (((⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ) ^ 4) i j = if i = j then 6 else 5 := by
  rw [show ((⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ) ^ 4 =
      ((⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ) ^ 2 *
        ((⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ) ^ 2 from by rw [← pow_add],
    Matrix.mul_apply, Fin.sum_univ_three]
  simp_rw [completeGraph_fin_three_adjMatrix_sq_entries]; fin_cases i <;> fin_cases j <;> norm_num

private lemma completeGraph_fin_three_adjMatrix_pow_six_entries (i j : Fin 3) :
    (((⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ) ^ 6) i j = if i = j then 22 else 21 := by
  rw [show ((⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ) ^ 6 =
      ((⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ) ^ 3 *
        ((⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ) ^ 3 from by rw [← pow_add],
    Matrix.mul_apply, Fin.sum_univ_three]
  simp_rw [completeGraph_fin_three_adjMatrix_cube_entries]; fin_cases i <;> fin_cases j <;> norm_num

private lemma completeGraph_fin_three_traces :
    let A := ((⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ)
    (A ^ 6).trace = 66 ∧ (A ^ 2 * Matrix.diagonal (A ^ 4).diag).trace = 36 ∧
      (Matrix.diagonal (A * Matrix.diagonal (A ^ 2).diag * A).diag * A ^ 2).trace = 24 ∧
      (A ^ 3 * Matrix.diagonal (A ^ 3).diag).trace = 12 ∧ (A ^ 3).trace = 6 ∧
      ((A ⊙ (A ^ 2)) ^ 2).trace = 6 ∧ ((A ⊙ A) ^ 3).trace = 6 := by
  intro A
  have hhad1 : A ⊙ (A ^ 2) = A := by
    ext i j; dsimp only [A]; rw [Matrix.hadamard_apply]
    simp_rw [completeGraph_fin_three_adjMatrix_entries,
      completeGraph_fin_three_adjMatrix_sq_entries]; split_ifs <;> norm_num
  have hhad2 : A ⊙ A = A := by
    ext i j; dsimp only [A]; rw [Matrix.hadamard_apply]
    simp_rw [completeGraph_fin_three_adjMatrix_entries]; split_ifs <;> norm_num
  have hdiag2 : Matrix.diagonal (A ^ 2).diag = (2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext i j; dsimp only [A]; rw [Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply]
    simp_rw [Matrix.diag_apply, completeGraph_fin_three_adjMatrix_sq_entries]
    split_ifs <;> norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [A]; simp_rw [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three,
      completeGraph_fin_three_adjMatrix_pow_six_entries]; norm_num
  · dsimp only [A]; simp_rw [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal,
      Matrix.diag_apply, Fin.sum_univ_three, completeGraph_fin_three_adjMatrix_sq_entries,
      completeGraph_fin_three_adjMatrix_pow_four_entries]; norm_num
  · rw [hdiag2, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, ← sq]; dsimp only [A]
    simp_rw [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, Matrix.diag_apply,
      Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_three,
      completeGraph_fin_three_adjMatrix_sq_entries]; norm_num
  · dsimp only [A]; simp_rw [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal,
      Matrix.diag_apply, Fin.sum_univ_three, completeGraph_fin_three_adjMatrix_cube_entries]
    norm_num
  · dsimp only [A]; simp_rw [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three,
      completeGraph_fin_three_adjMatrix_cube_entries]; norm_num
  · rw [hhad1]; dsimp only [A]; simp_rw [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three,
      completeGraph_fin_three_adjMatrix_sq_entries]; norm_num
  · rw [hhad2]; dsimp only [A]; simp_rw [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three,
      completeGraph_fin_three_adjMatrix_cube_entries]; norm_num

private lemma completeGraph_fin_three_prod_moments (n : ℕ) (hn : 0 < n) :
    let G := (⊤ : SimpleGraph (Fin 3))
    let A := G.adjMatrix ℝ
    let ν := uniformBoolSubsetMeasure (Fin 3) 2 (by decide)
    unscaledSecondMomentFormula (2 / 3 : ℝ) (1 / 3 : ℝ) A = 142 / 9 ∧
      (∫ ω, (partialTraceEst 3 2 n A partialTraceProdSubset partialTraceProdProbe ω) ^ 2
          ∂(partialTraceProdMeasure (Fin 3) n ν) =
        (n : ℝ)⁻¹ * ((2 / 3 : ℝ) ^ (-6 : ℤ) * (142 / 9)) + (1 - (n : ℝ)⁻¹) * 36) ∧
      variance (partialTraceEst 3 2 n A partialTraceProdSubset partialTraceProdProbe)
        (partialTraceProdMeasure (Fin 3) n ν) =
        (n : ℝ)⁻¹ * ((2 / 3 : ℝ) ^ (-6 : ℤ) * (142 / 9) - 36) := by
  intro G A ν
  obtain ⟨ht1, ht2, ht3, ht4, ht5, ht6, ht7⟩ := completeGraph_fin_three_traces
  have hunscaled : unscaledSecondMomentFormula (2 / 3 : ℝ) (1 / 3 : ℝ) A = 142 / 9 := by
    rw [unscaledSecondMomentFormula_def, ht1, ht2, ht3, ht4, ht5, ht6, ht7]; norm_num
  have hν_law : IsPairwiseSymmSubset ν boolSubset (2 / 3 : ℝ) (1 / 3 : ℝ) := by
    simpa [Fintype.card_fin,
      show (2 : ℝ) * ((2 : ℝ) - 1) / ((3 : ℝ) * ((3 : ℝ) - 1)) = 1 / 3 by norm_num,
      show (2 : ℝ) / (3 : ℕ) = 2 / 3 by norm_num] using
      isPairwiseSymmSubset_uniformBoolSubsetMeasure (Fin 3) 2 (by decide)
  have hν_card := ae_card_boolSubset_uniformBoolSubsetMeasure (Fin 3) 2 (by decide)
  have hsq := integral_sq_partialTraceEst_eq (V := Fin 3) (by decide) (by decide) hn
    G.isSymm_adjMatrix (fun k a ↦ isPairwiseSymmSubset_partialTraceProdSubset hν_law k a)
    (fun k a ↦ ae_card_partialTraceProdSubset_eq hν_card k a)
    (iIndepFun_partialTraceProdSample_pair n ν) (fun k ↦ iIndepFun_partialTraceProdSubset ν k)
    (fun k ↦ indepFun_partialTraceProdProbe_subset ν k)
    (fun k ↦ iIndepFun_partialTraceProdProbe ν k) (fun k i ↦ hasLaw_partialTraceProdProbe ν k i)
  have hvar := variance_partialTraceEst_eq (V := Fin 3) (by decide) (by decide) hn
    G.isSymm_adjMatrix (fun k a ↦ isPairwiseSymmSubset_partialTraceProdSubset hν_law k a)
    (fun k a ↦ ae_card_partialTraceProdSubset_eq hν_card k a)
    (iIndepFun_partialTraceProdSample_pair n ν) (fun k ↦ iIndepFun_partialTraceProdSubset ν k)
    (fun k ↦ indepFun_partialTraceProdProbe_subset ν k)
    (fun k ↦ iIndepFun_partialTraceProdProbe ν k) (fun k i ↦ hasLaw_partialTraceProdProbe ν k i)
  simp only [Fintype.card_fin] at hsq hvar
  refine ⟨hunscaled, by rw [hsq, hunscaled, ht5]; norm_num, by rw [hvar, hunscaled, ht5]; norm_num⟩

/-- **Concrete $K_3$ second-moment and variance witness**: on `⊤ : SimpleGraph (Fin 3)` with
`uniformBoolSubsetMeasure (Fin 3) 2` (`p₁ = 2 / 3`, `p₂ = 1 / 3`), verifies
`unscaledSecondMomentFormula (2 / 3) (1 / 3) A = 142 / 9`, second moments `5751 / 32` (`n = 1`)
and `6903 / 64` (`n = 2`), and variances `4599 / 32` (`n = 1`) and `4599 / 64` (`n = 2`). -/
theorem completeGraph_fin_three_secondMoment_witness :
    let G := (⊤ : SimpleGraph (Fin 3))
    let A := G.adjMatrix ℝ
    let ν := uniformBoolSubsetMeasure (Fin 3) 2 (by decide)
    unscaledSecondMomentFormula (2 / 3 : ℝ) (1 / 3 : ℝ) A = 142 / 9 ∧
      (∫ ω, (partialTraceEst 3 2 1 A partialTraceProdSubset partialTraceProdProbe ω) ^ 2
          ∂(partialTraceProdMeasure (Fin 3) 1 ν) = 5751 / 32) ∧
      variance (partialTraceEst 3 2 1 A partialTraceProdSubset partialTraceProdProbe)
        (partialTraceProdMeasure (Fin 3) 1 ν) = 4599 / 32 ∧
      (∫ ω, (partialTraceEst 3 2 2 A partialTraceProdSubset partialTraceProdProbe ω) ^ 2
          ∂(partialTraceProdMeasure (Fin 3) 2 ν) = 6903 / 64) ∧
      variance (partialTraceEst 3 2 2 A partialTraceProdSubset partialTraceProdProbe)
        (partialTraceProdMeasure (Fin 3) 2 ν) = 4599 / 64 := by
  have h1 := completeGraph_fin_three_prod_moments 1 (by decide)
  have h2 := completeGraph_fin_three_prod_moments 2 (by decide)
  exact ⟨h1.1, by rw [h1.2.1]; norm_num, by rw [h1.2.2]; norm_num,
    by rw [h2.2.1]; norm_num, by rw [h2.2.2]; norm_num⟩

/-- **Concrete $K_3$ second-moment discrepancy witness**: on `⊤ : SimpleGraph (Fin 3)` with
`uniformBoolSubsetMeasure (Fin 3) 2` (`p₁ = 2 / 3`, `p₂ = 1 / 3`), confirms the diagonal
fourth-degree trace inequality (`24 ≠ 36`) and the separation between the normalized second moment
and the unscaled/collapsed expressions. -/
theorem completeGraph_fin_three_secondMoment_erratum_witness :
    let G := (⊤ : SimpleGraph (Fin 3))
    let A := G.adjMatrix ℝ
    let ν := uniformBoolSubsetMeasure (Fin 3) 2 (by decide)
    let p₁ : ℝ := 2 / 3
    let p₂ : ℝ := 1 / 3
    (Matrix.diagonal (A * Matrix.diagonal (A ^ 2).diag * A).diag * A ^ 2).trace ≠
        (A ^ 2 * Matrix.diagonal (A ^ 4).diag).trace ∧
      (p₂ ^ 2 * (A ^ 6).trace + 2 * p₂ * (p₁ - p₂) * (A ^ 2 * Matrix.diagonal (A ^ 4).diag).trace +
          (p₁ - p₂) ^ 2 *
            (Matrix.diagonal (A * Matrix.diagonal (A ^ 2).diag * A).diag * A ^ 2).trace) ≠
        (p₂ ^ 2 * (A ^ 6).trace +
          (p₁ ^ 2 - p₂ ^ 2) * (A ^ 2 * Matrix.diagonal (A ^ 4).diag).trace) ∧
      (∫ ω, (partialTraceEst 3 2 1 A partialTraceProdSubset partialTraceProdProbe ω) ^ 2
          ∂(partialTraceProdMeasure (Fin 3) 1 ν)) ≠
        unscaledSecondMomentFormula p₁ p₂ A := by
  intro G A ν p₁ p₂
  obtain ⟨ht1, ht2, ht3, _, _, _, _⟩ := completeGraph_fin_three_traces
  have hw := completeGraph_fin_three_secondMoment_witness
  refine ⟨?_, ?_, ?_⟩
  · rw [ht3, ht2]; norm_num
  · rw [ht1, ht2, ht3]; norm_num [p₁, p₂]
  · rw [hw.2.1, hw.1]; norm_num

end SecondMomentWitness

end Papers.arxiv_2606_22629
