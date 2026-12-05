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

public import Papers.arxiv_2606_22629.SecondMoment
public import Papers.arxiv_2606_22629.SubGaussianMoment

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Sample Complexity of the Partial-Trace Triangle Estimator

Formalizes the concentration inequalities and $(\varepsilon, \delta)$ sample-complexity bounds for
the asynchronous partial-trace estimator of $\mathrm{Tr}(\mathbf{A}^3)$ and graph triangle counts
from Soumyadip Ghosh, Lior Horesh, Vasileios Kalantzis, Yingdong Lu, Tomasz Nowicki, and Shashanka
Ubaru, *Counting Triangles of Graphs via Randomized Trace Estimation with Incomplete Matrix-Vector
Products* (`arXiv:2606.22629v1`, compiled text of
`Triangle_Counting_submission.tex` strictly before `\end{document}`,
Section 3.3, lines 710–844):

1. **Three-step walk entry sum and almost-sure boundedness**:
   defines `partialTraceAbsEntrySum`, establishes nonnegativity, vanishing at `0`, strict
   positivity for nonzero symmetric matrices (`partialTraceAbsEntrySum_pos_of_isSymm_ne_zero`), and
   almost-sure boundedness `|partialTraceSample A T₁ T₂ T₃ x ω| ≤ partialTraceAbsEntrySum A` under
   Rademacher probing coordinates (`ae_abs_partialTraceSample_le_of_rademacher`).
2. **Unconditional Hoeffding tail and repaired sample complexity**:
   proves the Hoeffding tail bound `measureReal_abs_partialTraceEstByProb_sub_trace_ge_le`, the
   repaired $O(p_1^{-6} \varepsilon^{-2} \log(2/\delta))$ guarantee
   `measureReal_abs_partialTraceEstByProb_sub_trace_le_ge_delta`, its $\log(\delta^{-1})$
   specialization for $0 < \delta \le 1/2$
   (`measureReal_abs_partialTraceEstByProb_sub_trace_le_ge_delta_of_le_half`), the zero-matrix
   identity `measureReal_abs_partialTraceEstByProb_sub_trace_eq_one_of_zero`, the fixed-cardinality
   guarantee `measureReal_abs_partialTraceEst_sub_trace_le_ge_delta`, and the $(1/6)$-rescaled
   clique bound `measureReal_abs_one_sixth_partialTraceEst_sub_card_cliqueFinset_le_ge_delta`.
3. **Variance-improved $O(p_1^{-3})$ Bernstein sample complexity**:
   combines `secondMomentScaleConst` with two-sided Bernstein concentration to prove
   `measureReal_abs_partialTraceEstByProb_sub_trace_ge_le_bernstein`, the
   $O(p_1^{-3}(\varepsilon^{-2} + \varepsilon^{-1})\log(2/\delta))$ guarantee
   `measureReal_abs_partialTraceEstByProb_sub_trace_le_ge_delta_bernstein` for $0 < p_1 \le 1$ and
   $0 \le p_2 \le p_1^2$, and the fixed-cardinality companion
   `measureReal_abs_partialTraceEst_sub_trace_le_ge_delta_bernstein` via
   `pair_le_sq_uniformBoolSubsetMeasure`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2606_22629.partialTraceAbsEntrySum`,
  `Papers.arxiv_2606_22629.partialTraceAbsEntrySum_def`,
  `Papers.arxiv_2606_22629.partialTraceAbsEntrySum_nonneg`,
  `Papers.arxiv_2606_22629.partialTraceAbsEntrySum_zero`,
  `Papers.arxiv_2606_22629.partialTraceAbsEntrySum_pos_of_isSymm_ne_zero`,
  `Papers.arxiv_2606_22629.ae_abs_partialTraceSample_le_of_rademacher`.
- `Papers.arxiv_2606_22629.measureReal_abs_partialTraceEstByProb_sub_trace_ge_le`,
  `Papers.arxiv_2606_22629.measureReal_abs_partialTraceEstByProb_sub_trace_le_ge_delta`,
  `measureReal_abs_partialTraceEstByProb_sub_trace_le_ge_delta_of_le_half`,
  `Papers.arxiv_2606_22629.measureReal_abs_partialTraceEstByProb_sub_trace_eq_one_of_zero`,
  `Papers.arxiv_2606_22629.measureReal_abs_partialTraceEst_sub_trace_le_ge_delta`,
  `measureReal_abs_one_sixth_partialTraceEst_sub_card_cliqueFinset_le_ge_delta`
  (in `namespace Papers.arxiv_2606_22629`).
- `Papers.arxiv_2606_22629.measureReal_abs_partialTraceEstByProb_sub_trace_ge_le_bernstein`,
  `Papers.arxiv_2606_22629.measureReal_abs_partialTraceEstByProb_sub_trace_le_ge_delta_bernstein`,
  `Papers.arxiv_2606_22629.measureReal_abs_partialTraceEst_sub_trace_le_ge_delta_bernstein`.

## Source correspondence

Corresponds to `Triangle_Counting_submission.tex`
(`arXiv:2606.22629v1`, Section 3.3, `lines 710–844`, `\label{pro:sample_complexity}` and
`\label{eqn:sample_complexity}`).

## Formalization Notes

In `arXiv:2606.22629v1` Section 3.3 (`\label{pro:sample_complexity}`, `lines 715–723` and
`lines 832–842`):
1. Proposition 2 writes $n_0 = C p_1^6 \varepsilon^{-2} \log(\delta^{-1})$ with $+6$ instead of a
   negative exponent on $p_1$: rescaling each bounded sample by $p_1^{-3}$ yields the unconditional
   $O(p_1^{-6} \varepsilon^{-2} \log(2/\delta))$ Hoeffding bound
   (`measureReal_abs_partialTraceEstByProb_sub_trace_le_ge_delta`), while incorporating the
   $O(p_1^3)$ second-moment bound from Section 3.2 via Bernstein concentration yields the
   variance-improved $O(p_1^{-3}(\varepsilon^{-2} + \varepsilon^{-1})\log(2/\delta))$ bound
   (`measureReal_abs_partialTraceEstByProb_sub_trace_le_ge_delta_bernstein`).
2. Bounding both upper and lower deviation tails by $\delta / 2$ (`lines 836, 840`) yields
   $\log(2/\delta)$ for general $\delta > 0$, specializing to $O(\log(\delta^{-1}))$ when
   $0 < \delta \le 1/2$
   (`measureReal_abs_partialTraceEstByProb_sub_trace_le_ge_delta_of_le_half`),
   whereas $\log(\delta^{-1}) \to 0$ as $\delta \to 1^-$.
-/

public section

namespace Papers.arxiv_2606_22629

open Filter MeasureTheory ProbabilityTheory Set SimpleGraph
open scoped BigOperators Matrix unitInterval

/-! ### 1. Entry Sum and Almost-Sure Sample Boundedness -/

section EntrySumAndBoundedness

/-- Sum of absolute three-step walk products `∑ i, ∑ j, ∑ k, ∑ l, |A i j * A j k * A k l|`,
providing a uniform deterministic upper bound on `|partialTraceQuadForm A S₁ S₂ S₃ x|` for
`[-1, 1]`-valued probing vectors `x`. -/
noncomputable def partialTraceAbsEntrySum {V : Type*} [Fintype V] (A : Matrix V V ℝ) : ℝ :=
  ∑ i : V, ∑ j : V, ∑ k : V, ∑ l : V, |A i j * A j k * A k l|

/-- Definitional expansion of `partialTraceAbsEntrySum`. -/
theorem partialTraceAbsEntrySum_def {V : Type*} [Fintype V] (A : Matrix V V ℝ) :
    partialTraceAbsEntrySum A =
      ∑ i : V, ∑ j : V, ∑ k : V, ∑ l : V, |A i j * A j k * A k l| := by rfl

/-- `partialTraceAbsEntrySum A` is nonnegative for every `A`. -/
theorem partialTraceAbsEntrySum_nonneg {V : Type*} [Fintype V] (A : Matrix V V ℝ) :
    0 ≤ partialTraceAbsEntrySum A := by rw [partialTraceAbsEntrySum_def]; positivity

/-- `partialTraceAbsEntrySum` vanishes on the zero matrix. -/
@[simp, grind =]
theorem partialTraceAbsEntrySum_zero {V : Type*} [Fintype V] :
    partialTraceAbsEntrySum (0 : Matrix V V ℝ) = 0 := by simp [partialTraceAbsEntrySum_def]

/-- If `A` is symmetric and nonzero, `0 < partialTraceAbsEntrySum A` since any nonzero entry
`A i j ≠ 0` contributes `|A i j * A j i * A i j| = |A i j| ^ 3 > 0`. -/
theorem partialTraceAbsEntrySum_pos_of_isSymm_ne_zero {V : Type*} [Fintype V]
    {A : Matrix V V ℝ} (hA : A.IsSymm) (hne : A ≠ 0) : 0 < partialTraceAbsEntrySum A := by
  have ⟨i, j, hij⟩ : ∃ i j : V, A i j ≠ 0 := by by_contra! hzero; exact hne (Matrix.ext hzero)
  have hji : A j i = A i j := by simpa [Matrix.IsSymm] using congr_fun (congr_fun hA i) j
  have hpos : 0 < |A i j * A j i * A i j| := by
    rw [hji]; exact abs_pos.mpr (mul_ne_zero (mul_ne_zero hij hij) hij)
  refine hpos.trans_le ?_
  rw [partialTraceAbsEntrySum_def]
  calc |A i j * A j i * A i j|
      ≤ ∑ l : V, |A i j * A j i * A i l| :=
        Finset.single_le_sum (f := fun l ↦ |A i j * A j i * A i l|) (fun _ _ ↦ abs_nonneg _)
          (Finset.mem_univ j)
    _ ≤ ∑ k : V, ∑ l : V, |A i j * A j k * A k l| :=
        Finset.single_le_sum (f := fun k ↦ ∑ l : V, |A i j * A j k * A k l|)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
    _ ≤ ∑ j' : V, ∑ k : V, ∑ l : V, |A i j' * A j' k * A k l| :=
        Finset.single_le_sum (f := fun j' ↦ ∑ k : V, ∑ l : V, |A i j' * A j' k * A k l|)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
          (Finset.mem_univ j)
    _ ≤ ∑ i' : V, ∑ j' : V, ∑ k : V, ∑ l : V, |A i' j' * A j' k * A k l| :=
        Finset.single_le_sum
          (f := fun i' ↦ ∑ j' : V, ∑ k : V, ∑ l : V, |A i' j' * A j' k * A k l|)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
            Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
          (Finset.mem_univ i)

/-- Whenever every coordinate `x i` has the Rademacher law under `μ`,
`|partialTraceSample A T₁ T₂ T₃ x ω| ≤ partialTraceAbsEntrySum A` holds `μ`-almost everywhere. -/
theorem ae_abs_partialTraceSample_le_of_rademacher {V Ω : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace Ω] {μ : Measure Ω} (A : Matrix V V ℝ) (T₁ T₂ T₃ : Ω → Finset V)
    {x : V → Ω → ℝ} (hx_law : ∀ i, HasLaw (x i) TauCeti.Probability.rademacherMeasure μ) :
    ∀ᵐ ω ∂μ, |partialTraceSample A T₁ T₂ T₃ x ω| ≤ partialTraceAbsEntrySum A := by
  have hae : ∀ᵐ ω ∂μ, ∀ i : V, x i ω = 1 ∨ x i ω = -1 := ae_all_iff.mpr fun i ↦
    TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure (hx_law i).map_eq
  refine hae.mono fun ω hω ↦ ?_
  rw [partialTraceSample_apply, partialTraceAbsEntrySum_def]
  exact abs_partialTraceQuadForm_le A (T₁ ω) (T₂ ω) (T₃ ω) fun i ↦ by
    rcases hω i with h | h <;> simp [h]

end EntrySumAndBoundedness

/-! ### 2. Unconditional Hoeffding Tail and Repaired Sample Complexity -/

section HoeffdingSampleComplexity

private noncomputable def scaledSample {V Ω : Type*} [Fintype V] [DecidableEq V]
    (p₁ : ℝ) {n : ℕ} (A : Matrix V V ℝ) (T_samp : Fin n → Fin 3 → Ω → Finset V)
    (x : Fin n → V → Ω → ℝ) (k : Fin n) (ω : Ω) : ℝ :=
  p₁ ^ (-3 : ℤ) * partialTraceSample A (T_samp k 0) (T_samp k 1) (T_samp k 2) (x k) ω

private lemma partialTraceEstByProb_eq_avg_scaledSample {V Ω : Type*} [Fintype V] [DecidableEq V]
    (p₁ : ℝ) (n : ℕ) (A : Matrix V V ℝ) (T_samp : Fin n → Fin 3 → Ω → Finset V)
    (x : Fin n → V → Ω → ℝ) (ω : Ω) :
    partialTraceEstByProb p₁ n A T_samp x ω =
      (n : ℝ)⁻¹ * ∑ k : Fin n, scaledSample p₁ A T_samp x k ω := by
  rw [partialTraceEstByProb_apply, mul_inv, mul_assoc, Finset.mul_sum]; congr 1

private lemma measurable_scaledQuadForm_prod {V : Type*} [Fintype V] [DecidableEq V]
    (p₁ : ℝ) (A : Matrix V V ℝ) :
    Measurable (fun q : (V → ℝ) × (Fin 3 → Finset V) ↦
      p₁ ^ (-3 : ℤ) * partialTraceQuadForm A (q.2 0) (q.2 1) (q.2 2) q.1) := by
  have hsub (a : Fin 3) : Measurable (fun q : (V → ℝ) × (Fin 3 → Finset V) ↦ q.2 a) :=
    (measurable_pi_apply a).comp measurable_snd
  have hm := measurable_partialTraceSample A (hsub 0) (hsub 1) (hsub 2)
    (fun i ↦ (measurable_pi_apply i).comp measurable_fst)
  rw [partialTraceSample_def] at hm
  exact measurable_const.mul hm

private lemma iIndepFun_scaledSample {V Ω : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace Ω]
    {μ : Measure Ω} (p₁ : ℝ) {n : ℕ} (A : Matrix V V ℝ)
    {T_samp : Fin n → Fin 3 → Ω → Finset V} {x : Fin n → V → Ω → ℝ}
    (h_samp_ind : iIndepFun (fun k ω ↦ (fun i ↦ x k i ω, fun a ↦ T_samp k a ω)) μ) :
    iIndepFun (scaledSample p₁ A T_samp x) μ :=
  (h_samp_ind.comp (fun _ ↦ _) (fun _ ↦ measurable_scaledQuadForm_prod p₁ A)).congr
    fun k ↦ Eventually.of_forall fun ω ↦ by simp [scaledSample]

private lemma aemeasurable_scaledSample {V Ω : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace Ω] {μ : Measure Ω} {p₁ p₂ : ℝ} {n : ℕ} (A : Matrix V V ℝ)
    {T_samp : Fin n → Fin 3 → Ω → Finset V} {x : Fin n → V → Ω → ℝ}
    (hT : ∀ k a, IsPairwiseSymmSubset μ (T_samp k a) p₁ p₂)
    (hx_law : ∀ k i, HasLaw (x k i) TauCeti.Probability.rademacherMeasure μ) (k : Fin n) :
    AEMeasurable (scaledSample p₁ A T_samp x k) μ := by
  have hq : AEMeasurable (fun ω ↦ (fun i ↦ x k i ω, fun a ↦ T_samp k a ω)) μ :=
    (aemeasurable_pi_iff.mpr fun i ↦ (hx_law k i).aemeasurable).prodMk
      (aemeasurable_pi_iff.mpr fun a ↦ (hT k a).measurable.aemeasurable)
  exact ((measurable_scaledQuadForm_prod p₁ A).comp_aemeasurable hq).congr
    (Eventually.of_forall fun ω ↦ by simp [scaledSample])

private lemma integral_scaledSample_eq {V Ω : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace Ω] {μ : Measure Ω} {p₁ p₂ : ℝ} (hp₁ : p₁ ≠ 0) {n : ℕ} (A : Matrix V V ℝ)
    {T_samp : Fin n → Fin 3 → Ω → Finset V} {x : Fin n → V → Ω → ℝ}
    (hT : ∀ k a, IsPairwiseSymmSubset μ (T_samp k a) p₁ p₂) (hT_ind : ∀ k, iIndepFun (T_samp k) μ)
    (hxT_ind : ∀ k, IndepFun (fun ω i ↦ x k i ω) (fun ω a ↦ T_samp k a ω) μ)
    (hx_ind : ∀ k, iIndepFun (x k) μ)
    (hx_law : ∀ k i, HasLaw (x k i) TauCeti.Probability.rademacherMeasure μ) (k : Fin n) :
    ∫ ω, scaledSample p₁ A T_samp x k ω ∂μ = (A ^ 3).trace := by
  simp only [scaledSample]
  rw [integral_const_mul,
    integral_partialTraceSample_eq A (hT k) (hT_ind k) (hxT_ind k) (hx_ind k) (hx_law k),
    zpow_neg, zpow_ofNat, inv_mul_cancel_left₀ (pow_ne_zero 3 hp₁)]

private lemma ae_abs_scaledSample_le {V Ω : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace Ω] {μ : Measure Ω} {p₁ : ℝ} (hp₁ : 0 ≤ p₁) {n : ℕ}
    (A : Matrix V V ℝ) (T_samp : Fin n → Fin 3 → Ω → Finset V) {x : Fin n → V → Ω → ℝ}
    (hx_law : ∀ k i, HasLaw (x k i) TauCeti.Probability.rademacherMeasure μ) (k : Fin n) :
    ∀ᵐ ω ∂μ, |scaledSample p₁ A T_samp x k ω| ≤ p₁ ^ (-3 : ℤ) * partialTraceAbsEntrySum A := by
  refine (ae_abs_partialTraceSample_le_of_rademacher A (T_samp k 0) (T_samp k 1) (T_samp k 2)
    (hx_law k)).mono fun ω hω ↦ ?_
  rw [scaledSample, abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left hω (by positivity)

/-- **Two-sided Hoeffding tail bound for `partialTraceEstByProb`**: for `0 < n`, `0 < p₁`,
nonzero symmetric `A`, independent samples across `k : Fin n`, and per-sample independent
pairwise-symmetric row selections and Rademacher probes, for every `0 ≤ ε`,
`μ.real {ω | ε ≤ |partialTraceEstByProb p₁ n A T_samp x ω - (A ^ 3).trace|} ≤`
`2 * exp (-((n : ℝ) * p₁ ^ 6 * ε ^ 2) / (2 * partialTraceAbsEntrySum A ^ 2))`. -/
theorem measureReal_abs_partialTraceEstByProb_sub_trace_ge_le
    {V Ω : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace Ω] {μ : Measure Ω}
    {p₁ p₂ : ℝ} {n : ℕ} (hn : 0 < n) (hp₁ : 0 < p₁) {A : Matrix V V ℝ} (hA : A.IsSymm) (hne : A ≠ 0)
    {T_samp : Fin n → Fin 3 → Ω → Finset V} {x : Fin n → V → Ω → ℝ}
    (hT : ∀ k a, IsPairwiseSymmSubset μ (T_samp k a) p₁ p₂)
    (h_samp_ind : iIndepFun (fun k ω ↦ (fun i ↦ x k i ω, fun a ↦ T_samp k a ω)) μ)
    (hT_ind : ∀ k, iIndepFun (T_samp k) μ)
    (hxT_ind : ∀ k, IndepFun (fun ω i ↦ x k i ω) (fun ω a ↦ T_samp k a ω) μ)
    (hx_ind : ∀ k, iIndepFun (x k) μ)
    (hx_law : ∀ k i, HasLaw (x k i) TauCeti.Probability.rademacherMeasure μ)
    {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ |partialTraceEstByProb p₁ n A T_samp x ω - (A ^ 3).trace|} ≤
      2 * Real.exp (-((n : ℝ) * p₁ ^ 6 * ε ^ 2) / (2 * partialTraceAbsEntrySum A ^ 2)) := by
  have hsum_pos : 0 < partialTraceAbsEntrySum A :=
    partialTraceAbsEntrySum_pos_of_isSymm_ne_zero hA hne
  have hB : 0 < p₁ ^ (-3 : ℤ) * partialTraceAbsEntrySum A := by positivity
  have htail := measureReal_abs_avg_sub_integral_ge_le_hoeffding hn
    (iIndepFun_scaledSample p₁ A h_samp_ind) (aemeasurable_scaledSample A hT hx_law)
    (integral_scaledSample_eq hp₁.ne' A hT hT_ind hxT_ind hx_ind hx_law)
    hB (ae_abs_scaledSample_le hp₁.le A T_samp hx_law) hε
  simp_rw [← partialTraceEstByProb_eq_avg_scaledSample] at htail
  have hexp : -((n : ℝ) * ε ^ 2) / (2 * (p₁ ^ (-3 : ℤ) * partialTraceAbsEntrySum A) ^ 2) =
      -((n : ℝ) * p₁ ^ 6 * ε ^ 2) / (2 * partialTraceAbsEntrySum A ^ 2) := by
    have hp1_ne : p₁ ≠ 0 := hp₁.ne'
    have hs_ne : partialTraceAbsEntrySum A ≠ 0 := hsum_pos.ne'
    rw [zpow_neg, zpow_ofNat]; field_simp [hp1_ne, hs_ne]
  rwa [hexp] at htail

/-- **Unconditional Hoeffding $(\varepsilon, \delta)$ sample complexity for
`partialTraceEstByProb`**: for `0 < n`, `0 < p₁`, nonzero symmetric `A`, `0 < ε`, and `0 < δ`,
whenever `(2 * partialTraceAbsEntrySum A ^ 2) * p₁ ^ (-6 : ℤ) * ε ^ (-2 : ℤ) * log (2 / δ) ≤ n`,
`μ.real {ω | |partialTraceEstByProb p₁ n A T_samp x ω - (A ^ 3).trace| ≤ ε} ≥ 1 - δ`. -/
theorem measureReal_abs_partialTraceEstByProb_sub_trace_le_ge_delta
    {V Ω : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace Ω] {μ : Measure Ω}
    {p₁ p₂ : ℝ} {n : ℕ} (hn : 0 < n) (hp₁ : 0 < p₁) {A : Matrix V V ℝ} (hA : A.IsSymm) (hne : A ≠ 0)
    {T_samp : Fin n → Fin 3 → Ω → Finset V} {x : Fin n → V → Ω → ℝ}
    (hT : ∀ k a, IsPairwiseSymmSubset μ (T_samp k a) p₁ p₂)
    (h_samp_ind : iIndepFun (fun k ω ↦ (fun i ↦ x k i ω, fun a ↦ T_samp k a ω)) μ)
    (hT_ind : ∀ k, iIndepFun (T_samp k) μ)
    (hxT_ind : ∀ k, IndepFun (fun ω i ↦ x k i ω) (fun ω a ↦ T_samp k a ω) μ)
    (hx_ind : ∀ k, iIndepFun (x k) μ)
    (hx_law : ∀ k i, HasLaw (x k i) TauCeti.Probability.rademacherMeasure μ)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hn_bound : (2 * partialTraceAbsEntrySum A ^ 2) * p₁ ^ (-6 : ℤ) * ε ^ (-2 : ℤ) *
      Real.log (2 / δ) ≤ (n : ℝ)) :
    μ.real {ω | |partialTraceEstByProb p₁ n A T_samp x ω - (A ^ 3).trace| ≤ ε} ≥ 1 - δ := by
  have hsum_pos : 0 < partialTraceAbsEntrySum A :=
    partialTraceAbsEntrySum_pos_of_isSymm_ne_zero hA hne
  have hB : 0 < p₁ ^ (-3 : ℤ) * partialTraceAbsEntrySum A := by positivity
  have hn_hoeff : (2 * (p₁ ^ (-3 : ℤ) * partialTraceAbsEntrySum A) ^ 2 / ε ^ 2) *
      Real.log (2 / δ) ≤ (n : ℝ) := by
    refine le_trans (le_of_eq ?_) hn_bound
    have hp1_ne : p₁ ≠ 0 := hp₁.ne'
    have hεne : ε ≠ 0 := hε.ne'
    simp only [zpow_neg, zpow_ofNat]; field_simp [hp1_ne, hεne]
  have hres := measureReal_abs_avg_sub_integral_le_ge_delta_hoeffding hn
    (iIndepFun_scaledSample p₁ A h_samp_ind) (aemeasurable_scaledSample A hT hx_law)
    (integral_scaledSample_eq hp₁.ne' A hT hT_ind hxT_ind hx_ind hx_law)
    hB (ae_abs_scaledSample_le hp₁.le A T_samp hx_law) hε hδ hn_hoeff
  simpa only [← partialTraceEstByProb_eq_avg_scaledSample] using hres

/-- **Hoeffding $(\varepsilon, \delta)$ sample complexity in `log (δ⁻¹)` form (`0 < δ ≤ 1 / 2`)**:
for `0 < δ ≤ 1 / 2`, `log (2 / δ) ≤ 2 * log (δ⁻¹)`, so
`(4 * partialTraceAbsEntrySum A ^ 2) * p₁ ^ (-6 : ℤ) * ε ^ (-2 : ℤ) * log (δ⁻¹) ≤ n` suffices for
`μ.real {ω | |partialTraceEstByProb p₁ n A T_samp x ω - (A ^ 3).trace| ≤ ε} ≥ 1 - δ`. -/
theorem measureReal_abs_partialTraceEstByProb_sub_trace_le_ge_delta_of_le_half
    {V Ω : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace Ω] {μ : Measure Ω}
    {p₁ p₂ : ℝ} {n : ℕ} (hn : 0 < n) (hp₁ : 0 < p₁) {A : Matrix V V ℝ} (hA : A.IsSymm) (hne : A ≠ 0)
    {T_samp : Fin n → Fin 3 → Ω → Finset V} {x : Fin n → V → Ω → ℝ}
    (hT : ∀ k a, IsPairwiseSymmSubset μ (T_samp k a) p₁ p₂)
    (h_samp_ind : iIndepFun (fun k ω ↦ (fun i ↦ x k i ω, fun a ↦ T_samp k a ω)) μ)
    (hT_ind : ∀ k, iIndepFun (T_samp k) μ)
    (hxT_ind : ∀ k, IndepFun (fun ω i ↦ x k i ω) (fun ω a ↦ T_samp k a ω) μ)
    (hx_ind : ∀ k, iIndepFun (x k) μ)
    (hx_law : ∀ k i, HasLaw (x k i) TauCeti.Probability.rademacherMeasure μ)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hδle : δ ≤ 1 / 2)
    (hn_bound : (4 * partialTraceAbsEntrySum A ^ 2) * p₁ ^ (-6 : ℤ) * ε ^ (-2 : ℤ) *
      Real.log δ⁻¹ ≤ (n : ℝ)) :
    μ.real {ω | |partialTraceEstByProb p₁ n A T_samp x ω - (A ^ 3).trace| ≤ ε} ≥ 1 - δ := by
  have htwo_le_inv : (2 : ℝ) ≤ δ⁻¹ := by
    have hinv := inv_anti₀ hδ hδle; norm_num at hinv; exact hinv
  have hdiv_le_sq : 2 / δ ≤ (δ⁻¹) ^ 2 := by
    rw [div_eq_mul_inv, sq]; exact mul_le_mul_of_nonneg_right htwo_le_inv (inv_nonneg.mpr hδ.le)
  have hlog : Real.log (2 / δ) ≤ 2 * Real.log δ⁻¹ := by
    calc Real.log (2 / δ) ≤ Real.log ((δ⁻¹) ^ 2) := Real.log_le_log (by positivity) hdiv_le_sq
      _ = 2 * Real.log δ⁻¹ := by rw [Real.log_pow]; norm_num
  have hn_bound' : (2 * partialTraceAbsEntrySum A ^ 2) * p₁ ^ (-6 : ℤ) * ε ^ (-2 : ℤ) *
      Real.log (2 / δ) ≤ (n : ℝ) := by
    calc (2 * partialTraceAbsEntrySum A ^ 2) * p₁ ^ (-6 : ℤ) * ε ^ (-2 : ℤ) * Real.log (2 / δ)
        ≤ (2 * partialTraceAbsEntrySum A ^ 2) * p₁ ^ (-6 : ℤ) * ε ^ (-2 : ℤ) *
            (2 * Real.log δ⁻¹) := mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = (4 * partialTraceAbsEntrySum A ^ 2) * p₁ ^ (-6 : ℤ) * ε ^ (-2 : ℤ) *
            Real.log δ⁻¹ := by ring
      _ ≤ (n : ℝ) := hn_bound
  exact measureReal_abs_partialTraceEstByProb_sub_trace_le_ge_delta hn hp₁ hA hne hT h_samp_ind
    hT_ind hxT_ind hx_ind hx_law hε hδ hn_bound'

/-- For the zero matrix `0 : Matrix V V ℝ` and any `0 < ε` on a probability space,
`partialTraceEstByProb` achieves error at most `ε` with exact probability `1`. -/
theorem measureReal_abs_partialTraceEstByProb_sub_trace_eq_one_of_zero
    {V Ω : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (p₁ : ℝ) (n : ℕ)
    (T_samp : Fin n → Fin 3 → Ω → Finset V) (x : Fin n → V → Ω → ℝ) {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | |partialTraceEstByProb p₁ n (0 : Matrix V V ℝ) T_samp x ω -
      ((0 : Matrix V V ℝ) ^ 3).trace| ≤ ε} = 1 := by
  have hset : {ω | |partialTraceEstByProb p₁ n (0 : Matrix V V ℝ) T_samp x ω -
      ((0 : Matrix V V ℝ) ^ 3).trace| ≤ ε} = Set.univ := by ext ω; simp [hε.le]
  rw [hset, probReal_univ]

/-- **Fixed-cardinality Hoeffding $(\varepsilon, \delta)$ sample complexity for `partialTraceEst`**:
for `1 ≤ t_card ≤ Fintype.card V`, `0 < n`, nonzero symmetric `A`, `0 < ε`, and `0 < δ`, whenever
`(2 * partialTraceAbsEntrySum A ^ 2) * ((Fintype.card V : ℝ) / t_card) ^ 6 * ε ^ (-2 : ℤ) *`
`log (2 / δ) ≤ n`,
`μ.real {ω | |partialTraceEst (Fintype.card V) t_card n A T_samp x ω - (A ^ 3).trace| ≤ ε} ≥`
`1 - δ`. -/
theorem measureReal_abs_partialTraceEst_sub_trace_le_ge_delta
    {V Ω : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace Ω] {μ : Measure Ω}
    {t_card n : ℕ} {p₁ p₂ : ℝ} (ht_pos : 1 ≤ t_card) (ht_le : t_card ≤ Fintype.card V) (hn : 0 < n)
    {A : Matrix V V ℝ} (hA : A.IsSymm) (hne : A ≠ 0)
    {T_samp : Fin n → Fin 3 → Ω → Finset V} {x : Fin n → V → Ω → ℝ}
    (hT : ∀ k a, IsPairwiseSymmSubset μ (T_samp k a) p₁ p₂)
    (hcard : ∀ k a, ∀ᵐ ω ∂μ, (T_samp k a ω).card = t_card)
    (h_samp_ind : iIndepFun (fun k ω ↦ (fun i ↦ x k i ω, fun a ↦ T_samp k a ω)) μ)
    (hT_ind : ∀ k, iIndepFun (T_samp k) μ)
    (hxT_ind : ∀ k, IndepFun (fun ω i ↦ x k i ω) (fun ω a ↦ T_samp k a ω) μ)
    (hx_ind : ∀ k, iIndepFun (x k) μ)
    (hx_law : ∀ k i, HasLaw (x k i) TauCeti.Probability.rademacherMeasure μ)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hn_bound : (2 * partialTraceAbsEntrySum A ^ 2) * ((Fintype.card V : ℝ) / t_card) ^ 6 *
      ε ^ (-2 : ℤ) * Real.log (2 / δ) ≤ (n : ℝ)) :
    μ.real {ω | |partialTraceEst (Fintype.card V) t_card n A T_samp x ω -
      (A ^ 3).trace| ≤ ε} ≥ 1 - δ := by
  have : Nonempty V := Fintype.card_pos_iff.mp (lt_of_lt_of_le ht_pos ht_le)
  have : IsProbabilityMeasure μ := h_samp_ind.isProbabilityMeasure
  have hp1_eq : p₁ = (t_card : ℝ) / Fintype.card V :=
    (hT ⟨0, hn⟩ 0).single_eq_card_div (hcard ⟨0, hn⟩ 0)
  have ht_rpos : (0 : ℝ) < t_card := by exact_mod_cast ht_pos
  have hN_rpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hp1_pos : 0 < p₁ := by rw [hp1_eq]; positivity
  have hp1_zpow : p₁ ^ (-6 : ℤ) = ((Fintype.card V : ℝ) / t_card) ^ 6 := by
    rw [hp1_eq, zpow_neg, zpow_ofNat, ← inv_pow, inv_div]
  simp_rw [partialTraceEst_eq_partialTraceEstByProb Fintype.card_ne_zero (by omega) hp1_eq]
  exact measureReal_abs_partialTraceEstByProb_sub_trace_le_ge_delta hn hp1_pos hA hne hT
    h_samp_ind hT_ind hxT_ind hx_ind hx_law hε hδ (by rwa [hp1_zpow])

/-- **Triangle-count $(\varepsilon, \delta)$ sample complexity for `(1 / 6) * partialTraceEst`**:
for `G : SimpleGraph V` with `G.adjMatrix ℝ ≠ 0`, `1 ≤ t_card ≤ Fintype.card V`, `0 < n`,
`0 < ε`, and `0 < δ`, whenever
`((1 / 18 : ℝ) * partialTraceAbsEntrySum (G.adjMatrix ℝ) ^ 2) *`
`((Fintype.card V : ℝ) / t_card) ^ 6 * ε ^ (-2 : ℤ) * log (2 / δ) ≤ n`,
`(1 / 6) * partialTraceEst` approximates `((G.cliqueFinset 3).card : ℝ)` within `ε` with
probability at least `1 - δ`. -/
theorem measureReal_abs_one_sixth_partialTraceEst_sub_card_cliqueFinset_le_ge_delta
    {V Ω : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    [MeasurableSpace Ω] {μ : Measure Ω} {t_card n : ℕ} {p₁ p₂ : ℝ}
    (ht_pos : 1 ≤ t_card) (ht_le : t_card ≤ Fintype.card V) (hn : 0 < n)
    (hG : G.adjMatrix ℝ ≠ 0) {T_samp : Fin n → Fin 3 → Ω → Finset V} {x : Fin n → V → Ω → ℝ}
    (hT : ∀ k a, IsPairwiseSymmSubset μ (T_samp k a) p₁ p₂)
    (hcard : ∀ k a, ∀ᵐ ω ∂μ, (T_samp k a ω).card = t_card)
    (h_samp_ind : iIndepFun (fun k ω ↦ (fun i ↦ x k i ω, fun a ↦ T_samp k a ω)) μ)
    (hT_ind : ∀ k, iIndepFun (T_samp k) μ)
    (hxT_ind : ∀ k, IndepFun (fun ω i ↦ x k i ω) (fun ω a ↦ T_samp k a ω) μ)
    (hx_ind : ∀ k, iIndepFun (x k) μ)
    (hx_law : ∀ k i, HasLaw (x k i) TauCeti.Probability.rademacherMeasure μ)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hn_bound : ((1 / 18 : ℝ) * partialTraceAbsEntrySum (G.adjMatrix ℝ) ^ 2) *
      ((Fintype.card V : ℝ) / t_card) ^ 6 * ε ^ (-2 : ℤ) * Real.log (2 / δ) ≤ (n : ℝ)) :
    μ.real {ω | |(1 / 6 : ℝ) * partialTraceEst (Fintype.card V) t_card n (G.adjMatrix ℝ)
      T_samp x ω - ((G.cliqueFinset 3).card : ℝ)| ≤ ε} ≥ 1 - δ := by
  have h6ε : 0 < 6 * ε := by positivity
  have hn_6ε : (2 * partialTraceAbsEntrySum (G.adjMatrix ℝ) ^ 2) *
      ((Fintype.card V : ℝ) / t_card) ^ 6 * (6 * ε) ^ (-2 : ℤ) * Real.log (2 / δ) ≤ (n : ℝ) := by
    refine le_trans (le_of_eq ?_) hn_bound
    have hεne : ε ≠ 0 := hε.ne'
    simp only [zpow_neg, zpow_ofNat]; field_simp [hεne]; ring
  have htrace := measureReal_abs_partialTraceEst_sub_trace_le_ge_delta ht_pos ht_le hn
    G.isSymm_adjMatrix hG hT hcard h_samp_ind hT_ind hxT_ind hx_ind hx_law h6ε hδ hn_6ε
  have hset : {ω | |(1 / 6 : ℝ) * partialTraceEst (Fintype.card V) t_card n (G.adjMatrix ℝ)
      T_samp x ω - ((G.cliqueFinset 3).card : ℝ)| ≤ ε} =
      {ω | |partialTraceEst (Fintype.card V) t_card n (G.adjMatrix ℝ) T_samp x ω -
        ((G.adjMatrix ℝ) ^ 3).trace| ≤ 6 * ε} := by
    ext ω
    simp only [Set.mem_ofPred_eq, card_cliqueFinset_three_eq_one_sixth_trace_adjMatrix_cube G,
      ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6)]
    constructor <;> intro h <;> linarith
  rwa [hset]

end HoeffdingSampleComplexity

/-! ### 3. Variance-Improved $O(p_1^{-3})$ Bernstein Sample Complexity -/

section BernsteinSampleComplexity

private lemma ae_abs_sub_scaledSample_le {V Ω : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace Ω] {μ : Measure Ω} {p₁ : ℝ} (hp1_pos : 0 < p₁) (hp1_le : p₁ ≤ 1)
    {n : ℕ} (A : Matrix V V ℝ) (T_samp : Fin n → Fin 3 → Ω → Finset V) {x : Fin n → V → Ω → ℝ}
    (hx_law : ∀ k i, HasLaw (x k i) TauCeti.Probability.rademacherMeasure μ) (k : Fin n) :
    ∀ᵐ ω ∂μ, |scaledSample p₁ A T_samp x k ω - (A ^ 3).trace| ≤
      (partialTraceAbsEntrySum A + |(A ^ 3).trace|) * p₁ ^ (-3 : ℤ) := by
  have hone_le : (1 : ℝ) ≤ p₁ ^ (-3 : ℤ) := by
    rw [zpow_neg, zpow_ofNat]
    exact (one_le_inv₀ (pow_pos hp1_pos 3)).mpr (pow_le_one₀ hp1_pos.le hp1_le)
  refine (ae_abs_scaledSample_le hp1_pos.le A T_samp hx_law k).mono fun ω hω ↦ ?_
  calc |scaledSample p₁ A T_samp x k ω - (A ^ 3).trace|
      ≤ |scaledSample p₁ A T_samp x k ω| + |(A ^ 3).trace| := abs_sub _ _
    _ ≤ p₁ ^ (-3 : ℤ) * partialTraceAbsEntrySum A + |(A ^ 3).trace| * p₁ ^ (-3 : ℤ) :=
        add_le_add hω (le_mul_of_one_le_right (abs_nonneg _) hone_le)
    _ = (partialTraceAbsEntrySum A + |(A ^ 3).trace|) * p₁ ^ (-3 : ℤ) := by ring

private lemma integral_sq_sub_scaledSample_le {V Ω : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace Ω] {μ : Measure Ω} {p₁ p₂ : ℝ} (hp1_pos : 0 < p₁) (hp1_le : p₁ ≤ 1)
    (hp2_nonneg : 0 ≤ p₂) (hp2_le : p₂ ≤ p₁ ^ 2) {n : ℕ} {A : Matrix V V ℝ} (hA : A.IsSymm)
    {T_samp : Fin n → Fin 3 → Ω → Finset V} {x : Fin n → V → Ω → ℝ}
    (hT : ∀ k a, IsPairwiseSymmSubset μ (T_samp k a) p₁ p₂) (hT_ind : ∀ k, iIndepFun (T_samp k) μ)
    (hxT_ind : ∀ k, IndepFun (fun ω i ↦ x k i ω) (fun ω a ↦ T_samp k a ω) μ)
    (hx_ind : ∀ k, iIndepFun (x k) μ)
    (hx_law : ∀ k i, HasLaw (x k i) TauCeti.Probability.rademacherMeasure μ) (k : Fin n) :
    ∫ ω, (scaledSample p₁ A T_samp x k ω - (A ^ 3).trace) ^ 2 ∂μ ≤
      secondMomentScaleConst A * p₁ ^ (-3 : ℤ) := by
  have : IsProbabilityMeasure μ := (hx_ind k).isProbabilityMeasure
  let S : Ω → ℝ := partialTraceSample A (T_samp k 0) (T_samp k 1) (T_samp k 2) (x k)
  have hS_meas : AEMeasurable S μ :=
    ((aemeasurable_scaledSample A hT hx_law k).const_mul (p₁ ^ 3)).congr
      (Eventually.of_forall fun ω ↦ by
        dsimp only [S, scaledSample]
        rw [← mul_assoc, zpow_neg, zpow_ofNat, mul_inv_cancel₀ (pow_ne_zero 3 hp1_pos.ne'),
          one_mul])
  have hS_memLp : MemLp S 2 μ := (memLp_two_iff_integrable_sq hS_meas.aestronglyMeasurable).mpr
    (integrable_sq_partialTraceSample A (hT k) (hx_law k))
  have hmean : ∫ ω, S ω ∂μ = p₁ ^ 3 * (A ^ 3).trace :=
    integral_partialTraceSample_eq A (hT k) (hT_ind k) (hxT_ind k) (hx_ind k) (hx_law k)
  have hS_var : ∫ ω, (S ω - p₁ ^ 3 * (A ^ 3).trace) ^ 2 ∂μ ≤ secondMomentScaleConst A * p₁ ^ 3 := by
    rw [← hmean, ← variance_eq_integral hS_meas, variance_eq_sub hS_memLp]
    change (∫ ω, (S ω) ^ 2 ∂μ) - (∫ ω, S ω ∂μ) ^ 2 ≤ _
    rw [integral_sq_partialTraceSample_eq hA (hT k) (hT_ind k) (hxT_ind k) (hx_ind k) (hx_law k)]
    exact (sub_le_self _ (sq_nonneg _)).trans
      (unscaledSecondMomentFormula_le_of_pair_le_sq hp1_pos.le hp1_le hp2_nonneg hp2_le A)
  have hpt : (fun ω ↦ (scaledSample p₁ A T_samp x k ω - (A ^ 3).trace) ^ 2) =
      fun ω ↦ p₁ ^ (-6 : ℤ) * (S ω - p₁ ^ 3 * (A ^ 3).trace) ^ 2 := by
    funext ω; have hp1_ne : p₁ ≠ 0 := hp1_pos.ne'
    dsimp only [S, scaledSample]; rw [zpow_neg, zpow_ofNat, zpow_neg, zpow_ofNat]
    field_simp [hp1_ne]
  rw [hpt, integral_const_mul]
  calc p₁ ^ (-6 : ℤ) * ∫ ω, (S ω - p₁ ^ 3 * (A ^ 3).trace) ^ 2 ∂μ
      ≤ p₁ ^ (-6 : ℤ) * (secondMomentScaleConst A * p₁ ^ 3) :=
        mul_le_mul_of_nonneg_left hS_var (by positivity)
    _ = secondMomentScaleConst A * p₁ ^ (-3 : ℤ) := by
        rw [show p₁ ^ (3 : ℕ) = p₁ ^ (3 : ℤ) from (zpow_natCast p₁ 3).symm, mul_left_comm,
          ← zpow_add₀ hp1_pos.ne']; norm_num

/-- **Two-sided Bernstein tail bound for `partialTraceEstByProb`**: when `0 < p₁ ≤ 1`,
`0 ≤ p₂ ≤ p₁ ^ 2`, `0 < n`, and `A.IsSymm`, for every `0 ≤ ε`,
`μ.real {ω | ε ≤ |partialTraceEstByProb p₁ n A T_samp x ω - (A ^ 3).trace|} ≤`
`2 * exp (-((n : ℝ) * p₁ ^ 3 * ε ^ 2) /`
`(2 * (secondMomentScaleConst A + ((partialTraceAbsEntrySum A + |(A ^ 3).trace|) / 3) * ε)))`. -/
theorem measureReal_abs_partialTraceEstByProb_sub_trace_ge_le_bernstein
    {V Ω : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace Ω] {μ : Measure Ω}
    {p₁ p₂ : ℝ} {n : ℕ} (hp1_pos : 0 < p₁) (hp1_le : p₁ ≤ 1)
    (hp2_nonneg : 0 ≤ p₂) (hp2_le : p₂ ≤ p₁ ^ 2) (hn : 0 < n) {A : Matrix V V ℝ} (hA : A.IsSymm)
    {T_samp : Fin n → Fin 3 → Ω → Finset V} {x : Fin n → V → Ω → ℝ}
    (hT : ∀ k a, IsPairwiseSymmSubset μ (T_samp k a) p₁ p₂)
    (h_samp_ind : iIndepFun (fun k ω ↦ (fun i ↦ x k i ω, fun a ↦ T_samp k a ω)) μ)
    (hT_ind : ∀ k, iIndepFun (T_samp k) μ)
    (hxT_ind : ∀ k, IndepFun (fun ω i ↦ x k i ω) (fun ω a ↦ T_samp k a ω) μ)
    (hx_ind : ∀ k, iIndepFun (x k) μ)
    (hx_law : ∀ k i, HasLaw (x k i) TauCeti.Probability.rademacherMeasure μ)
    {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ |partialTraceEstByProb p₁ n A T_samp x ω - (A ^ 3).trace|} ≤
      2 * Real.exp (-((n : ℝ) * p₁ ^ 3 * ε ^ 2) / (2 * (secondMomentScaleConst A +
        ((partialTraceAbsEntrySum A + |(A ^ 3).trace|) / 3) * ε))) := by
  let B : ℝ := (partialTraceAbsEntrySum A + |(A ^ 3).trace|) * p₁ ^ (-3 : ℤ)
  let v : ℝ := secondMomentScaleConst A * p₁ ^ (-3 : ℤ)
  have hB_nonneg : 0 ≤ B := by have := partialTraceAbsEntrySum_nonneg A; dsimp only [B]; positivity
  have hv_nonneg : 0 ≤ v := by have := secondMomentScaleConst_nonneg A; dsimp only [v]; positivity
  have htail := measureReal_abs_avg_sub_integral_ge_le_bernstein hn
    (iIndepFun_scaledSample p₁ A h_samp_ind) (aemeasurable_scaledSample A hT hx_law)
    (integral_scaledSample_eq hp1_pos.ne' A hT hT_ind hxT_ind hx_ind hx_law)
    hB_nonneg hv_nonneg (ae_abs_sub_scaledSample_le hp1_pos hp1_le A T_samp hx_law)
    (integral_sq_sub_scaledSample_le hp1_pos hp1_le hp2_nonneg hp2_le hA hT hT_ind hxT_ind
      hx_ind hx_law) hε
  simp_rw [← partialTraceEstByProb_eq_avg_scaledSample] at htail
  have hexp : -((n : ℝ) * ε ^ 2) / (2 * (v + (B / 3) * ε)) =
      -((n : ℝ) * p₁ ^ 3 * ε ^ 2) / (2 * (secondMomentScaleConst A +
        ((partialTraceAbsEntrySum A + |(A ^ 3).trace|) / 3) * ε)) := by
    set D : ℝ := 2 * (secondMomentScaleConst A +
      ((partialTraceAbsEntrySum A + |(A ^ 3).trace|) / 3) * ε)
    have hden : 2 * (v + (B / 3) * ε) = D * (p₁ ^ 3)⁻¹ := by
      dsimp only [v, B, D]; rw [zpow_neg, zpow_ofNat]; ring
    rw [hden, div_eq_mul_inv, mul_inv, inv_inv, ← mul_assoc,
      mul_right_comm (-((n : ℝ) * ε ^ 2)) D⁻¹ (p₁ ^ 3), ← div_eq_mul_inv]; congr 1; ring
  rwa [hexp] at htail

/-- **Variance-improved Bernstein $(\varepsilon, \delta)$ sample complexity for
`partialTraceEstByProb`**: when `0 < p₁ ≤ 1`, `0 ≤ p₂ ≤ p₁ ^ 2`, `0 < n`, `A.IsSymm`, `A ≠ 0`,
`0 < ε`, and `0 < δ`, whenever
`p₁ ^ (-3 : ℤ) * (2 * secondMomentScaleConst A * ε ^ (-2 : ℤ) +`
`(2 / 3) * (partialTraceAbsEntrySum A + |(A ^ 3).trace|) * ε ^ (-1 : ℤ)) * log (2 / δ) ≤ n`,
`μ.real {ω | |partialTraceEstByProb p₁ n A T_samp x ω - (A ^ 3).trace| ≤ ε} ≥ 1 - δ`. -/
theorem measureReal_abs_partialTraceEstByProb_sub_trace_le_ge_delta_bernstein
    {V Ω : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace Ω] {μ : Measure Ω}
    {p₁ p₂ : ℝ} {n : ℕ} (hp1_pos : 0 < p₁) (hp1_le : p₁ ≤ 1)
    (hp2_nonneg : 0 ≤ p₂) (hp2_le : p₂ ≤ p₁ ^ 2) (hn : 0 < n)
    {A : Matrix V V ℝ} (hA : A.IsSymm) (hne : A ≠ 0)
    {T_samp : Fin n → Fin 3 → Ω → Finset V} {x : Fin n → V → Ω → ℝ}
    (hT : ∀ k a, IsPairwiseSymmSubset μ (T_samp k a) p₁ p₂)
    (h_samp_ind : iIndepFun (fun k ω ↦ (fun i ↦ x k i ω, fun a ↦ T_samp k a ω)) μ)
    (hT_ind : ∀ k, iIndepFun (T_samp k) μ)
    (hxT_ind : ∀ k, IndepFun (fun ω i ↦ x k i ω) (fun ω a ↦ T_samp k a ω) μ)
    (hx_ind : ∀ k, iIndepFun (x k) μ)
    (hx_law : ∀ k i, HasLaw (x k i) TauCeti.Probability.rademacherMeasure μ)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hn_bound : p₁ ^ (-3 : ℤ) * (2 * secondMomentScaleConst A * ε ^ (-2 : ℤ) +
      (2 / 3 : ℝ) * (partialTraceAbsEntrySum A + |(A ^ 3).trace|) * ε ^ (-1 : ℤ)) *
      Real.log (2 / δ) ≤ (n : ℝ)) :
    μ.real {ω | |partialTraceEstByProb p₁ n A T_samp x ω - (A ^ 3).trace| ≤ ε} ≥ 1 - δ := by
  let B : ℝ := (partialTraceAbsEntrySum A + |(A ^ 3).trace|) * p₁ ^ (-3 : ℤ)
  let v : ℝ := secondMomentScaleConst A * p₁ ^ (-3 : ℤ)
  have hsum_pos : 0 < partialTraceAbsEntrySum A :=
    partialTraceAbsEntrySum_pos_of_isSymm_ne_zero hA hne
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  have hv_nonneg : 0 ≤ v := by have := secondMomentScaleConst_nonneg A; dsimp only [v]; positivity
  have hn_bern : 2 * (v + (B / 3) * ε) / ε ^ 2 * Real.log (2 / δ) ≤ (n : ℝ) := by
    refine le_trans (le_of_eq ?_) hn_bound
    have hp1_ne : p₁ ≠ 0 := hp1_pos.ne'
    have hεne : ε ≠ 0 := hε.ne'
    dsimp only [v, B]; simp only [zpow_neg, zpow_ofNat]; field_simp [hp1_ne, hεne]
  have hres := measureReal_abs_avg_sub_integral_le_ge_delta_bernstein hn
    (iIndepFun_scaledSample p₁ A h_samp_ind) (aemeasurable_scaledSample A hT hx_law)
    (integral_scaledSample_eq hp1_pos.ne' A hT hT_ind hxT_ind hx_ind hx_law)
    hB_pos.le hv_nonneg (Or.inl hB_pos)
    (ae_abs_sub_scaledSample_le hp1_pos hp1_le A T_samp hx_law)
    (integral_sq_sub_scaledSample_le hp1_pos hp1_le hp2_nonneg hp2_le hA hT hT_ind hxT_ind
      hx_ind hx_law) hε hδ hn_bern
  simpa only [← partialTraceEstByProb_eq_avg_scaledSample] using hres

private lemma exists_pair_le_sq_of_ae_card_eq {V Ω : Type*} [Fintype V] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {t_card n : ℕ} {p₁ p₂ : ℝ}
    (ht_pos : 1 ≤ t_card) (ht_le : t_card ≤ Fintype.card V) (hn : 0 < n)
    {T_samp : Fin n → Fin 3 → Ω → Finset V}
    (hT : ∀ k a, IsPairwiseSymmSubset μ (T_samp k a) p₁ p₂)
    (hcard : ∀ k a, ∀ᵐ ω ∂μ, (T_samp k a ω).card = t_card) :
    ∃ p₂' : ℝ, 0 ≤ p₂' ∧ p₂' ≤ p₁ ^ 2 ∧ ∀ k a, IsPairwiseSymmSubset μ (T_samp k a) p₁ p₂' := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (lt_of_lt_of_le ht_pos ht_le)
  have hp1_eq : p₁ = (t_card : ℝ) / Fintype.card V :=
    (hT ⟨0, hn⟩ 0).single_eq_card_div (hcard ⟨0, hn⟩ 0)
  rcases Nat.lt_or_ge (Fintype.card V) 2 with hN | hN
  · have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    exact ⟨0, le_rfl, sq_nonneg p₁, fun k a ↦ ⟨(hT k a).measurable_mem, (hT k a).prob_mem,
      fun {i j} hij ↦ False.elim (hij (Subsingleton.elim i j))⟩⟩
  · obtain ⟨i₀, j₀, hij₀⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card V)
    let T₀ := T_samp ⟨0, hn⟩ 0
    have hT₀ : IsPairwiseSymmSubset μ T₀ p₁ p₂ := hT ⟨0, hn⟩ 0
    have hcard₀ : ∀ᵐ ω ∂μ, (T₀ ω).card = t_card := hcard ⟨0, hn⟩ 0
    refine ⟨p₂, hT₀.nonneg_pair hij₀, ?_, hT⟩
    have hsq_ae : (fun ω ↦ ((T₀ ω).card : ℝ) ^ 2) =ᵐ[μ] fun _ ↦ (t_card : ℝ) ^ 2 :=
      hcard₀.mono fun ω hω ↦ by dsimp only; rw [hω]
    have hsq_lhs : ∫ ω, ((T₀ ω).card : ℝ) ^ 2 ∂μ = (t_card : ℝ) ^ 2 := by
      rw [integral_congr_ae hsq_ae, integral_const, probReal_univ, one_smul]
    have hsq_pt (ω : Ω) : ((T₀ ω).card : ℝ) ^ 2 = ∑ i : V, ∑ j : V,
        {ω' | i ∈ T₀ ω'}.indicator (fun _ ↦ (1 : ℝ)) ω *
          {ω' | j ∈ T₀ ω'}.indicator (fun _ ↦ (1 : ℝ)) ω := by
      have hc : ((T₀ ω).card : ℝ) = ∑ i : V, {ω' | i ∈ T₀ ω'}.indicator (fun _ ↦ (1 : ℝ)) ω := by
        simp [Set.indicator_apply]
      rw [hc, sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
    have hint_ij (i j : V) : Integrable (fun ω ↦
        {ω' | i ∈ T₀ ω'}.indicator (fun _ ↦ (1 : ℝ)) ω *
          {ω' | j ∈ T₀ ω'}.indicator (fun _ ↦ (1 : ℝ)) ω) μ := by
      refine Integrable.of_bound
        ((hT₀.measurable_indicator i).mul (hT₀.measurable_indicator j)).aestronglyMeasurable 1
        (Eventually.of_forall fun ω ↦ ?_)
      simp only [Real.norm_eq_abs, Set.indicator_apply, Set.mem_ofPred_eq]; split_ifs <;> norm_num
    have hsq_rhs : ∫ ω, ((T₀ ω).card : ℝ) ^ 2 ∂μ =
        (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) * p₂ + (Fintype.card V : ℝ) * p₁ := by
      simp_rw [hsq_pt]
      rw [integral_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ hint_ij i j]
      have hrow (i : V) : (∫ ω, ∑ j : V, {ω' | i ∈ T₀ ω'}.indicator (fun _ ↦ (1 : ℝ)) ω *
          {ω' | j ∈ T₀ ω'}.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ) =
          (Fintype.card V : ℝ) * p₂ + (p₁ - p₂) := by
        rw [integral_finsetSum Finset.univ fun j _ ↦ hint_ij i j]
        simp_rw [hT₀.integral_indicator_mul i]
        have hsplit : (∑ j : V, if i = j then p₁ else p₂) =
            ∑ j : V, (p₂ + if j = i then p₁ - p₂ else 0) :=
          Finset.sum_congr rfl fun j _ ↦ by
            rcases eq_or_ne j i with rfl | hji
            · simp
            · simp [hji, hji.symm]
        rw [hsplit, Finset.sum_add_distrib]
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
      simp_rw [hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    have hN_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
    have hN1_pos : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
      linarith [show (2 : ℝ) ≤ Fintype.card V from by exact_mod_cast hN]
    have hNp1 : (Fintype.card V : ℝ) * p₁ = (t_card : ℝ) := by rw [hp1_eq]; field_simp [hN_pos.ne']
    have hp2_eq : p₂ = (t_card : ℝ) * ((t_card : ℝ) - 1) /
        ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) := by
      refine eq_div_of_mul_eq (mul_pos hN_pos hN1_pos).ne' ?_; linarith [hsq_lhs, hsq_rhs, hNp1]
    rw [hp2_eq, hp1_eq]; exact pair_le_sq_uniformBoolSubsetMeasure ht_le

/-- **Fixed-cardinality variance-improved Bernstein $(\varepsilon, \delta)$ sample complexity for
`partialTraceEst`**: for `1 ≤ t_card ≤ Fintype.card V`, `0 < n`, nonzero symmetric `A`, `0 < ε`,
and `0 < δ`, whenever
`((Fintype.card V : ℝ) / t_card) ^ 3 * (2 * secondMomentScaleConst A * ε ^ (-2 : ℤ) +`
`(2 / 3) * (partialTraceAbsEntrySum A + |(A ^ 3).trace|) * ε ^ (-1 : ℤ)) * log (2 / δ) ≤ n`,
`μ.real {ω | |partialTraceEst (Fintype.card V) t_card n A T_samp x ω - (A ^ 3).trace| ≤ ε} ≥`
`1 - δ`. -/
theorem measureReal_abs_partialTraceEst_sub_trace_le_ge_delta_bernstein
    {V Ω : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace Ω] {μ : Measure Ω}
    {t_card n : ℕ} {p₁ p₂ : ℝ} (ht_pos : 1 ≤ t_card) (ht_le : t_card ≤ Fintype.card V) (hn : 0 < n)
    {A : Matrix V V ℝ} (hA : A.IsSymm) (hne : A ≠ 0)
    {T_samp : Fin n → Fin 3 → Ω → Finset V} {x : Fin n → V → Ω → ℝ}
    (hT : ∀ k a, IsPairwiseSymmSubset μ (T_samp k a) p₁ p₂)
    (hcard : ∀ k a, ∀ᵐ ω ∂μ, (T_samp k a ω).card = t_card)
    (h_samp_ind : iIndepFun (fun k ω ↦ (fun i ↦ x k i ω, fun a ↦ T_samp k a ω)) μ)
    (hT_ind : ∀ k, iIndepFun (T_samp k) μ)
    (hxT_ind : ∀ k, IndepFun (fun ω i ↦ x k i ω) (fun ω a ↦ T_samp k a ω) μ)
    (hx_ind : ∀ k, iIndepFun (x k) μ)
    (hx_law : ∀ k i, HasLaw (x k i) TauCeti.Probability.rademacherMeasure μ)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hn_bound : ((Fintype.card V : ℝ) / t_card) ^ 3 *
      (2 * secondMomentScaleConst A * ε ^ (-2 : ℤ) +
        (2 / 3 : ℝ) * (partialTraceAbsEntrySum A + |(A ^ 3).trace|) * ε ^ (-1 : ℤ)) *
      Real.log (2 / δ) ≤ (n : ℝ)) :
    μ.real {ω | |partialTraceEst (Fintype.card V) t_card n A T_samp x ω -
      (A ^ 3).trace| ≤ ε} ≥ 1 - δ := by
  have : Nonempty V := Fintype.card_pos_iff.mp (lt_of_lt_of_le ht_pos ht_le)
  have : IsProbabilityMeasure μ := h_samp_ind.isProbabilityMeasure
  obtain ⟨p₂', hp2_nonneg, hp2_le, hT'⟩ :=
    exists_pair_le_sq_of_ae_card_eq ht_pos ht_le hn hT hcard
  have hp1_eq : p₁ = (t_card : ℝ) / Fintype.card V :=
    (hT ⟨0, hn⟩ 0).single_eq_card_div (hcard ⟨0, hn⟩ 0)
  have ht_rpos : (0 : ℝ) < t_card := by exact_mod_cast ht_pos
  have hN_rpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hp1_pos : 0 < p₁ := by rw [hp1_eq]; positivity
  have hp1_le : p₁ ≤ 1 := by rw [hp1_eq]; exact (div_le_one hN_rpos).mpr (by exact_mod_cast ht_le)
  have hp1_zpow : p₁ ^ (-3 : ℤ) = ((Fintype.card V : ℝ) / t_card) ^ 3 := by
    rw [hp1_eq, zpow_neg, zpow_ofNat, ← inv_pow, inv_div]
  simp_rw [partialTraceEst_eq_partialTraceEstByProb Fintype.card_ne_zero (by omega) hp1_eq]
  exact measureReal_abs_partialTraceEstByProb_sub_trace_le_ge_delta_bernstein hp1_pos hp1_le
    hp2_nonneg hp2_le hn hA hne hT' h_samp_ind hT_ind hxT_ind hx_ind hx_law hε hδ
    (by rwa [hp1_zpow])

end BernsteinSampleComplexity

end Papers.arxiv_2606_22629
