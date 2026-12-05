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

public import Papers.arxiv_2606_22629.SampleComplexity

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Concrete Finite-Graph Sample-Complexity and Exponent Witnesses

Instantiates the Hoeffding and Bernstein $(\varepsilon, \delta)$ sample-complexity bounds on
concrete finite simple graphs and verifies the Bernoulli $+6$-exponent discrepancy witness from
Soumyadip Ghosh, Lior Horesh, Vasileios Kalantzis, Yingdong Lu, Tomasz Nowicki, and Shashanka
Ubaru, *Counting Triangles of Graphs via Randomized Trace Estimation with Incomplete Matrix-Vector
Products* (`arXiv:2606.22629v1`, Section 3.3, lines 710–844):

1. `completeGraph_fin_three_sampleComplexity_witness`: explicit finite-`n` Hoeffding and Bernstein
   $(\varepsilon, \delta)$ guarantees on `⊤ : SimpleGraph (Fin 3)`
   (`partialTraceAbsEntrySum A = 24`, `secondMomentScaleConst A = 348`) under both
   `uniformBoolSubsetMeasure (Fin 3) 2` and `bernoulliSubsetMeasure (Fin 3) ⟨1 / 2, _⟩`.
2. `diamondGraphFinFour_sampleComplexity_witness`: explicit finite-`n` Hoeffding and Bernstein
   $(\varepsilon, \delta)$ guarantees on `diamondGraphFinFour` (`N = 4`, `2` triangles,
   `partialTraceAbsEntrySum A = 66`, `secondMomentScaleConst A = 1314`) under
   `uniformBoolSubsetMeasure (Fin 4) 2`.
3. `completeGraph_fin_three_sampleComplexity_erratum_witness`: concrete witness on
   `⊤ : SimpleGraph (Fin 3)` refuting a positive $+6$ exponent on $p_1$ in the sample-complexity
   threshold.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2606_22629.completeGraph_fin_three_sampleComplexity_witness`,
  `Papers.arxiv_2606_22629.diamondGraphFinFour_sampleComplexity_witness`,
  `Papers.arxiv_2606_22629.completeGraph_fin_three_sampleComplexity_erratum_witness`.

## Source correspondence

Corresponds to `Triangle_Counting_submission.tex`
(`arXiv:2606.22629v1`, Section 3.3, `lines 710–844`, Proposition 2).

## Formalization Notes

Documents via `completeGraph_fin_three_sampleComplexity_erratum_witness` that a $+6$ exponent on
$p_1$ in $n_0 = C p_1^6 \varepsilon^{-2} \log(\delta^{-1})$ allows $n = 1 \ge n_0$ for small
$p_1 \in (0, 1)$, whereas the single-sample estimate vanishes whenever the first row-selection
subset is empty.
-/

public section

namespace Papers.arxiv_2606_22629

open Filter MeasureTheory ProbabilityTheory Set SimpleGraph
open scoped BigOperators Matrix unitInterval

section SampleComplexityWitnesses

private lemma prodMeasure_bundle {V : Type*} [Fintype V] (n : ℕ)
    {ν : Measure (V → Bool)} [IsProbabilityMeasure ν] {p₁ p₂ : ℝ}
    (hνlaw : IsPairwiseSymmSubset ν boolSubset p₁ p₂) :
    (∀ (k : Fin n) (a : Fin 3), IsPairwiseSymmSubset (partialTraceProdMeasure V n ν)
        (partialTraceProdSubset k a) p₁ p₂) ∧
      iIndepFun (fun (k : Fin n) (ω : partialTraceSampleSpace V n) ↦
        (fun i ↦ partialTraceProdProbe k i ω, fun a ↦ partialTraceProdSubset k a ω))
        (partialTraceProdMeasure V n ν) ∧
      (∀ k : Fin n, iIndepFun (partialTraceProdSubset k) (partialTraceProdMeasure V n ν)) ∧
      (∀ k : Fin n, IndepFun (fun ω i ↦ partialTraceProdProbe k i ω)
        (fun ω a ↦ partialTraceProdSubset k a ω) (partialTraceProdMeasure V n ν)) ∧
      (∀ k : Fin n, iIndepFun (partialTraceProdProbe k) (partialTraceProdMeasure V n ν)) ∧
      (∀ (k : Fin n) (i : V), HasLaw (partialTraceProdProbe k i)
        TauCeti.Probability.rademacherMeasure (partialTraceProdMeasure V n ν)) :=
  ⟨fun k a ↦ isPairwiseSymmSubset_partialTraceProdSubset hνlaw k a,
    iIndepFun_partialTraceProdSample_pair n ν,
    fun k ↦ iIndepFun_partialTraceProdSubset ν k,
    fun k ↦ indepFun_partialTraceProdProbe_subset ν k,
    fun k ↦ iIndepFun_partialTraceProdProbe ν k,
    fun k i ↦ hasLaw_partialTraceProdProbe ν k i⟩

private lemma prodMeasure_est_hoeffding {V : Type*} [Fintype V] [DecidableEq V]
    {t_card n : ℕ} {p₁ p₂ : ℝ} (ht_pos : 1 ≤ t_card) (ht_le : t_card ≤ Fintype.card V)
    (hn : 0 < n) {A : Matrix V V ℝ} (hA : A.IsSymm) (hne : A ≠ 0)
    {ν : Measure (V → Bool)} [IsProbabilityMeasure ν]
    (hνlaw : IsPairwiseSymmSubset ν boolSubset p₁ p₂)
    (hνcard : ∀ᵐ b ∂ν, (boolSubset b).card = t_card) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hn_bound : (2 * partialTraceAbsEntrySum A ^ 2) * ((Fintype.card V : ℝ) / t_card) ^ 6 *
      ε ^ (-2 : ℤ) * Real.log (2 / δ) ≤ (n : ℝ)) :
    (partialTraceProdMeasure V n ν).real {ω | |partialTraceEst (Fintype.card V) t_card n A
      partialTraceProdSubset partialTraceProdProbe ω - (A ^ 3).trace| ≤ ε} ≥ 1 - δ := by
  obtain ⟨hT, hs, hTi, hxTi, hxi, hxl⟩ := prodMeasure_bundle n hνlaw
  exact measureReal_abs_partialTraceEst_sub_trace_le_ge_delta ht_pos ht_le hn hA hne hT
    (fun k a ↦ ae_card_partialTraceProdSubset_eq hνcard k a) hs hTi hxTi hxi hxl hε hδ hn_bound

private lemma prodMeasure_clique_hoeffding {V : Type*} (G : SimpleGraph V)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {t_card n : ℕ} {p₁ p₂ : ℝ} (ht_pos : 1 ≤ t_card) (ht_le : t_card ≤ Fintype.card V)
    (hn : 0 < n) (hG : G.adjMatrix ℝ ≠ 0) {ν : Measure (V → Bool)} [IsProbabilityMeasure ν]
    (hνlaw : IsPairwiseSymmSubset ν boolSubset p₁ p₂)
    (hνcard : ∀ᵐ b ∂ν, (boolSubset b).card = t_card) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hn_bound : ((1 / 18 : ℝ) * partialTraceAbsEntrySum (G.adjMatrix ℝ) ^ 2) *
      ((Fintype.card V : ℝ) / t_card) ^ 6 * ε ^ (-2 : ℤ) * Real.log (2 / δ) ≤ (n : ℝ)) :
    (partialTraceProdMeasure V n ν).real {ω | |(1 / 6 : ℝ) *
      partialTraceEst (Fintype.card V) t_card n (G.adjMatrix ℝ)
        partialTraceProdSubset partialTraceProdProbe ω -
        ((G.cliqueFinset 3).card : ℝ)| ≤ ε} ≥ 1 - δ := by
  obtain ⟨hT, hs, hTi, hxTi, hxi, hxl⟩ := prodMeasure_bundle n hνlaw
  exact measureReal_abs_one_sixth_partialTraceEst_sub_card_cliqueFinset_le_ge_delta G ht_pos ht_le
    hn hG hT (fun k a ↦ ae_card_partialTraceProdSubset_eq hνcard k a) hs hTi hxTi hxi hxl hε hδ
    hn_bound

private lemma prodMeasure_est_bernstein {V : Type*} [Fintype V] [DecidableEq V]
    {t_card n : ℕ} {p₁ p₂ : ℝ} (ht_pos : 1 ≤ t_card) (ht_le : t_card ≤ Fintype.card V)
    (hn : 0 < n) {A : Matrix V V ℝ} (hA : A.IsSymm) (hne : A ≠ 0)
    {ν : Measure (V → Bool)} [IsProbabilityMeasure ν]
    (hνlaw : IsPairwiseSymmSubset ν boolSubset p₁ p₂)
    (hνcard : ∀ᵐ b ∂ν, (boolSubset b).card = t_card) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hn_bound : ((Fintype.card V : ℝ) / t_card) ^ 3 *
      (2 * secondMomentScaleConst A * ε ^ (-2 : ℤ) +
        (2 / 3 : ℝ) * (partialTraceAbsEntrySum A + |(A ^ 3).trace|) * ε ^ (-1 : ℤ)) *
      Real.log (2 / δ) ≤ (n : ℝ)) :
    (partialTraceProdMeasure V n ν).real {ω | |partialTraceEst (Fintype.card V) t_card n A
      partialTraceProdSubset partialTraceProdProbe ω - (A ^ 3).trace| ≤ ε} ≥ 1 - δ := by
  obtain ⟨hT, hs, hTi, hxTi, hxi, hxl⟩ := prodMeasure_bundle n hνlaw
  exact measureReal_abs_partialTraceEst_sub_trace_le_ge_delta_bernstein ht_pos ht_le hn hA hne hT
    (fun k a ↦ ae_card_partialTraceProdSubset_eq hνcard k a) hs hTi hxTi hxi hxl hε hδ hn_bound

private lemma partialTraceAbsEntrySum_eq_sum_cube_of_nonneg {V : Type*} [Fintype V]
    [DecidableEq V] {A : Matrix V V ℝ} (hnonneg : ∀ i j : V, 0 ≤ A i j) :
    partialTraceAbsEntrySum A = ∑ i : V, ∑ l : V, (A ^ 3) i l := by
  rw [partialTraceAbsEntrySum_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  calc (∑ j : V, ∑ k : V, ∑ l : V, |A i j * A j k * A k l|)
      = ∑ j : V, ∑ l : V, ∑ k : V, A i j * (A j k * A k l) :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          rw [abs_of_nonneg (mul_nonneg (mul_nonneg (hnonneg i j) (hnonneg j k)) (hnonneg k l)),
            mul_assoc]
    _ = ∑ l : V, ∑ j : V, ∑ k : V, A i j * (A j k * A k l) := Finset.sum_comm
    _ = ∑ l : V, (A ^ 3) i l := Finset.sum_congr rfl fun l _ ↦ by
        rw [pow_three, Matrix.mul_apply]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.mul_apply, Finset.mul_sum]

private lemma trace_sq_eq_sum_sq_of_isSymm {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : M.IsSymm) : (M ^ 2).trace = ∑ i : V, ∑ j : V, (M i j) ^ 2 := by
  rw [sq, Matrix.trace]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hji : M j i = M i j := by simpa [Matrix.IsSymm] using congr_fun (congr_fun hM i) j
  rw [hji, sq]

private lemma secondMomentScaleConst_adjMatrix_eq {V : Type*} (G : SimpleGraph V)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    let A := G.adjMatrix ℝ
    secondMomentScaleConst A =
      2 * |∑ i : V, ∑ j : V, ((A ^ 3) i j) ^ 2| +
        2 * |∑ i : V, (A ^ 2) i i * (∑ j : V, ((A ^ 2) i j) ^ 2)| +
        |∑ i : V, (∑ j : V, A i j * (A ^ 2) j j * A j i) * (A ^ 2) i i| +
        4 * |∑ i : V, ((A ^ 3) i i) ^ 2| + |((A ^ 3).trace) ^ 2| +
        4 * |∑ i : V, ∑ j : V, (A i j * (A ^ 2) i j) ^ 2| + 2 * |(A ^ 3).trace| := by
  intro A
  have hA : A.IsSymm := G.isSymm_adjMatrix
  have hA2 : (A ^ 2).IsSymm := hA.pow 2
  have hA3 : (A ^ 3).IsSymm := hA.pow 3
  have hhad_symm : (A ⊙ (A ^ 2)).IsSymm := by
    ext i j; simp only [Matrix.transpose_apply, Matrix.hadamard_apply]
    have h1 : A j i = A i j := by simpa [Matrix.IsSymm] using congr_fun (congr_fun hA i) j
    have h2 : (A ^ 2) j i = (A ^ 2) i j := by
      simpa [Matrix.IsSymm] using congr_fun (congr_fun hA2 i) j
    rw [h1, h2]
  have hhad_self : A ⊙ A = A := by
    ext i j; by_cases hij : G.Adj i j <;> simp [A, Matrix.hadamard_apply, hij]
  have ht1 : (A ^ 6).trace = ∑ i : V, ∑ j : V, ((A ^ 3) i j) ^ 2 := by
    rw [show A ^ 6 = (A ^ 3) ^ 2 from by rw [← pow_mul], trace_sq_eq_sum_sq_of_isSymm hA3]
  have ht2 : (A ^ 2 * Matrix.diagonal (A ^ 4).diag).trace =
      ∑ i : V, (A ^ 2) i i * (∑ j : V, ((A ^ 2) i j) ^ 2) := by
    rw [show A ^ 4 = (A ^ 2) * (A ^ 2) from by rw [← pow_add], Matrix.trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.mul_diagonal, Matrix.diag_apply, Matrix.mul_apply]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hji : (A ^ 2) j i = (A ^ 2) i j := by
      simpa [Matrix.IsSymm] using congr_fun (congr_fun hA2 i) j
    rw [hji]; ring
  have ht3 : (Matrix.diagonal (A * Matrix.diagonal (A ^ 2).diag * A).diag * A ^ 2).trace =
      ∑ i : V, (∑ j : V, A i j * (A ^ 2) j j * A j i) * (A ^ 2) i i := by
    rw [Matrix.trace]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.diagonal_mul, Matrix.diag_apply, Matrix.mul_apply]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.mul_diagonal, Matrix.diag_apply]
  have ht4 : (A ^ 3 * Matrix.diagonal (A ^ 3).diag).trace = ∑ i : V, ((A ^ 3) i i) ^ 2 := by
    simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal, sq]
  have ht6 : ((A ⊙ (A ^ 2)) ^ 2).trace = ∑ i : V, ∑ j : V, (A i j * (A ^ 2) i j) ^ 2 := by
    rw [trace_sq_eq_sum_sq_of_isSymm hhad_symm]; simp [Matrix.hadamard_apply]
  rw [secondMomentScaleConst_def, ht1, ht2, ht3, ht4, ht6, hhad_self]

private lemma log_two_div_half_lt : Real.log (2 / (1 / 2 : ℝ)) < 7 / 5 := by
  rw [show (2 / (1 / 2 : ℝ)) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
  linarith [Real.log_two_lt_d9]

private lemma completeGraph_fin_three_constants :
    let G := (⊤ : SimpleGraph (Fin 3))
    let A := G.adjMatrix ℝ
    A ≠ 0 ∧ (A ^ 3).trace = 6 ∧ partialTraceAbsEntrySum A = 24 ∧
      secondMomentScaleConst A = 348 := by
  intro G A
  have hent (i j : Fin 3) : A i j = if i = j then 0 else 1 := by
    fin_cases i <;> fin_cases j <;> simp [A, G]
  have hsq (i j : Fin 3) : (A ^ 2) i j = if i = j then 2 else 1 := by
    rw [sq, Matrix.mul_apply, Fin.sum_univ_three]
    simp_rw [hent]; fin_cases i <;> fin_cases j <;> norm_num
  have hcu (i j : Fin 3) : (A ^ 3) i j = if i = j then 2 else 3 := by
    rw [pow_three, Matrix.mul_apply, Fin.sum_univ_three]
    simp_rw [← sq, hent, hsq]; fin_cases i <;> fin_cases j <;> norm_num
  have hne : A ≠ 0 := fun h0 ↦ by
    have := congr_fun (congr_fun h0 0) 1; rw [hent] at this; norm_num at this
  have htr : (A ^ 3).trace = 6 := by
    simp_rw [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three, hcu]; norm_num
  have habs : partialTraceAbsEntrySum A = 24 := by
    rw [partialTraceAbsEntrySum_eq_sum_cube_of_nonneg fun i j ↦ by
      rw [hent]; split_ifs <;> norm_num]
    simp only [Fin.sum_univ_three, hcu]; norm_num
  have hsc : secondMomentScaleConst A = 348 := by
    rw [secondMomentScaleConst_adjMatrix_eq G, htr]
    dsimp only [A] at hent hsq hcu; simp only [Fin.sum_univ_three, hent, hsq, hcu]; norm_num
  exact ⟨hne, htr, habs, hsc⟩

/-- Concrete finite-`n` Hoeffding and Bernstein `(ε, δ)` sample-complexity instantiations on
`⊤ : SimpleGraph (Fin 3)` (`(A ^ 3).trace = 6`, `1` triangle, `partialTraceAbsEntrySum A = 24`,
`secondMomentScaleConst A = 348`) at `ε = 1, δ = 1 / 2` under both
`uniformBoolSubsetMeasure (Fin 3) 2` (`t = 2, N = 3`) and
`bernoulliSubsetMeasure (Fin 3) ⟨1 / 2, _⟩` (`p₁ = 1 / 2, p₂ = 1 / 4`). -/
theorem completeGraph_fin_three_sampleComplexity_witness :
    let G := (⊤ : SimpleGraph (Fin 3))
    let A := G.adjMatrix ℝ
    let νunif := uniformBoolSubsetMeasure (Fin 3) 2 (by decide)
    let νbern := bernoulliSubsetMeasure (Fin 3) ⟨(1 / 2 : ℝ), by norm_num⟩
    partialTraceAbsEntrySum A = 24 ∧ secondMomentScaleConst A = 348 ∧
      ((partialTraceProdMeasure (Fin 3) 18371 νunif).real {ω | |partialTraceEst 3 2 18371 A
        partialTraceProdSubset partialTraceProdProbe ω - 6| ≤ 1} ≥ 1 / 2) ∧
      ((partialTraceProdMeasure (Fin 3) 511 νunif).real {ω | |(1 / 6 : ℝ) *
        partialTraceEst 3 2 511 A partialTraceProdSubset partialTraceProdProbe ω - 1| ≤ 1} ≥
        1 / 2) ∧
      ((partialTraceProdMeasure (Fin 3) 3384 νunif).real {ω | |partialTraceEst 3 2 3384 A
        partialTraceProdSubset partialTraceProdProbe ω - 6| ≤ 1} ≥ 1 / 2) ∧
      ((partialTraceProdMeasure (Fin 3) 103220 νbern).real {ω | |partialTraceEstByProb (1 / 2 : ℝ)
        103220 A partialTraceProdSubset partialTraceProdProbe ω - 6| ≤ 1} ≥ 1 / 2) ∧
      ((partialTraceProdMeasure (Fin 3) 8020 νbern).real {ω | |partialTraceEstByProb (1 / 2 : ℝ)
        8020 A partialTraceProdSubset partialTraceProdProbe ω - 6| ≤ 1} ≥ 1 / 2) := by
  intro G A νunif νbern
  obtain ⟨hne, htr, habs, hsc⟩ := completeGraph_fin_three_constants
  have htri : (G.cliqueFinset 3).card = 1 := completeGraph_fin_three_triangle_trace_witness.1
  have hlog := log_two_div_half_lt
  have hνulaw := isPairwiseSymmSubset_uniformBoolSubsetMeasure (Fin 3) 2 (by decide)
  have hνucard := ae_card_boolSubset_uniformBoolSubsetMeasure (Fin 3) 2 (by decide)
  have hνblaw := isPairwiseSymmSubset_bernoulliSubsetMeasure (Fin 3) ⟨(1 / 2 : ℝ), by norm_num⟩
  have h1 := prodMeasure_est_hoeffding (V := Fin 3) (t_card := 2) (n := 18371)
    (by decide) (by decide) (by decide) G.isSymm_adjMatrix hne hνulaw hνucard
    (ε := 1) one_pos (δ := 1 / 2) (by norm_num)
    (by rw [habs, Fintype.card_fin]; norm_num at hlog ⊢; linarith)
  have h2 := prodMeasure_clique_hoeffding G (t_card := 2) (n := 511)
    (by decide) (by decide) (by decide) hne hνulaw hνucard
    (ε := 1) one_pos (δ := 1 / 2) (by norm_num)
    (by rw [habs, Fintype.card_fin]; norm_num at hlog ⊢; linarith)
  have h3 := prodMeasure_est_bernstein (V := Fin 3) (t_card := 2) (n := 3384)
    (by decide) (by decide) (by decide) G.isSymm_adjMatrix hne hνulaw hνucard
    (ε := 1) one_pos (δ := 1 / 2) (by norm_num)
    (by rw [habs, hsc, htr, Fintype.card_fin]; norm_num at hlog ⊢; linarith)
  obtain ⟨hT4, hs4, hTi4, hxTi4, hxi4, hxl4⟩ := prodMeasure_bundle 103220 hνblaw
  have h4 := measureReal_abs_partialTraceEstByProb_sub_trace_le_ge_delta (n := 103220)
    (by decide) (by norm_num) G.isSymm_adjMatrix hne hT4 hs4 hTi4 hxTi4 hxi4 hxl4
    (ε := 1) one_pos (δ := 1 / 2) (by norm_num) (by rw [habs]; norm_num at hlog ⊢; linarith)
  obtain ⟨hT5, hs5, hTi5, hxTi5, hxi5, hxl5⟩ := prodMeasure_bundle 8020 hνblaw
  have h5 := measureReal_abs_partialTraceEstByProb_sub_trace_le_ge_delta_bernstein (n := 8020)
    (by norm_num) (by norm_num) (by positivity) le_rfl (by decide) G.isSymm_adjMatrix hne
    hT5 hs5 hTi5 hxTi5 hxi5 hxl5 (ε := 1) one_pos (δ := 1 / 2) (by norm_num)
    (by rw [habs, hsc, htr]; norm_num at hlog ⊢; linarith)
  have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  simp only [Fintype.card_fin] at h1 h2 h3
  rw [htr, hhalf] at h1 h3 h4 h5; rw [htri, Nat.cast_one, hhalf] at h2
  exact ⟨habs, hsc, h1, h2, h3, h4, h5⟩

private lemma diamondGraphFinFour_constants :
    let A := diamondGraphFinFour.adjMatrix ℝ
    A ≠ 0 ∧ (A ^ 3).trace = 12 ∧ partialTraceAbsEntrySum A = 66 ∧
      secondMomentScaleConst A = 1314 := by
  intro A
  have hent (i j : Fin 4) :
      A i j = if i ≠ j ∧ ¬ ((i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0)) then 1 else 0 := by
    simp [A, SimpleGraph.adjMatrix_apply, diamondGraphFinFour_adj]
  have hsq (i j : Fin 4) : (A ^ 2) i j =
      if (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 2) then 3
      else if (i = 0 ∨ i = 3) ∧ (j = 0 ∨ j = 3) then 2
      else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 2 else 1 := by
    rw [sq, Matrix.mul_apply, Fin.sum_univ_four]
    simp_rw [hent]; fin_cases i <;> fin_cases j <;> norm_num
  have hcu (i j : Fin 4) : (A ^ 3) i j =
      if (i = 0 ∨ i = 3) ∧ (j = 0 ∨ j = 3) then 2
      else if (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 2) then 4 else 5 := by
    rw [pow_three, Matrix.mul_apply, Fin.sum_univ_four]
    simp_rw [← sq, hent, hsq]; fin_cases i <;> fin_cases j <;> norm_num
  have hne : A ≠ 0 := fun h0 ↦ by
    have := congr_fun (congr_fun h0 0) 1; rw [hent] at this; norm_num at this
  have htr : (A ^ 3).trace = 12 := diamondGraphFinFour_triangle_trace_witness.2.2
  have habs : partialTraceAbsEntrySum A = 66 := by
    rw [partialTraceAbsEntrySum_eq_sum_cube_of_nonneg fun i j ↦ by
      rw [hent]; split_ifs <;> norm_num]
    simp only [Fin.sum_univ_four, hcu]; norm_num
  have hsc : secondMomentScaleConst A = 1314 := by
    rw [secondMomentScaleConst_adjMatrix_eq diamondGraphFinFour, htr]
    dsimp only [A] at hent hsq hcu; simp only [Fin.sum_univ_four, hent, hsq, hcu]; norm_num
  exact ⟨hne, htr, habs, hsc⟩

/-- Concrete finite-`n` Hoeffding and Bernstein `(ε, δ)` sample-complexity instantiations on
`diamondGraphFinFour` (`N = 4`, `2` triangles, `(A ^ 3).trace = 12`,
`partialTraceAbsEntrySum A = 66`, `secondMomentScaleConst A = 1314`) at `ε = 1, δ = 1 / 2` under
`uniformBoolSubsetMeasure (Fin 4) 2` (`t = 2`). -/
theorem diamondGraphFinFour_sampleComplexity_witness :
    let A := diamondGraphFinFour.adjMatrix ℝ
    let ν := uniformBoolSubsetMeasure (Fin 4) 2 (by decide)
    partialTraceAbsEntrySum A = 66 ∧ secondMomentScaleConst A = 1314 ∧
      ((partialTraceProdMeasure (Fin 4) 780596 ν).real {ω | |partialTraceEst 4 2 780596 A
        partialTraceProdSubset partialTraceProdProbe ω - 12| ≤ 1} ≥ 1 / 2) ∧
      ((partialTraceProdMeasure (Fin 4) 21684 ν).real {ω | |(1 / 6 : ℝ) *
        partialTraceEst 4 2 21684 A partialTraceProdSubset partialTraceProdProbe ω - 2| ≤ 1} ≥
        1 / 2) ∧
      ((partialTraceProdMeasure (Fin 4) 30017 ν).real {ω | |partialTraceEst 4 2 30017 A
        partialTraceProdSubset partialTraceProdProbe ω - 12| ≤ 1} ≥ 1 / 2) := by
  intro A ν
  obtain ⟨hne, htr, habs, hsc⟩ := diamondGraphFinFour_constants
  have htri : (diamondGraphFinFour.cliqueFinset 3).card = 2 :=
    diamondGraphFinFour_triangle_trace_witness.1
  have hlog := log_two_div_half_lt
  have hνlaw := isPairwiseSymmSubset_uniformBoolSubsetMeasure (Fin 4) 2 (by decide)
  have hνcard := ae_card_boolSubset_uniformBoolSubsetMeasure (Fin 4) 2 (by decide)
  have h1 := prodMeasure_est_hoeffding (V := Fin 4) (t_card := 2) (n := 780596)
    (by decide) (by decide) (by decide) diamondGraphFinFour.isSymm_adjMatrix hne hνlaw hνcard
    (ε := 1) one_pos (δ := 1 / 2) (by norm_num)
    (by rw [habs, Fintype.card_fin]; norm_num at hlog ⊢; linarith)
  have h2 := prodMeasure_clique_hoeffding diamondGraphFinFour (t_card := 2) (n := 21684)
    (by decide) (by decide) (by decide) hne hνlaw hνcard
    (ε := 1) one_pos (δ := 1 / 2) (by norm_num)
    (by rw [habs, Fintype.card_fin]; norm_num at hlog ⊢; linarith)
  have h3 := prodMeasure_est_bernstein (V := Fin 4) (t_card := 2) (n := 30017)
    (by decide) (by decide) (by decide) diamondGraphFinFour.isSymm_adjMatrix hne hνlaw hνcard
    (ε := 1) one_pos (δ := 1 / 2) (by norm_num)
    (by rw [habs, hsc, htr, Fintype.card_fin]; norm_num at hlog ⊢; linarith)
  have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  simp only [Fintype.card_fin] at h1 h2 h3
  rw [htr, hhalf] at h1 h3; rw [htri, Nat.cast_ofNat, hhalf] at h2
  exact ⟨habs, hsc, h1, h2, h3⟩

/-- Concrete discrepancy witness on `⊤ : SimpleGraph (Fin 3)` refuting a positive `+6` exponent on
`p₁` in the sample-complexity threshold: for every constant `C > 0`, at `ε = 1` and `δ = 1 / 2`,
there exists a Bernoulli coordinate-inclusion parameter `p : unitInterval` (`0 < p < 1`) such that
`n = 1` satisfies `C * (p : ℝ) ^ 6 * ε ^ (-2 : ℤ) * log (δ⁻¹) ≤ 1`, yet under
`partialTraceProdMeasure (Fin 3) 1 (bernoulliSubsetMeasure (Fin 3) p)` the event
`|partialTraceEstByProb p 1 A partialTraceProdSubset partialTraceProdProbe ω - (A ^ 3).trace| ≤ 1`
has probability strictly below `1 - δ = 1 / 2`. -/
theorem completeGraph_fin_three_sampleComplexity_erratum_witness (C : ℝ) (hC : 0 < C) :
    let G := (⊤ : SimpleGraph (Fin 3))
    let A := G.adjMatrix ℝ
    ∃ p : I, 0 < (p : ℝ) ∧ (p : ℝ) < 1 ∧
      C * (p : ℝ) ^ 6 * (1 : ℝ) ^ (-2 : ℤ) * Real.log ((1 / 2 : ℝ)⁻¹) ≤ ((1 : ℕ) : ℝ) ∧
      (partialTraceProdMeasure (Fin 3) 1 (bernoulliSubsetMeasure (Fin 3) p)).real
        {ω | |partialTraceEstByProb (p : ℝ) 1 A
          partialTraceProdSubset partialTraceProdProbe ω - (A ^ 3).trace| ≤ 1} <
        1 - (1 / 2 : ℝ) := by
  intro G A
  obtain ⟨m, hm⟩ := exists_nat_gt C
  let pval : ℝ := 1 / (8 * ((m : ℝ) + 1))
  have hm1_pos : (1 : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
  have hp_pos : 0 < pval := by dsimp only [pval]; positivity
  have hp_le_eighth : pval ≤ 1 / 8 := by
    dsimp only [pval]; exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
  have hp_lt_one : pval < 1 := lt_of_le_of_lt hp_le_eighth (by norm_num)
  let p : I := ⟨pval, hp_pos.le, hp_lt_one.le⟩
  refine ⟨p, hp_pos, hp_lt_one, ?_, ?_⟩
  · have hlog2_lt_one : Real.log ((1 / 2 : ℝ)⁻¹) < 1 := by
      rw [inv_div, div_one]; exact lt_trans Real.log_two_lt_d9 (by norm_num)
    have hpow_le : pval ^ 6 ≤ 1 / ((m : ℝ) + 1) := by
      have h1 : (m : ℝ) + 1 ≤ ((m : ℝ) + 1) ^ 6 := le_self_pow₀ hm1_pos (by decide)
      have h2 : ((m : ℝ) + 1) ^ 6 ≤ (8 * ((m : ℝ) + 1)) ^ 6 := by
        rw [mul_pow]; exact le_mul_of_one_le_left (by positivity) (by norm_num)
      dsimp only [pval]; rw [one_div_pow]
      exact one_div_le_one_div_of_le (by positivity) (h1.trans h2)
    rw [Nat.cast_one]
    change C * pval ^ 6 * (1 : ℝ) ^ (-2 : ℤ) * Real.log ((1 / 2 : ℝ)⁻¹) ≤ 1
    simp only [one_zpow, mul_one]
    calc C * pval ^ 6 * Real.log ((1 / 2 : ℝ)⁻¹)
        ≤ C * (1 / ((m : ℝ) + 1)) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpow_le hC.le) hlog2_lt_one.le
            (Real.log_nonneg (by norm_num)) (by positivity)
      _ = C / ((m : ℝ) + 1) := by ring
      _ ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  · let ν := bernoulliSubsetMeasure (Fin 3) p
    let μ := partialTraceProdMeasure (Fin 3) 1 ν
    have htr : (A ^ 3).trace = 6 := completeGraph_fin_three_constants.2.1
    have hT00 : IsPairwiseSymmSubset μ (partialTraceProdSubset 0 0) pval (pval ^ 2) :=
      isPairwiseSymmSubset_partialTraceProdSubset
        (isPairwiseSymmSubset_bernoulliSubsetMeasure (Fin 3) p) 0 0
    have hsub : {ω : partialTraceSampleSpace (Fin 3) 1 | |partialTraceEstByProb pval 1 A
        partialTraceProdSubset partialTraceProdProbe ω - (A ^ 3).trace| ≤ 1} ⊆
        {ω | (0 : Fin 3) ∈ partialTraceProdSubset 0 0 ω} ∪
          ({ω | (1 : Fin 3) ∈ partialTraceProdSubset 0 0 ω} ∪
            {ω | (2 : Fin 3) ∈ partialTraceProdSubset 0 0 ω}) := by
      intro ω hω; simp only [Set.mem_ofPred_eq, htr] at hω; by_contra hnot
      have hemp : partialTraceProdSubset 0 0 ω = ∅ := by
        ext i; simp only [Finset.notMem_empty, iff_false]
        fin_cases i
        · exact fun hi0 ↦ hnot (Or.inl hi0)
        · exact fun hi1 ↦ hnot (Or.inr (Or.inl hi1))
        · exact fun hi2 ↦ hnot (Or.inr (Or.inr hi2))
      have hq0 : partialTraceEstByProb pval 1 A
          partialTraceProdSubset partialTraceProdProbe ω = 0 := by
        rw [partialTraceEstByProb_apply, Fin.sum_univ_one, partialTraceSample_apply, hemp,
          partialTraceQuadForm_eq_sum_four]; simp
      rw [hq0] at hω; norm_num at hω
    calc μ.real {ω | |partialTraceEstByProb pval 1 A
            partialTraceProdSubset partialTraceProdProbe ω - (A ^ 3).trace| ≤ 1}
        ≤ μ.real ({ω | (0 : Fin 3) ∈ partialTraceProdSubset 0 0 ω} ∪
            ({ω | (1 : Fin 3) ∈ partialTraceProdSubset 0 0 ω} ∪
              {ω | (2 : Fin 3) ∈ partialTraceProdSubset 0 0 ω})) := measureReal_mono hsub
      _ ≤ μ.real {ω | (0 : Fin 3) ∈ partialTraceProdSubset 0 0 ω} +
            (μ.real {ω | (1 : Fin 3) ∈ partialTraceProdSubset 0 0 ω} +
              μ.real {ω | (2 : Fin 3) ∈ partialTraceProdSubset 0 0 ω}) :=
          (measureReal_union_le _ _).trans (add_le_add_right (measureReal_union_le _ _) _)
      _ = 3 * pval := by rw [hT00.prob_mem 0, hT00.prob_mem 1, hT00.prob_mem 2]; ring
      _ ≤ 3 * (1 / 8) := mul_le_mul_of_nonneg_left hp_le_eighth (by norm_num)
      _ < 1 - (1 / 2 : ℝ) := by norm_num

end SampleComplexityWitnesses

end Papers.arxiv_2606_22629
