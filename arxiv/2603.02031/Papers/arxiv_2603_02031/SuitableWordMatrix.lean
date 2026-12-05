module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Atreya Vedantam and Radha Krishna Ganti, "Characterization of Blind Code Rate Recovery in Linear
Block Codes", arXiv:2603.02031 (v1), https://arxiv.org/abs/2603.02031. Original paper copyright
(c) 2026 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Papers.arxiv_2603_02031.Algorithm
public import Papers.arxiv_2603_02031.ChannelModel
public import Papers.arxiv_2603_02031.ColumnErrorAnalysis

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

/-!
# Conditional Suitable-Codeword Law and Word-Matrix Column Error Expectation

This module closes the probabilistic bridge in Theorem 2 part (2) and Appendix B of Vedantam and
Ganti, *Characterization of Blind Code Rate Recovery in Linear Block Codes* (`arXiv:2603.02031v1`),
connecting the genuine product BPSK-AWGN conditional probability space of suitable codewords and
the `M_s`-row suitable word matrix directly to `condExpectedCodewordErrors`,
`expectedErrorColsExact`, `expectedErrorCols`, `estimatedCodeRate`, and the end-to-end six-step
blind code-rate recovery pipeline.

## Main declarations

- `Papers.arxiv_2603_02031.unreliableFrameBits_eq_unreliableBitCount`: exact unification of
  `Algorithm.unreliableFrameBits` and `ColumnErrorAnalysis.unreliableBitCount`.
- `Papers.arxiv_2603_02031.suitableEvent`, `Papers.arxiv_2603_02031.suitableCodewordLaw`,
  `Papers.arxiv_2603_02031.isProbabilityMeasure_suitableCodewordLaw`,
  `Papers.arxiv_2603_02031.codewordErrorCount`: conditional probability measure on received
  codewords with at most `t₂` unreliable bits and per-codeword hard-decision error count.
- `Papers.arxiv_2603_02031.measureReal_bit_error_and_suitable`,
  `Papers.arxiv_2603_02031.measureReal_suitableCodewordLaw_bit_error`,
  `Papers.arxiv_2603_02031.integral_codewordErrorCount_suitableCodewordLaw`: single-coordinate
  conditional bit-error probability `E[E | K ≤ t₂] / n` and exact conditional expected codeword
  errors `∫ r, codewordErrorCount c r ∂(suitableCodewordLaw c t₁ t₂ σ) = E[E | K ≤ t₂]`.
- `Papers.arxiv_2603_02031.suitableWordMatrixLaw`, `Papers.arxiv_2603_02031.colHasError`,
  `Papers.arxiv_2603_02031.errorColCount`,
  `Papers.arxiv_2603_02031.measureReal_suitableWordMatrixLaw_not_colHasError`,
  `Papers.arxiv_2603_02031.measureReal_suitableWordMatrixLaw_colHasError`,
  `Papers.arxiv_2603_02031.integral_errorColCount_suitableWordMatrixLaw`: genuine `M_s`-row
  product measure and exact expectation `E[C] = expectedErrorColsExact n M_s t₁ t₂ σ`
  (`\eqref{ecog}`–`\eqref{pc1is0}`).
- `Papers.arxiv_2603_02031.expectedErrorColsExact_sub_expectedErrorCols_bounds`,
  `Papers.arxiv_2603_02031.expectedErrorColsExact_lt_n`,
  `Papers.arxiv_2603_02031.expectedErrorCols_lt_n`,
  `Papers.arxiv_2603_02031.codeRate_le_estimatedCodeRate_expectedErrorColsExact`,
  `Papers.arxiv_2603_02031.codeRate_le_estimatedCodeRate_expectedErrorCols`,
  `Papers.arxiv_2603_02031.codeRate_eq_estimatedCodeRate_expectedErrorColsExact`,
  `Papers.arxiv_2603_02031.codeRate_eq_estimatedCodeRate_expectedErrorCols`,
  `Papers.arxiv_2603_02031.measureReal_suitableCodewordLaw_unreliableBitCount_eq`,
  `Papers.arxiv_2603_02031.measureReal_unreliableBitCount_lt_eq`,
  `Papers.arxiv_2603_02031.blindCodeRateRecovery`,
  `Papers.arxiv_2603_02031.blindCodeRateRecovery_eq_one_of_estimatedRank_eq_n`,
  `Papers.arxiv_2603_02031.exists_suitableWordMatrix_expectedErrorCols_witness`: non-asymptotic
  remainder bound bridging `expectedErrorColsExact` to eq. `\eqref{ec}`, truncated Binomial PMF,
  strict-threshold CDF, bias-corrected code-rate identities (`\eqref{cresttheory}`), end-to-end
  six-step pipeline, and an unconditional non-degenerate `[3, 2]` witness.

## Source correspondence

- `withappendices.tex`: Section III (Steps 1–6), Section IV
  Theorem 2 part (2) (lines 198–216, eqs. `\eqref{ec}`, `\eqref{ecapprox}`), Section IV
  bias-corrected code rate (`\eqref{cresttheory}`), Section V (line 287), and Appendix B (Proof of
  Theorem 2, lines 350–412, eqs. `\eqref{ecog}`, `\eqref{pc1is0}`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2603_02031

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

noncomputable section

/-! ### Unifying unreliable bit counts across Algorithm and ColumnErrorAnalysis -/

/-- Exact agreement between `Algorithm.unreliableFrameBits` and
`ColumnErrorAnalysis.unreliableBitCount` on any received frame `r : Fin n → ℝ`. -/
theorem unreliableFrameBits_eq_unreliableBitCount {n : ℕ} (t₁ : ℝ) (r : Fin n → ℝ) :
    unreliableFrameBits t₁ r = unreliableBitCount t₁ r := by
  rw [unreliableFrameBits_def, unreliableBitCount_def, Finset.filter_congr_decidable]

/-! ### Conditional suitable-codeword law and codeword bit-error count -/

/-- Suitability event `{r | unreliableBitCount t₁ r ≤ t₂}` on `Fin n → ℝ`. -/
@[expose] def suitableEvent (n : ℕ) (t₁ : ℝ) (t₂ : ℕ) : Set (Fin n → ℝ) :=
  {r | unreliableBitCount t₁ r ≤ t₂}

/-- Definitional expansion of `Papers.arxiv_2603_02031.suitableEvent`. -/
theorem suitableEvent_def (n : ℕ) (t₁ : ℝ) (t₂ : ℕ) :
    suitableEvent n t₁ t₂ = {r | unreliableBitCount t₁ r ≤ t₂} :=
  rfl

/-- The suitability event `{r | unreliableBitCount t₁ r ≤ t₂}` is measurable. -/
theorem measurableSet_suitableEvent (n : ℕ) (t₁ : ℝ) (t₂ : ℕ) :
    MeasurableSet (suitableEvent n t₁ t₂) := by
  rw [suitableEvent_def]
  have hmeas : Measurable (unreliableBitCount (n := n) t₁) := by
    have hfun : (unreliableBitCount (n := n) t₁) =
        fun r : Fin n → ℝ ↦ ∑ i : Fin n, if |r i| < t₁ then (1 : ℕ) else 0 := by
      ext r
      rw [unreliableBitCount_def, Finset.card_filter]
    rw [hfun]
    refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
    exact Measurable.ite
      (measurableSet_lt (continuous_abs.measurable.comp (measurable_pi_apply i)) measurable_const)
      measurable_const measurable_const
  exact (measurableSet_Iic : MeasurableSet (Set.Iic t₂)).preimage hmeas

/-- Conditional probability law of a received codeword `r : Fin n → ℝ` given suitability
`unreliableBitCount t₁ r ≤ t₂` under the product BPSK-AWGN law `awgnCodewordLaw c ⟨σ², _⟩`. -/
@[expose] def suitableCodewordLaw {n : ℕ} (c : Fin n → ZMod 2) (t₁ : ℝ) (t₂ : ℕ) (σ : ℝ) :
    Measure (Fin n → ℝ) :=
  ProbabilityTheory.cond (awgnCodewordLaw c ⟨σ ^ 2, sq_nonneg σ⟩) (suitableEvent n t₁ t₂)

/-- Definitional expansion of `Papers.arxiv_2603_02031.suitableCodewordLaw`. -/
theorem suitableCodewordLaw_def {n : ℕ} (c : Fin n → ZMod 2) (t₁ : ℝ) (t₂ : ℕ) (σ : ℝ) :
    suitableCodewordLaw c t₁ t₂ σ =
      ProbabilityTheory.cond (awgnCodewordLaw c ⟨σ ^ 2, sq_nonneg σ⟩) (suitableEvent n t₁ t₂) :=
  rfl

/-- For `t₁ ≥ 0` and `σ > 0`, the suitability event has strictly positive probability, so
`suitableCodewordLaw c t₁ t₂ σ` is a genuine probability measure. -/
theorem isProbabilityMeasure_suitableCodewordLaw {n : ℕ} (c : Fin n → ZMod 2)
    {t₁ σ : ℝ} (ht₁ : 0 ≤ t₁) (hσ : 0 < σ) (t₂ : ℕ) :
    IsProbabilityMeasure (suitableCodewordLaw c t₁ t₂ σ) := by
  set v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  rw [suitableCodewordLaw_def]
  have hpu0 : 0 ≤ unreliableProb t₁ σ := unreliableProb_nonneg ht₁ hσ
  have hpu1 : unreliableProb t₁ σ < 1 := unreliableProb_lt_one
  have hcdf_pos : 0 < binomCdf t₂ n (unreliableProb t₁ σ) := binomCdf_pos hpu0 hpu1
  have hreal_pos :
      0 < (awgnCodewordLaw c v).real (suitableEvent n t₁ t₂) := by
    rw [suitableEvent_def]
    exact (measureReal_unreliableBitCount_le_eq c ht₁ hσ t₂).symm ▸ hcdf_pos
  have hne : awgnCodewordLaw c v (suitableEvent n t₁ t₂) ≠ 0 := by
    intro h0
    rw [measureReal_def, h0, ENNReal.toReal_zero] at hreal_pos
    exact lt_irrefl 0 hreal_pos
  have hle : awgnCodewordLaw c v (suitableEvent n t₁ t₂) ≤ 1 :=
    (measure_mono (Set.subset_univ _)).trans_eq
      (instIsProbabilityMeasureAwgnCodewordLaw c v).measure_univ
  have htop : awgnCodewordLaw c v (suitableEvent n t₁ t₂) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top hle
  exact ProbabilityTheory.cond_isProbabilityMeasure_of_finite hne htop

/-- Number of hard-decision bit errors `hammingDist (hardDecisionVec r) c` in received codeword
`r : Fin n → ℝ` relative to transmitted codeword `c : Fin n → ZMod 2`. -/
@[expose] def codewordErrorCount {n : ℕ} (c : Fin n → ZMod 2) (r : Fin n → ℝ) : ℕ :=
  hammingDist (hardDecisionVec r) c

/-- Definitional expansion of `Papers.arxiv_2603_02031.codewordErrorCount`. -/
theorem codewordErrorCount_def {n : ℕ} (c : Fin n → ZMod 2) (r : Fin n → ℝ) :
    codewordErrorCount c r = hammingDist (hardDecisionVec r) c :=
  rfl

/-! ### Conditional single-coordinate error probability and expected codeword errors -/

private lemma measurableSet_coord_and_erase_card_le {n : ℕ} (j : Fin n) {B : Set ℝ}
    (hB : MeasurableSet B) (m : ℕ) (t₁ : ℝ) :
    MeasurableSet
      {r : Fin n → ℝ | r j ∈ B ∧ ((Finset.univ.erase j).filter (fun i ↦ |r i| < t₁)).card ≤ m} := by
  have h1 : MeasurableSet {r : Fin n → ℝ | r j ∈ B} := hB.preimage (measurable_pi_apply j)
  have hmeas : Measurable
      (fun r : Fin n → ℝ ↦ ((Finset.univ.erase j).filter (fun i ↦ |r i| < t₁)).card) := by
    have hfun :
        (fun r : Fin n → ℝ ↦ ((Finset.univ.erase j).filter (fun i ↦ |r i| < t₁)).card) =
          fun r : Fin n → ℝ ↦ ∑ i ∈ Finset.univ.erase j, if |r i| < t₁ then (1 : ℕ) else 0 := by
      ext r
      rw [Finset.card_filter]
    rw [hfun]
    refine Finset.measurable_sum (Finset.univ.erase j) fun i _ ↦ ?_
    exact Measurable.ite
      (measurableSet_lt (continuous_abs.measurable.comp (measurable_pi_apply i)) measurable_const)
      measurable_const measurable_const
  have h2 :
      MeasurableSet
        {r : Fin n → ℝ | ((Finset.univ.erase j).filter (fun i ↦ |r i| < t₁)).card ≤ m} :=
    (measurableSet_Iic : MeasurableSet (Set.Iic m)).preimage hmeas
  exact h1.inter h2

private lemma measureReal_awgnCodewordLaw_coord_and_erase_card_le {n : ℕ}
    (c : Fin n → ZMod 2) (j : Fin n) {B : Set ℝ} (hB : MeasurableSet B) (m : ℕ)
    {t₁ σ : ℝ} (ht₁ : 0 ≤ t₁) (hσ : 0 < σ) :
    (awgnCodewordLaw c ⟨σ ^ 2, sq_nonneg σ⟩).real
        {r | r j ∈ B ∧ ((Finset.univ.erase j).filter (fun i ↦ |r i| < t₁)).card ≤ m} =
      (awgnBitLaw (c j) ⟨σ ^ 2, sq_nonneg σ⟩).real B *
        binomCdf m (n - 1) (unreliableProb t₁ σ) := by
  classical
  set v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  set U : Set ℝ := {x : ℝ | |x| < t₁}
  have hU_meas : MeasurableSet U :=
    measurableSet_lt continuous_abs.measurable measurable_const
  have hU_prob : ∀ i : Fin n, (awgnBitLaw (c i) v).real U = unreliableProb t₁ σ := by
    intro i
    have hset : U = {x : ℝ | isUnreliableBit t₁ x} := rfl
    rw [hset]
    exact measureReal_isUnreliableBit (c i) ht₁ hσ
  have hU_compl_prob : ∀ i : Fin n, (awgnBitLaw (c i) v).real Uᶜ = 1 - unreliableProb t₁ σ := by
    intro i
    rw [measureReal_compl hU_meas, probReal_univ, hU_prob i]
  let rect : Finset (Fin n) → Set (Fin n → ℝ) := fun s ↦
    Set.univ.pi fun i ↦ if i = j then B else if i ∈ s then U else Uᶜ
  have hrect_meas : ∀ s : Finset (Fin n), MeasurableSet (rect s) := fun s ↦ by
    refine MeasurableSet.univ_pi fun i ↦ ?_
    split_ifs <;> [exact hB; exact hU_meas; exact hU_meas.compl]
  have hrect_eq : ∀ s : Finset (Fin n), s ⊆ Finset.univ.erase j →
      {r : Fin n → ℝ | r j ∈ B ∧ (Finset.univ.erase j).filter (fun i ↦ |r i| < t₁) = s} =
        rect s := by
    intro s hs
    have hj_not : j ∉ s := fun hj ↦ (Finset.mem_erase.mp (hs hj)).1 rfl
    ext r
    simp only [Set.mem_ofPred_eq, Finset.ext_iff, Finset.mem_filter, Finset.mem_erase,
      Finset.mem_univ, and_true, rect, Set.mem_univ_pi]
    constructor
    · rintro ⟨hrj, hfilt⟩ i
      by_cases hij : i = j
      · subst hij
        simpa using hrj
      · simp only [hij, ↓reduceIte]
        by_cases his : i ∈ s
        · simp only [his, ↓reduceIte]
          exact ((hfilt i).mpr his).2
        · simp only [his, ↓reduceIte]
          exact fun hri ↦ his ((hfilt i).mp ⟨hij, hri⟩)
    · intro hrect
      refine ⟨?_, fun i ↦ ?_⟩
      · have hj := hrect j
        simpa using hj
      · constructor
        · rintro ⟨hij, hri⟩
          have hi := hrect i
          simp only [hij, ↓reduceIte] at hi
          by_contra his
          simp only [his, ↓reduceIte] at hi
          exact hi hri
        · intro his
          have hij : i ≠ j := fun h ↦ hj_not (h ▸ his)
          have hi := hrect i
          simp only [hij, his, ↓reduceIte] at hi
          exact ⟨hij, hi⟩
  have hrect_measReal : ∀ (k : ℕ) (s : Finset (Fin n)),
      s ∈ Finset.powersetCard k (Finset.univ.erase j) →
      (awgnCodewordLaw c v).real (rect s) =
        (awgnBitLaw (c j) v).real B *
          (unreliableProb t₁ σ ^ k * (1 - unreliableProb t₁ σ) ^ (n - 1 - k)) := by
    intro k s hs
    rw [Finset.mem_powersetCard] at hs
    rcases hs with ⟨hs_sub, hs_card⟩
    have hj_not_erase : j ∉ Finset.univ.erase j := Finset.notMem_erase j Finset.univ
    rw [awgnCodewordLaw_def, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
    simp only [← measureReal_def]
    have huniv : Finset.univ = insert j (Finset.univ.erase j) :=
      (Finset.insert_erase (Finset.mem_univ j)).symm
    have hprod_split :
        (∏ i : Fin n, (awgnBitLaw (c i) v).real (if i = j then B else if i ∈ s then U else Uᶜ)) =
          (awgnBitLaw (c j) v).real B *
            ∏ i ∈ Finset.univ.erase j, (awgnBitLaw (c i) v).real (if i ∈ s then U else Uᶜ) := by
      conv_lhs => rw [huniv, Finset.prod_insert hj_not_erase]
      simp only [↓reduceIte]
      congr 1
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hij : i ≠ j := (Finset.mem_erase.mp hi).1
      simp [hij]
    have herase_split :
        (∏ i ∈ Finset.univ.erase j, (awgnBitLaw (c i) v).real (if i ∈ s then U else Uᶜ)) =
          (∏ i ∈ s, (awgnBitLaw (c i) v).real U) *
            (∏ i ∈ (Finset.univ.erase j) \ s, (awgnBitLaw (c i) v).real Uᶜ) := by
      have hunion : Finset.univ.erase j = s ∪ ((Finset.univ.erase j) \ s) :=
        (Finset.union_sdiff_of_subset hs_sub).symm
      have hdisj : Disjoint s ((Finset.univ.erase j) \ s) := Finset.disjoint_sdiff
      calc
        (∏ i ∈ Finset.univ.erase j, (awgnBitLaw (c i) v).real (if i ∈ s then U else Uᶜ))
            = (∏ i ∈ s, (awgnBitLaw (c i) v).real (if i ∈ s then U else Uᶜ)) *
                (∏ i ∈ (Finset.univ.erase j) \ s,
                  (awgnBitLaw (c i) v).real (if i ∈ s then U else Uᶜ)) := by
              conv_lhs => rw [hunion, Finset.prod_union hdisj]
        _ = (∏ i ∈ s, (awgnBitLaw (c i) v).real U) *
              (∏ i ∈ (Finset.univ.erase j) \ s, (awgnBitLaw (c i) v).real Uᶜ) := by
              congr 1
              · refine Finset.prod_congr rfl fun i hi ↦ by simp [hi]
              · refine Finset.prod_congr rfl fun i hi ↦ ?_
                have hnot : i ∉ s := (Finset.mem_sdiff.mp hi).2
                simp [hnot]
    have hp1 : (∏ i ∈ s, (awgnBitLaw (c i) v).real U) = unreliableProb t₁ σ ^ k := by
      simp [hU_prob, hs_card]
    have hp2 : (∏ i ∈ (Finset.univ.erase j) \ s, (awgnBitLaw (c i) v).real Uᶜ) =
        (1 - unreliableProb t₁ σ) ^ (n - 1 - k) := by
      have hcard_sdiff : ((Finset.univ.erase j) \ s).card = n - 1 - k := by
        rw [Finset.card_sdiff_of_subset hs_sub, Finset.card_erase_of_mem (Finset.mem_univ j),
          Finset.card_fin, hs_card]
      simp [hU_compl_prob, hcard_sdiff]
    rw [hprod_split, herase_split, hp1, hp2]
  have hlayer_meas : ∀ k : ℕ,
      MeasurableSet
        {r : Fin n → ℝ | r j ∈ B ∧ ((Finset.univ.erase j).filter (fun i ↦ |r i| < t₁)).card = k} :=
    fun k ↦ by
      have heq :
          {r : Fin n → ℝ |
              r j ∈ B ∧ ((Finset.univ.erase j).filter (fun i ↦ |r i| < t₁)).card = k} =
            ⋃ s ∈ Finset.powersetCard k (Finset.univ.erase j), rect s := by
        ext r
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_powersetCard]
        constructor
        · rintro ⟨hrj, hcard⟩
          refine ⟨(Finset.univ.erase j).filter (fun i ↦ |r i| < t₁),
            ⟨Finset.filter_subset _ _, hcard⟩, ?_⟩
          rw [← hrect_eq _ (Finset.filter_subset _ _)]
          exact ⟨hrj, rfl⟩
        · rintro ⟨s, ⟨hs_sub, hs_card⟩, hr⟩
          rw [← hrect_eq s hs_sub] at hr
          exact ⟨hr.1, hr.2 ▸ hs_card⟩
      rw [heq]
      exact Finset.measurableSet_biUnion _ fun s _ ↦ hrect_meas s
  have hlayer_measReal : ∀ k : ℕ,
      (awgnCodewordLaw c v).real
          {r : Fin n → ℝ |
            r j ∈ B ∧ ((Finset.univ.erase j).filter (fun i ↦ |r i| < t₁)).card = k} =
        (awgnBitLaw (c j) v).real B *
          ((Nat.choose (n - 1) k : ℝ) * unreliableProb t₁ σ ^ k *
            (1 - unreliableProb t₁ σ) ^ (n - 1 - k)) := by
    intro k
    have heq :
        {r : Fin n → ℝ |
            r j ∈ B ∧ ((Finset.univ.erase j).filter (fun i ↦ |r i| < t₁)).card = k} =
          ⋃ s ∈ Finset.powersetCard k (Finset.univ.erase j), rect s := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_powersetCard]
      constructor
      · rintro ⟨hrj, hcard⟩
        refine ⟨(Finset.univ.erase j).filter (fun i ↦ |r i| < t₁),
          ⟨Finset.filter_subset _ _, hcard⟩, ?_⟩
        rw [← hrect_eq _ (Finset.filter_subset _ _)]
        exact ⟨hrj, rfl⟩
      · rintro ⟨s, ⟨hs_sub, hs_card⟩, hr⟩
        rw [← hrect_eq s hs_sub] at hr
        exact ⟨hr.1, hr.2 ▸ hs_card⟩
    have hdisj : Set.PairwiseDisjoint
        (Finset.powersetCard k (Finset.univ.erase j) : Set (Finset (Fin n))) rect := by
      intro s₁ hs₁ s₂ hs₂ hne
      rw [Function.onFun, Set.disjoint_left]
      intro r hr₁ hr₂
      rw [Finset.mem_coe, Finset.mem_powersetCard] at hs₁ hs₂
      rw [← hrect_eq s₁ hs₁.1] at hr₁
      rw [← hrect_eq s₂ hs₂.1] at hr₂
      exact hne (hr₁.2.symm.trans hr₂.2)
    rw [heq, measureReal_biUnion_finset hdisj fun s _ ↦ hrect_meas s,
      Finset.sum_congr rfl (fun s hs ↦ hrect_measReal k s hs), Finset.sum_const,
      Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin,
      nsmul_eq_mul]
    ring
  have hdecomp :
      {r : Fin n → ℝ | r j ∈ B ∧ ((Finset.univ.erase j).filter (fun i ↦ |r i| < t₁)).card ≤ m} =
        ⋃ k ∈ Finset.range (m + 1),
          {r : Fin n → ℝ |
            r j ∈ B ∧ ((Finset.univ.erase j).filter (fun i ↦ |r i| < t₁)).card = k} := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, Nat.lt_succ_iff]
    exact ⟨fun ⟨hrj, hle⟩ ↦ ⟨_, hle, hrj, rfl⟩, fun ⟨k, hle, hrj, heq⟩ ↦ ⟨hrj, heq ▸ hle⟩⟩
  have hdisj_k : Set.PairwiseDisjoint (Finset.range (m + 1) : Set ℕ)
      fun k ↦ {r : Fin n → ℝ |
        r j ∈ B ∧ ((Finset.univ.erase j).filter (fun i ↦ |r i| < t₁)).card = k} := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro r hr₁ hr₂
    exact hne (hr₁.2.symm.trans hr₂.2)
  rw [hdecomp, measureReal_biUnion_finset hdisj_k (fun k _ ↦ hlayer_meas k),
    Finset.sum_congr rfl (fun k _ ↦ hlayer_measReal k), ← Finset.mul_sum, binomCdf_def]

/-- Exact joint probability on `awgnCodewordLaw` that coordinate `j` suffers a hard-decision bit
error and the received codeword is suitable (`unreliableBitCount t₁ r ≤ t₂`). -/
theorem measureReal_bit_error_and_suitable {n : ℕ} (_hn : 0 < n) {t₂ : ℕ} (ht₂ : 0 < t₂)
    (c : Fin n → ZMod 2) (j : Fin n) {t₁ σ : ℝ} (ht₁ : 0 ≤ t₁) (hσ : 0 < σ) :
    (awgnCodewordLaw c ⟨σ ^ 2, sq_nonneg σ⟩).real
      ({r | hardDecision (r j) ≠ c j} ∩ suitableEvent n t₁ t₂) =
      unreliableErrorJointProb t₁ σ * binomCdf (t₂ - 1) (n - 1) (unreliableProb t₁ σ) +
        reliableErrorJointProb t₁ σ * binomCdf t₂ (n - 1) (unreliableProb t₁ σ) := by
  classical
  set v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  let B₁ : Set ℝ := {x : ℝ | hardDecision x ≠ c j ∧ isUnreliableBit t₁ x}
  let B₂ : Set ℝ := {x : ℝ | hardDecision x ≠ c j ∧ ¬ isUnreliableBit t₁ x}
  have herr_meas : MeasurableSet {x : ℝ | hardDecision x ≠ c j} :=
    (measurableSet_singleton (c j)).compl.preimage measurable_hardDecision
  have hB₁_meas : MeasurableSet B₁ := herr_meas.inter (measurableSet_isUnreliableBit t₁)
  have hB₂_meas : MeasurableSet B₂ := herr_meas.inter (measurableSet_isUnreliableBit t₁).compl
  let E₁ : Set (Fin n → ℝ) :=
    {r | r j ∈ B₁ ∧ ((Finset.univ.erase j).filter (fun i ↦ |r i| < t₁)).card ≤ t₂ - 1}
  let E₂ : Set (Fin n → ℝ) :=
    {r | r j ∈ B₂ ∧ ((Finset.univ.erase j).filter (fun i ↦ |r i| < t₁)).card ≤ t₂}
  have hE₂_meas : MeasurableSet E₂ := measurableSet_coord_and_erase_card_le j hB₂_meas t₂ t₁
  have hdisj : Disjoint E₁ E₂ := by
    rw [Set.disjoint_left]
    intro r hr₁ hr₂
    exact hr₂.1.2 hr₁.1.2
  have hunion : ({r : Fin n → ℝ | hardDecision (r j) ≠ c j} ∩ suitableEvent n t₁ t₂) = E₁ ∪ E₂ := by
    ext r
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, suitableEvent_def, Set.mem_union,
      E₁, E₂, B₁, B₂]
    have hcount :
        unreliableBitCount t₁ r =
          (if |r j| < t₁ then 1 else 0) +
            ((Finset.univ.erase j).filter (fun i ↦ |r i| < t₁)).card := by
      rw [unreliableBitCount_def, Finset.card_filter, Finset.card_filter,
        ← Finset.add_sum_erase Finset.univ
          (fun i : Fin n ↦ if |r i| < t₁ then 1 else 0) (Finset.mem_univ j)]
    rw [hcount]
    by_cases hj : isUnreliableBit t₁ (r j)
    · have hj_abs : |r j| < t₁ := hj
      simp only [hj, hj_abs, ↓reduceIte, not_true_eq_false, and_false, false_and, or_false,
        and_true]
      exact and_congr_right fun _ ↦ by omega
    · have hj_abs : ¬ |r j| < t₁ := hj
      simp only [hj, hj_abs, ↓reduceIte, not_false_eq_true, and_false, false_and, false_or,
        and_true, zero_add]
  rw [hunion, measureReal_union hdisj hE₂_meas]
  have h1 : (awgnCodewordLaw c v).real E₁ =
      unreliableErrorJointProb t₁ σ * binomCdf (t₂ - 1) (n - 1) (unreliableProb t₁ σ) := by
    rw [measureReal_awgnCodewordLaw_coord_and_erase_card_le c j hB₁_meas (t₂ - 1) ht₁ hσ,
      measureReal_error_and_unreliable (c j) ht₁ hσ]
  have h2 : (awgnCodewordLaw c v).real E₂ =
      reliableErrorJointProb t₁ σ * binomCdf t₂ (n - 1) (unreliableProb t₁ σ) := by
    rw [measureReal_awgnCodewordLaw_coord_and_erase_card_le c j hB₂_meas t₂ ht₁ hσ,
      measureReal_error_and_reliable (c j) ht₁ hσ]
  rw [h1, h2]

/-- Single-coordinate conditional bit-error probability on `suitableCodewordLaw`: for every
coordinate `j : Fin n`, the conditional bit-error probability equals
`condExpectedCodewordErrors t₁ t₂ n σ / n`. -/
theorem measureReal_suitableCodewordLaw_bit_error {n : ℕ} (hn : 0 < n) {t₂ : ℕ} (ht₂ : 0 < t₂)
    (c : Fin n → ZMod 2) (j : Fin n) {t₁ σ : ℝ} (ht₁ : 0 < t₁) (hσ : 0 < σ) :
    (suitableCodewordLaw c t₁ t₂ σ).real {r | hardDecision (r j) ≠ c j} =
      condExpectedCodewordErrors t₁ t₂ n σ / (n : ℝ) := by
  set μ := awgnCodewordLaw c ⟨σ ^ 2, sq_nonneg σ⟩
  set S := suitableEvent n t₁ t₂
  set A : Set (Fin n → ℝ) := {r | hardDecision (r j) ≠ c j}
  have hS_meas : MeasurableSet S := measurableSet_suitableEvent n t₁ t₂
  have hcond :
      (suitableCodewordLaw c t₁ t₂ σ).real A = μ.real (A ∩ S) / μ.real S := by
    rw [suitableCodewordLaw_def, measureReal_def, ProbabilityTheory.cond_apply hS_meas μ A,
      ENNReal.toReal_mul, ENNReal.toReal_inv, Set.inter_comm, ← measureReal_def, ← measureReal_def,
      div_eq_inv_mul]
  rw [hcond, measureReal_bit_error_and_suitable hn ht₂ c j ht₁.le hσ]
  dsimp only [S]
  rw [suitableEvent_def, measureReal_unreliableBitCount_le_eq c ht₁.le hσ t₂,
    condExpectedCodewordErrors_eq hn ht₂]
  have hpu : unreliableProb t₁ σ ≠ 0 := (unreliableProb_pos ht₁ hσ).ne'
  have hpr : reliableProb t₁ σ ≠ 0 := (reliableProb_pos (t₁ := t₁) (σ := σ)).ne'
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hpeu : condErrorProbGivenUnreliable t₁ σ * unreliableProb t₁ σ =
      unreliableErrorJointProb t₁ σ := by
    rw [condErrorProbGivenUnreliable_def, div_mul_cancel₀ _ hpu]
  have hper : condErrorProbGivenReliable t₁ σ * reliableProb t₁ σ =
      reliableErrorJointProb t₁ σ := by
    rw [condErrorProbGivenReliable_def, div_mul_cancel₀ _ hpr]
  rw [mul_assoc (n : ℝ) (condErrorProbGivenUnreliable t₁ σ), hpeu,
    mul_assoc (n : ℝ) (condErrorProbGivenReliable t₁ σ), hper]
  field_simp [hn_ne]

/-- Exact conditional expected number of bit errors per suitable codeword:
`∫ r, codewordErrorCount c r ∂(suitableCodewordLaw c t₁ t₂ σ) =
  condExpectedCodewordErrors t₁ t₂ n σ`. -/
theorem integral_codewordErrorCount_suitableCodewordLaw {n : ℕ} (hn : 0 < n)
    {t₂ : ℕ} (ht₂ : 0 < t₂) (c : Fin n → ZMod 2) {t₁ σ : ℝ} (ht₁ : 0 < t₁) (hσ : 0 < σ) :
    ∫ r, (codewordErrorCount c r : ℝ) ∂(suitableCodewordLaw c t₁ t₂ σ) =
      condExpectedCodewordErrors t₁ t₂ n σ := by
  let ν := suitableCodewordLaw c t₁ t₂ σ
  have : IsProbabilityMeasure ν := isProbabilityMeasure_suitableCodewordLaw c ht₁.le hσ t₂
  let E : Fin n → Set (Fin n → ℝ) := fun j ↦ {r | hardDecision (r j) ≠ c j}
  have hE_meas : ∀ j : Fin n, MeasurableSet (E j) := fun j ↦
    (measurableSet_singleton (c j)).compl.preimage
      (measurable_hardDecision.comp (measurable_pi_apply j))
  have hE_int : ∀ j : Fin n, Integrable (fun r : Fin n →
    ℝ ↦ (E j).indicator (fun _ ↦ (1 : ℝ)) r) ν :=
    fun j ↦ (integrable_const (1 : ℝ)).indicator (hE_meas j)
  have hsum_fn : (fun r : Fin n → ℝ ↦ (codewordErrorCount c r : ℝ)) =
      fun r : Fin n → ℝ ↦ ∑ j : Fin n, (E j).indicator (fun _ ↦ (1 : ℝ)) r := by
    ext r
    rw [codewordErrorCount_def]
    change ((Finset.univ.filter fun j : Fin n ↦ hardDecision (r j) ≠ c j).card : ℝ) = _
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : hardDecision (r j) ≠ c j
    · simp [E, hj]
    · simp [E, hj]
  rw [hsum_fn, MeasureTheory.integral_finsetSum Finset.univ (fun j _ ↦ hE_int j)]
  have hterm : ∀ j : Fin n,
      (∫ r : Fin n → ℝ, (E j).indicator (fun _ ↦ (1 : ℝ)) r ∂ν) =
        condExpectedCodewordErrors t₁ t₂ n σ / (n : ℝ) := by
    intro j
    rw [integral_indicator_const (1 : ℝ) (hE_meas j), smul_eq_mul, mul_one]
    exact measureReal_suitableCodewordLaw_bit_error hn ht₂ c j ht₁ hσ
  rw [Finset.sum_congr rfl (fun j _ ↦ hterm j), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_pos.mpr hn).ne']

/-! ### `M_s`-row suitable word-matrix product law and exact `E[C]` -/

/-- Independent `M_s`-row product measure on `(Fin M_s → Fin n → ℝ)` induced by the transmitted
codewords `C_tx : Fin M_s → Fin n → ZMod 2` conditioned on suitability. -/
@[expose] def suitableWordMatrixLaw {M_s n : ℕ} (C_tx : Fin M_s → Fin n → ZMod 2)
    (t₁ : ℝ) (t₂ : ℕ) (σ : ℝ) : Measure (Fin M_s → Fin n → ℝ) :=
  Measure.pi fun m ↦ suitableCodewordLaw (C_tx m) t₁ t₂ σ

/-- Definitional expansion of `Papers.arxiv_2603_02031.suitableWordMatrixLaw`. -/
theorem suitableWordMatrixLaw_def {M_s n : ℕ} (C_tx : Fin M_s → Fin n → ZMod 2)
    (t₁ : ℝ) (t₂ : ℕ) (σ : ℝ) :
    suitableWordMatrixLaw C_tx t₁ t₂ σ =
      Measure.pi fun m ↦ suitableCodewordLaw (C_tx m) t₁ t₂ σ :=
  rfl

/-- For `t₁ ≥ 0` and `σ > 0`, `suitableWordMatrixLaw C_tx t₁ t₂ σ` is a probability measure. -/
theorem isProbabilityMeasure_suitableWordMatrixLaw {M_s n : ℕ}
    (C_tx : Fin M_s → Fin n → ZMod 2) {t₁ σ : ℝ} (ht₁ : 0 ≤ t₁) (hσ : 0 < σ) (t₂ : ℕ) :
    IsProbabilityMeasure (suitableWordMatrixLaw C_tx t₁ t₂ σ) := by
  have : ∀ m : Fin M_s, IsProbabilityMeasure (suitableCodewordLaw (C_tx m) t₁ t₂ σ) :=
    fun m ↦ isProbabilityMeasure_suitableCodewordLaw (C_tx m) ht₁ hσ t₂
  rw [suitableWordMatrixLaw_def]
  infer_instance

/-- Predicate that column `j : Fin n` of the `M_s × n` hard-decision word matrix has at least one
bit error relative to `C_tx`. -/
@[expose] def colHasError {M_s n : ℕ} (C_tx : Fin M_s → Fin n → ZMod 2)
    (ω : Fin M_s → Fin n → ℝ) (j : Fin n) : Prop :=
  ∃ m : Fin M_s, hardDecision (ω m j) ≠ C_tx m j

/-- Definitional expansion of `Papers.arxiv_2603_02031.colHasError`. -/
theorem colHasError_def {M_s n : ℕ} (C_tx : Fin M_s → Fin n → ZMod 2)
    (ω : Fin M_s → Fin n → ℝ) (j : Fin n) :
    colHasError C_tx ω j ↔ ∃ m : Fin M_s, hardDecision (ω m j) ≠ C_tx m j :=
  Iff.rfl

/-- Number of columns `C = ∑_{j=1}^n C_j` in the `M_s × n` hard-decision word matrix having at
least one bit error. -/
@[expose] def errorColCount {M_s n : ℕ} (C_tx : Fin M_s → Fin n → ZMod 2)
    (ω : Fin M_s → Fin n → ℝ) : ℕ :=
  @Finset.card (Fin n)
    (@Finset.univ.filter (Fin n) (fun j ↦ colHasError C_tx ω j) (Classical.decPred _))

/-- Definitional expansion of `Papers.arxiv_2603_02031.errorColCount`. -/
theorem errorColCount_def {M_s n : ℕ} (C_tx : Fin M_s → Fin n → ZMod 2)
    (ω : Fin M_s → Fin n → ℝ) :
    errorColCount C_tx ω =
      @Finset.card (Fin n)
        (@Finset.univ.filter (Fin n) (fun j ↦ colHasError C_tx ω j) (Classical.decPred _)) :=
  rfl

private lemma measurableSet_not_colHasError {M_s n : ℕ} (C_tx : Fin M_s → Fin n → ZMod 2)
    (j : Fin n) :
    MeasurableSet {ω : Fin M_s → Fin n → ℝ | ¬ colHasError C_tx ω j} := by
  have heq : {ω : Fin M_s → Fin n → ℝ | ¬ colHasError C_tx ω j} =
      Set.univ.pi fun m : Fin M_s ↦ {r : Fin n → ℝ | hardDecision (r j) ≠ C_tx m j}ᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq, colHasError_def, not_exists, Set.mem_univ_pi, Set.mem_compl_iff]
  rw [heq]
  refine MeasurableSet.univ_pi fun m ↦ ?_
  exact ((measurableSet_singleton (C_tx m j)).compl.preimage
    (measurable_hardDecision.comp (measurable_pi_apply j))).compl

/-- Exact probability that column `j` of the `M_s`-row suitable word matrix has zero bit errors:
`P(C_j = 0) = (1 - E[E | K ≤ t₂] / n) ^ M_s`. -/
theorem measureReal_suitableWordMatrixLaw_not_colHasError {M_s n : ℕ} (hn : 0 < n)
    {t₂ : ℕ} (ht₂ : 0 < t₂) (C_tx : Fin M_s → Fin n → ZMod 2) (j : Fin n)
    {t₁ σ : ℝ} (ht₁ : 0 < t₁) (hσ : 0 < σ) :
    (suitableWordMatrixLaw C_tx t₁ t₂ σ).real {ω | ¬ colHasError C_tx ω j} =
      (1 - condExpectedCodewordErrors t₁ t₂ n σ / (n : ℝ)) ^ M_s := by
  have : ∀ m : Fin M_s, IsProbabilityMeasure (suitableCodewordLaw (C_tx m) t₁ t₂ σ) :=
    fun m ↦ isProbabilityMeasure_suitableCodewordLaw (C_tx m) ht₁.le hσ t₂
  have heq : {ω : Fin M_s → Fin n → ℝ | ¬ colHasError C_tx ω j} =
      Set.univ.pi fun m : Fin M_s ↦ {r : Fin n → ℝ | hardDecision (r j) ≠ C_tx m j}ᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq, colHasError_def, not_exists, Set.mem_univ_pi, Set.mem_compl_iff]
  rw [suitableWordMatrixLaw_def, heq, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  simp only [← measureReal_def]
  have hrow : ∀ m : Fin M_s,
      (suitableCodewordLaw (C_tx m) t₁ t₂ σ).real
          {r : Fin n → ℝ | hardDecision (r j) ≠ C_tx m j}ᶜ =
        1 - condExpectedCodewordErrors t₁ t₂ n σ / (n : ℝ) := by
    intro m
    have hmeas : MeasurableSet {r : Fin n → ℝ | hardDecision (r j) ≠ C_tx m j} :=
      (measurableSet_singleton (C_tx m j)).compl.preimage
        (measurable_hardDecision.comp (measurable_pi_apply j))
    rw [measureReal_compl hmeas, probReal_univ,
      measureReal_suitableCodewordLaw_bit_error hn ht₂ (C_tx m) j ht₁ hσ]
  simp [hrow]

/-- Exact probability that column `j` of the `M_s`-row suitable word matrix has at least one bit
error: `P(C_j = 1) = 1 - (1 - E[E | K ≤ t₂] / n) ^ M_s`. -/
theorem measureReal_suitableWordMatrixLaw_colHasError {M_s n : ℕ} (hn : 0 < n)
    {t₂ : ℕ} (ht₂ : 0 < t₂) (C_tx : Fin M_s → Fin n → ZMod 2) (j : Fin n)
    {t₁ σ : ℝ} (ht₁ : 0 < t₁) (hσ : 0 < σ) :
    (suitableWordMatrixLaw C_tx t₁ t₂ σ).real {ω | colHasError C_tx ω j} =
      1 - (1 - condExpectedCodewordErrors t₁ t₂ n σ / (n : ℝ)) ^ M_s := by
  have : IsProbabilityMeasure (suitableWordMatrixLaw C_tx t₁ t₂ σ) :=
    isProbabilityMeasure_suitableWordMatrixLaw C_tx ht₁.le hσ t₂
  have heq : {ω : Fin M_s → Fin n → ℝ | colHasError C_tx ω j} =
      {ω : Fin M_s → Fin n → ℝ | ¬ colHasError C_tx ω j}ᶜ := by
    ext ω
    simp
  rw [heq, measureReal_compl (measurableSet_not_colHasError C_tx j), probReal_univ,
    measureReal_suitableWordMatrixLaw_not_colHasError hn ht₂ C_tx j ht₁ hσ]

/-- Exact column-error expectation identity: across the `M_s`-row suitable word-matrix product law,
the expected number of erroneous columns equals `expectedErrorColsExact n M_s t₁ t₂ σ`. -/
theorem integral_errorColCount_suitableWordMatrixLaw {M_s n : ℕ} (hn : 0 < n)
    {t₂ : ℕ} (ht₂ : 0 < t₂) (C_tx : Fin M_s → Fin n → ZMod 2)
    {t₁ σ : ℝ} (ht₁ : 0 < t₁) (hσ : 0 < σ) :
    ∫ ω, (errorColCount C_tx ω : ℝ) ∂(suitableWordMatrixLaw C_tx t₁ t₂ σ) =
      expectedErrorColsExact n M_s t₁ t₂ σ := by
  let ν := suitableWordMatrixLaw C_tx t₁ t₂ σ
  have : IsProbabilityMeasure ν := isProbabilityMeasure_suitableWordMatrixLaw C_tx ht₁.le hσ t₂
  let C : Fin n → Set (Fin M_s → Fin n → ℝ) := fun j ↦ {ω | colHasError C_tx ω j}
  have hC_meas : ∀ j : Fin n, MeasurableSet (C j) := fun j ↦ by
    have heq : C j = {ω : Fin M_s → Fin n → ℝ | ¬ colHasError C_tx ω j}ᶜ := by
      ext ω
      simp [C]
    rw [heq]
    exact (measurableSet_not_colHasError C_tx j).compl
  have hC_int :
      ∀ j : Fin n, Integrable (fun ω : Fin M_s → Fin n →
        ℝ ↦ (C j).indicator (fun _ ↦ (1 : ℝ)) ω) ν :=
    fun j ↦ (integrable_const (1 : ℝ)).indicator (hC_meas j)
  have hsum_fn : (fun ω : Fin M_s → Fin n → ℝ ↦ (errorColCount C_tx ω : ℝ)) =
      fun ω : Fin M_s → Fin n → ℝ ↦ ∑ j : Fin n, (C j).indicator (fun _ ↦ (1 : ℝ)) ω := by
    ext ω
    rw [errorColCount_def]
    classical
    change ((Finset.univ.filter fun j : Fin n ↦ colHasError C_tx ω j).card : ℝ) = _
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : colHasError C_tx ω j
    · simp [C, hj]
    · simp [C, hj]
  rw [hsum_fn, MeasureTheory.integral_finsetSum Finset.univ (fun j _ ↦ hC_int j)]
  have hterm : ∀ j : Fin n,
      (∫ ω : Fin M_s → Fin n → ℝ, (C j).indicator (fun _ ↦ (1 : ℝ)) ω ∂ν) =
        1 - (1 - condExpectedCodewordErrors t₁ t₂ n σ / (n : ℝ)) ^ M_s := by
    intro j
    rw [integral_indicator_const (1 : ℝ) (hC_meas j), smul_eq_mul, mul_one]
    exact measureReal_suitableWordMatrixLaw_colHasError hn ht₂ C_tx j ht₁ hσ
  rw [Finset.sum_congr rfl (fun j _ ↦ hterm j), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, expectedErrorColsExact_def]
  ring

/-! ### Non-asymptotic bridge to eq. `\eqref{ec}`, strict `< n` bounds, and code-rate correction -/

private lemma pow_sub_pow_le_mul {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) (ha : a ≤ 1) :
    ∀ m : ℕ, a ^ m - b ^ m ≤ (m : ℝ) * (a - b)
  | 0 => by simp
  | m + 1 => by
    have ih := pow_sub_pow_le_mul hb hba ha m
    have hdiff_nn : 0 ≤ a ^ m - b ^ m := sub_nonneg.mpr (pow_le_pow_left₀ hb hba m)
    have hbm_le : b ^ m ≤ 1 := pow_le_one₀ hb (hba.trans ha)
    have h1 : a * (a ^ m - b ^ m) ≤ 1 * ((m : ℝ) * (a - b)) :=
      mul_le_mul ha ih hdiff_nn zero_le_one
    have h2 : (a - b) * b ^ m ≤ (a - b) * 1 :=
      mul_le_mul_of_nonneg_left hbm_le (sub_nonneg.mpr hba)
    have hstep : a ^ (m + 1) - b ^ (m + 1) = a * (a ^ m - b ^ m) + (a - b) * b ^ m := by ring
    have hrhs : ((m + 1 : ℕ) : ℝ) * (a - b) = 1 * ((m : ℝ) * (a - b)) + (a - b) * 1 := by
      push_cast
      ring
    linarith

/-- Non-asymptotic two-sided comparison between the exact suitable-matrix column error expectation
`expectedErrorColsExact` (`\eqref{ecog}`–`\eqref{pc1is0}`) and the closed-form approximation
`expectedErrorCols` (`\eqref{ec}`): `0 ≤ E[C]_exact - E[C]` everywhere, with remainder bounded by
`n M_s (p_{e|r} p_r C(n - 1, t₂) p_u^{t₂} (1 - p_u)^{n - 1 - t₂} / F(t₂; n, p_u))`. -/
theorem expectedErrorColsExact_sub_expectedErrorCols_bounds {n M_s t₂ : ℕ}
    (hn : 0 < n) (ht₂ : 0 < t₂) {t₁ σ : ℝ} (ht₁ : 0 < t₁) (hσ : 0 < σ) :
    0 ≤ expectedErrorColsExact n M_s t₁ t₂ σ - expectedErrorCols n M_s t₁ t₂ σ ∧
      expectedErrorColsExact n M_s t₁ t₂ σ - expectedErrorCols n M_s t₁ t₂ σ ≤
        (n : ℝ) * (M_s : ℝ) *
          (reliableErrorJointProb t₁ σ * (Nat.choose (n - 1) t₂ : ℝ) *
            unreliableProb t₁ σ ^ t₂ * (1 - unreliableProb t₁ σ) ^ (n - 1 - t₂) /
            binomCdf t₂ n (unreliableProb t₁ σ)) := by
  set p_exact := condExpectedCodewordErrors t₁ t₂ n σ / (n : ℝ)
  set q := bitErrorProb σ * binomCdf (t₂ - 1) (n - 1) (unreliableProb t₁ σ) /
    binomCdf t₂ n (unreliableProb t₁ σ)
  set rem := reliableErrorJointProb t₁ σ * (Nat.choose (n - 1) t₂ : ℝ) *
    unreliableProb t₁ σ ^ t₂ * (1 - unreliableProb t₁ σ) ^ (n - 1 - t₂) /
    binomCdf t₂ n (unreliableProb t₁ σ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hpu0 : 0 ≤ unreliableProb t₁ σ := unreliableProb_nonneg ht₁.le hσ
  have hpu1 : unreliableProb t₁ σ < 1 := unreliableProb_lt_one
  have hcdf_pos : 0 < binomCdf t₂ n (unreliableProb t₁ σ) := binomCdf_pos hpu0 hpu1
  have hpr_ne : reliableProb t₁ σ ≠ 0 := (reliableProb_pos (t₁ := t₁) (σ := σ)).ne'
  have hper : condErrorProbGivenReliable t₁ σ * reliableProb t₁ σ =
      reliableErrorJointProb t₁ σ := by
    rw [condErrorProbGivenReliable_def, div_mul_cancel₀ _ hpr_ne]
  have hp_split : p_exact = q + rem := by
    dsimp only [p_exact, q, rem]
    rw [condExpectedCodewordErrors_eq_leading_add_rem ht₁ hσ hn ht₂,
      mul_assoc (n : ℝ) (condErrorProbGivenReliable t₁ σ), hper]
    field_simp [hn_pos.ne']
  have hrem_nn : 0 ≤ rem := by
    dsimp only [rem]
    have hrel_pos : 0 < reliableErrorJointProb t₁ σ := ProbabilityTheory.gaussianQ_pos _
    have h1pu_nn : 0 ≤ 1 - unreliableProb t₁ σ := sub_nonneg.mpr hpu1.le
    positivity
  set a : ℝ := 1 - q
  set b : ℝ := 1 - p_exact
  have hab_diff : a - b = rem := by
    dsimp only [a, b]
    rw [hp_split]
    ring
  have hba : b ≤ a := by linarith
  obtain ⟨hq_pos, _⟩ := rowErrorProbApprox_pos_le_one hn ht₂ ht₁.le hσ
  have ha1 : a ≤ 1 := by
    dsimp only [a]
    linarith
  have hb0 : 0 ≤ b := by
    dsimp only [b, p_exact]
    have hlt := condExpectedCodewordErrors_lt_n ht₁ hσ hn t₂
    have hdiv : condExpectedCodewordErrors t₁ t₂ n σ / (n : ℝ) < 1 :=
      (div_lt_one hn_pos).mpr hlt
    linarith
  have hdiff_eq : expectedErrorColsExact n M_s t₁ t₂ σ - expectedErrorCols n M_s t₁ t₂ σ =
      (n : ℝ) * (a ^ M_s - b ^ M_s) := by
    rw [expectedErrorColsExact_def, expectedErrorCols_def]
    dsimp only [a, b, p_exact, q]
    ring
  rw [hdiff_eq]
  refine ⟨mul_nonneg hn_pos.le (sub_nonneg.mpr (pow_le_pow_left₀ hb0 hba M_s)), ?_⟩
  calc
    (n : ℝ) * (a ^ M_s - b ^ M_s)
        ≤ (n : ℝ) * ((M_s : ℝ) * (a - b)) :=
          mul_le_mul_of_nonneg_left (pow_sub_pow_le_mul hb0 hba ha1 M_s) hn_pos.le
    _ = (n : ℝ) * (M_s : ℝ) * rem := by
          rw [hab_diff]
          ring

/-- For `n > 0`, `t₁ > 0`, and `σ > 0`, `expectedErrorColsExact n M_s t₁ t₂ σ < n`. -/
theorem expectedErrorColsExact_lt_n {n M_s : ℕ} (hn : 0 < n)
    {t₁ σ : ℝ} (ht₁ : 0 < t₁) (hσ : 0 < σ) (t₂ : ℕ) :
    expectedErrorColsExact n M_s t₁ t₂ σ < (n : ℝ) := by
  rw [expectedErrorColsExact_def]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlt : condExpectedCodewordErrors t₁ t₂ n σ < (n : ℝ) :=
    condExpectedCodewordErrors_lt_n ht₁ hσ hn t₂
  have hbase_pos : 0 < 1 - condExpectedCodewordErrors t₁ t₂ n σ / (n : ℝ) :=
    sub_pos.mpr ((div_lt_one hn_pos).mpr hlt)
  have hterm_pos :
      0 < (n : ℝ) * (1 - condExpectedCodewordErrors t₁ t₂ n σ / (n : ℝ)) ^ M_s :=
    mul_pos hn_pos (pow_pos hbase_pos M_s)
  linarith

/-- For `n > 0`, `t₂ > 0`, `t₁ > 0`, and `σ > 0`, `expectedErrorCols n M_s t₁ t₂ σ < n`. -/
theorem expectedErrorCols_lt_n {n M_s t₂ : ℕ} (hn : 0 < n) (ht₂ : 0 < t₂)
    {t₁ σ : ℝ} (ht₁ : 0 < t₁) (hσ : 0 < σ) :
    expectedErrorCols n M_s t₁ t₂ σ < (n : ℝ) := by
  have hle := (expectedErrorColsExact_sub_expectedErrorCols_bounds (M_s := M_s) hn ht₂ ht₁ hσ).1
  have hlt := expectedErrorColsExact_lt_n (M_s := M_s) hn ht₁ hσ t₂
  linarith

/-- Direct instantiation of the bias-corrected code-rate bound with
`expectedErrorColsExact n M_s t₁ t₂ σ` as the column-error expectation. -/
theorem codeRate_le_estimatedCodeRate_expectedErrorColsExact {k k' n M_s : ℕ}
    (hn : 0 < n) {t₁ σ : ℝ} (ht₁ : 0 < t₁) (hσ : 0 < σ) (t₂ : ℕ)
    (hexcess :
      (1 - codeRate k n) * expectedErrorColsExact n M_s t₁ t₂ σ ≤ (k' : ℝ) - (k : ℝ)) :
    codeRate k n ≤ estimatedCodeRate k' n (expectedErrorColsExact n M_s t₁ t₂ σ) := by
  rw [estimatedCodeRate_def]
  exact codeRate_le_corrected_of_rank_excess hn
    (expectedErrorColsExact_lt_n (M_s := M_s) hn ht₁ hσ t₂) hexcess

/-- Direct instantiation of the bias-corrected code-rate bound with
`expectedErrorCols n M_s t₁ t₂ σ` as the column-error expectation. -/
theorem codeRate_le_estimatedCodeRate_expectedErrorCols {k k' n M_s t₂ : ℕ}
    (hn : 0 < n) (ht₂ : 0 < t₂) {t₁ σ : ℝ} (ht₁ : 0 < t₁) (hσ : 0 < σ)
    (hexcess :
      (1 - codeRate k n) * expectedErrorCols n M_s t₁ t₂ σ ≤ (k' : ℝ) - (k : ℝ)) :
    codeRate k n ≤ estimatedCodeRate k' n (expectedErrorCols n M_s t₁ t₂ σ) := by
  rw [estimatedCodeRate_def]
  exact codeRate_le_corrected_of_rank_excess hn (expectedErrorCols_lt_n hn ht₂ ht₁ hσ) hexcess

/-- Exact bias-corrected code-rate equality when the rank excess equals
`(1 - codeRate k n) * expectedErrorColsExact n M_s t₁ t₂ σ`. -/
theorem codeRate_eq_estimatedCodeRate_expectedErrorColsExact {k k' n M_s : ℕ}
    (hn : 0 < n) {t₁ σ : ℝ} (ht₁ : 0 < t₁) (hσ : 0 < σ) (t₂ : ℕ)
    (hexcess :
      (k' : ℝ) - (k : ℝ) = (1 - codeRate k n) * expectedErrorColsExact n M_s t₁ t₂ σ) :
    codeRate k n = estimatedCodeRate k' n (expectedErrorColsExact n M_s t₁ t₂ σ) := by
  rw [estimatedCodeRate_def]
  exact codeRate_eq_corrected_of_rank_excess_eq hn
    (expectedErrorColsExact_lt_n (M_s := M_s) hn ht₁ hσ t₂).ne hexcess

/-- Exact bias-corrected code-rate equality when the rank excess equals
`(1 - codeRate k n) * expectedErrorCols n M_s t₁ t₂ σ`. -/
theorem codeRate_eq_estimatedCodeRate_expectedErrorCols {k k' n M_s t₂ : ℕ}
    (hn : 0 < n) (ht₂ : 0 < t₂) {t₁ σ : ℝ} (ht₁ : 0 < t₁) (hσ : 0 < σ)
    (hexcess :
      (k' : ℝ) - (k : ℝ) = (1 - codeRate k n) * expectedErrorCols n M_s t₁ t₂ σ) :
    codeRate k n = estimatedCodeRate k' n (expectedErrorCols n M_s t₁ t₂ σ) := by
  rw [estimatedCodeRate_def]
  exact codeRate_eq_corrected_of_rank_excess_eq hn
    (expectedErrorCols_lt_n hn ht₂ ht₁ hσ).ne hexcess

/-! ### Truncated Binomial PMF, strict-threshold CDF, and six-step recovery pipeline -/

/-- Exact truncated Binomial probability mass function for the unreliable-bit count `K` under the
conditional suitable-codeword law `suitableCodewordLaw c t₁ t₂ σ`. -/
theorem measureReal_suitableCodewordLaw_unreliableBitCount_eq {n : ℕ}
    (c : Fin n → ZMod 2) {t₁ σ : ℝ} (ht₁ : 0 ≤ t₁) (hσ : 0 < σ) (t₂ k : ℕ) :
    (suitableCodewordLaw c t₁ t₂ σ).real {r | unreliableBitCount t₁ r = k} =
      if k ≤ t₂ then
        (Nat.choose n k : ℝ) * unreliableProb t₁ σ ^ k *
          (1 - unreliableProb t₁ σ) ^ (n - k) / binomCdf t₂ n (unreliableProb t₁ σ)
      else 0 := by
  set μ := awgnCodewordLaw c ⟨σ ^ 2, sq_nonneg σ⟩
  set S := suitableEvent n t₁ t₂
  set A : Set (Fin n → ℝ) := {r | unreliableBitCount t₁ r = k}
  have hS_meas : MeasurableSet S := measurableSet_suitableEvent n t₁ t₂
  have hcond :
      (suitableCodewordLaw c t₁ t₂ σ).real A = μ.real (A ∩ S) / μ.real S := by
    rw [suitableCodewordLaw_def, measureReal_def, ProbabilityTheory.cond_apply hS_meas μ A,
      ENNReal.toReal_mul, ENNReal.toReal_inv, Set.inter_comm, ← measureReal_def, ← measureReal_def,
      div_eq_inv_mul]
  rw [hcond]
  split_ifs with hk
  · have hinter : A ∩ S = A := by
      ext r
      simp only [Set.mem_inter_iff, A, S, Set.mem_ofPred_eq, suitableEvent_def,
        and_iff_left_iff_imp]
      intro hr
      omega
    rw [hinter]
    dsimp only [A, S]
    rw [suitableEvent_def, measureReal_unreliableBitCount_eq c ht₁ hσ k,
      measureReal_unreliableBitCount_le_eq c ht₁ hσ t₂]
  · have hinter : A ∩ S = ∅ := by
      ext r
      simp only [Set.mem_inter_iff, A, S, Set.mem_ofPred_eq, suitableEvent_def,
        Set.mem_empty_iff_false, iff_false, not_and]
      intro hr
      omega
    rw [hinter, measureReal_empty, zero_div]

/-- Exact Binomial CDF under the strict suitability threshold `unreliableBitCount t₁ r < t₂ + 1`.
-/
theorem measureReal_unreliableBitCount_lt_eq {n : ℕ} (c : Fin n → ZMod 2)
    {t₁ σ : ℝ} (ht₁ : 0 ≤ t₁) (hσ : 0 < σ) (t₂ : ℕ) :
    (awgnCodewordLaw c ⟨σ ^ 2, sq_nonneg σ⟩).real {r | unreliableBitCount t₁ r < t₂ + 1} =
      binomCdf t₂ n (unreliableProb t₁ σ) := by
  have hset : {r : Fin n → ℝ | unreliableBitCount t₁ r < t₂ + 1} =
      {r : Fin n → ℝ | unreliableBitCount t₁ r ≤ t₂} := by
    ext r
    exact Nat.lt_succ_iff
  rw [hset, measureReal_unreliableBitCount_le_eq c ht₁ hσ t₂]

/-- End-to-end six-step blind code-rate recovery pipeline combining empirical noise-variance
estimation, soft-reliability frame filtering (`isSuitableFrameLe`), hard-decision word-matrix
formation, RREF rank estimation, expected erroneous column count, and bias-corrected rate
estimation. -/
@[expose] def blindCodeRateRecovery {M n : ℕ} (R : Fin M → Fin n → ℝ)
    (t₁ : ℝ) (t₂ : ℕ) : ℝ :=
  let : DecidablePred (fun i : Fin M ↦ isSuitableFrameLe t₁ t₂ (R i)) := Classical.decPred _
  let σHat : ℝ := Real.sqrt (estNoiseVar R)
  let e := Fintype.equivFin {i : Fin M // isSuitableFrameLe t₁ t₂ (R i)}
  let M_s : ℕ := Fintype.card {i : Fin M // isSuitableFrameLe t₁ t₂ (R i)}
  let frames : Fin M_s → Fin n → ℝ := fun j ↦ R (e.symm j).1
  let W := suitableWordMatrix frames
  let k' : ℕ := estimatedRank W
  let ec : ℝ := expectedErrorCols n M_s t₁ t₂ σHat
  estimatedCodeRate k' n ec

/-- Definitional expansion of `Papers.arxiv_2603_02031.blindCodeRateRecovery`. -/
theorem blindCodeRateRecovery_def {M n : ℕ} (R : Fin M → Fin n → ℝ)
    (t₁ : ℝ) (t₂ : ℕ) :
    let : DecidablePred (fun i : Fin M ↦ isSuitableFrameLe t₁ t₂ (R i)) := Classical.decPred _
    blindCodeRateRecovery R t₁ t₂ =
      estimatedCodeRate
        (estimatedRank (suitableWordMatrix (fun j ↦
          R ((Fintype.equivFin {i : Fin M // isSuitableFrameLe t₁ t₂ (R i)}).symm j).1)))
        n
        (expectedErrorCols n (Fintype.card {i : Fin M // isSuitableFrameLe t₁ t₂ (R i)}) t₁ t₂
          (Real.sqrt (estNoiseVar R))) :=
  rfl

/-- Saturated-rank boundary identity for the end-to-end blind code-rate recovery pipeline:
when `0 < n`, `0 < t₂`, `0 < t₁`, `0 < estNoiseVar R`, and the estimated rank reaches `k' = n`,
the recovered code rate equals `1` identically. -/
theorem blindCodeRateRecovery_eq_one_of_estimatedRank_eq_n {M n t₂ : ℕ}
    (R : Fin M → Fin n → ℝ) {t₁ : ℝ} (hn : 0 < n) (ht₂ : 0 < t₂) (ht₁ : 0 < t₁)
    (hvar : 0 < estNoiseVar R)
    (hk' :
      let : DecidablePred (fun i : Fin M ↦ isSuitableFrameLe t₁ t₂ (R i)) := Classical.decPred _
      estimatedRank (suitableWordMatrix (fun j ↦
        R ((Fintype.equivFin {i : Fin M // isSuitableFrameLe t₁ t₂ (R i)}).symm j).1)) = n) :
    blindCodeRateRecovery R t₁ t₂ = 1 := by
  classical
  rw [blindCodeRateRecovery_def, hk']
  exact estimatedCodeRate_self
    (expectedErrorCols_lt_n hn ht₂ ht₁ (Real.sqrt_pos.mpr hvar)).ne

/-- Unconditional non-degenerate intended-domain witness on the `[3, 2]` single-parity-check code
over `ZMod 2` (`M_s = 4, n = 3, k = 2, t₁ = 1 / 2, t₂ = 1, σ = 1`): the expected erroneous column
count across `suitableWordMatrixLaw` is strictly positive, equals `expectedErrorColsExact`, and
satisfies `expectedErrorCols < n`. -/
theorem exists_suitableWordMatrix_expectedErrorCols_witness :
    ∃ (M_s k n t₂ : ℕ) (t₁ σ : ℝ) (G : Matrix (Fin k) (Fin n) (ZMod 2))
      (C_tx : Fin M_s → Fin n → ZMod 2),
      0 < M_s ∧ 0 < k ∧ k < n ∧ 0 < t₂ ∧ 0 < t₁ ∧ 0 < σ ∧
      G.rank = k ∧ (∀ m : Fin M_s, C_tx m ∈ linearCode G) ∧
      0 < ∫ ω, (errorColCount C_tx ω : ℝ) ∂(suitableWordMatrixLaw C_tx t₁ t₂ σ) ∧
      ∫ ω, (errorColCount C_tx ω : ℝ) ∂(suitableWordMatrixLaw C_tx t₁ t₂ σ) =
        expectedErrorColsExact n M_s t₁ t₂ σ ∧
      expectedErrorCols n M_s t₁ t₂ σ < (n : ℝ) := by
  let G : Matrix (Fin 2) (Fin 3) (ZMod 2) := !![1, 0, 1; 0, 1, 1]
  let C_tx : Fin 4 → Fin 3 → ZMod 2 :=
    ![![0, 0, 0], ![1, 0, 1], ![0, 1, 1], ![1, 1, 0]]
  have hGrank : G.rank = 2 := by
    rw [Matrix.rank_eq_finrank_span_row]
    have hli : LinearIndependent (ZMod 2) G.row := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      fin_cases i
      · have h0 := congrFun hg 0
        simpa [G, Fin.sum_univ_two] using h0
      · have h1 := congrFun hg 1
        simpa [G, Fin.sum_univ_two] using h1
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hmem : ∀ m : Fin 4, C_tx m ∈ linearCode G := by
    intro m
    rw [mem_linearCode_iff]
    fin_cases m
    · exact ⟨![0, 0], by ext j; fin_cases j <;> decide⟩
    · exact ⟨![1, 0], by ext j; fin_cases j <;> decide⟩
    · exact ⟨![0, 1], by ext j; fin_cases j <;> decide⟩
    · exact ⟨![1, 1], by ext j; fin_cases j <;> decide⟩
  have hn : (0 : ℕ) < 3 := by decide
  have ht₂ : (0 : ℕ) < 1 := by decide
  have ht₁ : (0 : ℝ) < 1 / 2 := by norm_num
  have hσ : (0 : ℝ) < 1 := by norm_num
  have hint :
      ∫ ω, (errorColCount C_tx ω : ℝ) ∂(suitableWordMatrixLaw C_tx (1 / 2) 1 1) =
        expectedErrorColsExact 3 4 (1 / 2) 1 1 :=
    integral_errorColCount_suitableWordMatrixLaw hn ht₂ C_tx ht₁ hσ
  have hec_pos : 0 < expectedErrorCols 3 4 (1 / 2) 1 1 := by
    rw [expectedErrorCols_def]
    set q := bitErrorProb 1 * binomCdf (1 - 1) (3 - 1) (unreliableProb (1 / 2) 1) /
      binomCdf 1 3 (unreliableProb (1 / 2) 1)
    have hpu0 : 0 ≤ unreliableProb (1 / 2) 1 := unreliableProb_nonneg ht₁.le hσ
    have hpu1 : unreliableProb (1 / 2) 1 < 1 := unreliableProb_lt_one
    have hnum_pos : 0 < binomCdf (1 - 1) (3 - 1) (unreliableProb (1 / 2) 1) :=
      binomCdf_pos hpu0 hpu1
    have hden_pos : 0 < binomCdf 1 3 (unreliableProb (1 / 2) 1) := binomCdf_pos hpu0 hpu1
    have hpe_pos : 0 < bitErrorProb 1 := bitErrorProb_pos 1
    have hpe_lt : bitErrorProb 1 < 1 / 2 := bitErrorProb_lt_half hσ
    have hcdf_le : binomCdf (1 - 1) (3 - 1) (unreliableProb (1 / 2) 1) ≤
        binomCdf 1 3 (unreliableProb (1 / 2) 1) :=
      binomCdf_pred_sub_le hn ht₂ hpu0 hpu1.le
    have hq_pos : 0 < q := div_pos (mul_pos hpe_pos hnum_pos) hden_pos
    have hq_lt : q < 1 := by
      rw [div_lt_one hden_pos]
      calc
        bitErrorProb 1 * binomCdf (1 - 1) (3 - 1) (unreliableProb (1 / 2) 1)
            ≤ (1 / 2) * binomCdf 1 3 (unreliableProb (1 / 2) 1) :=
              mul_le_mul hpe_lt.le hcdf_le hnum_pos.le (by norm_num)
        _ < 1 * binomCdf 1 3 (unreliableProb (1 / 2) 1) :=
            mul_lt_mul_of_pos_right (by norm_num) hden_pos
        _ = binomCdf 1 3 (unreliableProb (1 / 2) 1) := one_mul _
    have hpow_lt : (1 - q) ^ 4 < 1 :=
      pow_lt_one₀ (sub_nonneg.mpr hq_lt.le) (sub_lt_self 1 hq_pos) (by decide)
    change 0 < (3 : ℝ) - (3 : ℝ) * (1 - q) ^ 4
    linarith
  have hdiff_nn :=
    (expectedErrorColsExact_sub_expectedErrorCols_bounds (M_s := 4) hn ht₂ ht₁ hσ).1
  have hint_pos :
      0 < ∫ ω, (errorColCount C_tx ω : ℝ) ∂(suitableWordMatrixLaw C_tx (1 / 2) 1 1) := by
    linarith
  exact ⟨4, 2, 3, 1, 1 / 2, 1, G, C_tx, by decide, by decide, by decide, ht₂, ht₁, hσ,
    hGrank, hmem, hint_pos, hint, expectedErrorCols_lt_n hn ht₂ ht₁ hσ⟩

end

end Papers.arxiv_2603_02031

end
