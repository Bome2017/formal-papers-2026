module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Behrooz Razeghi, "Tail-Calibrated
   Soft-Output GRAND for Finite-Memory Noise-Effect Posteriors", arXiv:2608.04068 (v1),
   https://arxiv.org/abs/2608.04068v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.UniformOn
public import Papers.arxiv_2608_04068.Defs
public import Papers.arxiv_2608_04068.SoftOutputAndStopping

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unqueried Denominator Calibration under Fixed-Size Random Coding

Formalization of the fixed-size random-codebook ensemble, query-transcript conditioning, Theorem 2
(`thm:unqueried_denominator`: exact conditional inclusion probabilities, conditional expectations
of `U_q` and `U_{q,i}(a)`, exact conditional variance and upper bound, effective tail support size
`N_eff(q)`, and Chebyshev relative-error concentration), the random-linear-code conditional
non-uniformity counterexample from the post-proof Remark, and a concrete joint non-vacuity witness.

## Main declarations

* `Papers.arxiv_2608_04068.fixedSizeCodebookMeasure`,
  `Papers.arxiv_2608_04068.queriedWordSet`, `Papers.arxiv_2608_04068.transcriptEvent`,
  `Papers.arxiv_2608_04068.transcriptCondMeasure`,
  `Papers.arxiv_2608_04068.transcriptEvent_meas_pos_iff`,
  `Papers.arxiv_2608_04068.codewordList_eq_of_mem_transcriptEvent`,
  `Papers.arxiv_2608_04068.estUnqueriedMassAt_eq_of_mem_transcriptEvent`: uniform `M`-subset
  codebook measure, queried candidate word set `B_q`, transcript event `E_q(ℓ_q)`, conditional law,
  combinatorial positivity characterization, and realized codeword list identity `L_q = ℓ_q`.
* `Papers.arxiv_2608_04068.setUnqueriedMass`, `Papers.arxiv_2608_04068.setTailMass`,
  `Papers.arxiv_2608_04068.cond_prob_mem_eq_occupancyProb`,
  `Papers.arxiv_2608_04068.cond_variance_indicator_eq`,
  `Papers.arxiv_2608_04068.cond_prob_pair_mem_eq`,
  `Papers.arxiv_2608_04068.cond_covariance_indicator_eq`,
  `Papers.arxiv_2608_04068.cond_expectation_setUnqueriedMass`,
  `Papers.arxiv_2608_04068.cond_expectation_unqueriedCodebookMass`,
  `Papers.arxiv_2608_04068.cond_expectation_unqueriedBitMass`: single-word and pairwise
  conditional inclusion laws, indicator moments, and unbiasedness of the denominator and bitwise
  tail estimators.
* `Papers.arxiv_2608_04068.cond_variance_setUnqueriedMass_eq`,
  `Papers.arxiv_2608_04068.cond_variance_setUnqueriedMass_le`,
  `Papers.arxiv_2608_04068.cond_variance_setUnqueriedMass_eq_zero`,
  `Papers.arxiv_2608_04068.effectiveTailSize`,
  `Papers.arxiv_2608_04068.cond_prob_abs_unqueried_sub_ge_le`,
  `Papers.arxiv_2608_04068.cond_prob_abs_unqueriedCodebookMass_sub_ge_le`: exact conditional
  variance, variance upper bound, deterministic `N_q = 1` degeneration, effective tail size bounds,
  and Chebyshev concentration.
* `Papers.arxiv_2608_04068.linearCodebookSet`,
  `Papers.arxiv_2608_04068.randomLinearCodeMeasure`,
  `Papers.arxiv_2608_04068.rlcTranscriptCondMeasure`,
  `Papers.arxiv_2608_04068.rlc_conditional_nonuniformity_counterexample`,
  `Papers.arxiv_2608_04068.randomCodebook_theorem2_nonvacuous`: random linear code ensemble,
  conditional non-uniformity counterexample, and intended-domain joint non-vacuity check.

## Source correspondence

From `main.tex` (`arXiv:2608.04068v1`):
* Section 3.1 (`main.tex:339-352`) and Section 3.5 (`main.tex:560-569`):
  `fixedSizeCodebookMeasure`, `cond_expectation_unqueriedCodebookMass`,
  `cond_expectation_unqueriedBitMass`.
* Section 4, Theorem 2 (`\label{thm:unqueried_denominator}`, `main.tex:733-823`):
  `queriedWordSet`, `transcriptEvent`, `transcriptCondMeasure`, `transcriptEvent_meas_pos_iff`,
  `codewordList_eq_of_mem_transcriptEvent`, `cond_prob_mem_eq_occupancyProb`,
  `cond_variance_indicator_eq`, `cond_prob_pair_mem_eq`, `cond_covariance_indicator_eq`,
  `cond_expectation_setUnqueriedMass`, `cond_variance_setUnqueriedMass_eq`,
  `cond_variance_setUnqueriedMass_le`, `cond_variance_setUnqueriedMass_eq_zero`,
  `effectiveTailSize`, `one_le_effectiveTailSize`, `effectiveTailSize_le_card`,
  `cond_prob_abs_unqueried_sub_ge_le`, `cond_prob_abs_unqueriedCodebookMass_sub_ge_le`.
* Section 4, Remark (`main.tex:831-835`): `linearCodebookSet`, `randomLinearCodeMeasure`,
  `rlcTranscriptCondMeasure`, `rlc_conditional_nonuniformity_counterexample`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2608_04068

open Finset Function MeasureTheory ProbabilityTheory Real
open scoped ENNReal

/-! ### Fixed-size random-codebook ensemble and transcript conditioning -/

section EnsembleAndTranscript

/-- Uniform probability measure over all `M`-element codebooks `C ⊆ {0, 1}^n` (`main.tex:339, 736`).
-/
def fixedSizeCodebookMeasure (n M : ℕ) : Measure (Finset (Fin n → ZMod 2)) :=
  ProbabilityTheory.uniformOn
    ((Finset.univ.powersetCard M : Finset (Finset (Fin n → ZMod 2))) :
      Set (Finset (Fin n → ZMod 2)))

/-- Definitional unfolding of `fixedSizeCodebookMeasure`. -/
lemma fixedSizeCodebookMeasure_def (n M : ℕ) :
    fixedSizeCodebookMeasure n M = ProbabilityTheory.uniformOn
      ((Finset.univ.powersetCard M : Finset (Finset (Fin n → ZMod 2))) :
        Set (Finset (Fin n → ZMod 2))) := by rfl

instance instIsZeroOrProbabilityMeasureFixedSizeCodebook (n M : ℕ) :
    IsZeroOrProbabilityMeasure (fixedSizeCodebookMeasure n M) := by
  rw [fixedSizeCodebookMeasure_def]; infer_instance

/-- Queried candidate-word set `B_q = {y^n ⊕ z^n : z^n ∈ A}` associated with hard-decision vector
`y` and queried noise-effect set `A` (`main.tex:736`). -/
def queriedWordSet {n : ℕ} (y : Fin n → ZMod 2) (A : Finset (Fin n → ZMod 2)) :
    Finset (Fin n → ZMod 2) := A.image (noiseEffect y)

/-- Definitional unfolding of `queriedWordSet`. -/
lemma queriedWordSet_def {n : ℕ} (y : Fin n → ZMod 2) (A : Finset (Fin n → ZMod 2)) :
    queriedWordSet y A = A.image (noiseEffect y) := by rfl

@[simp] lemma mem_queriedWordSet_iff {n : ℕ} (y : Fin n → ZMod 2) (A : Finset (Fin n → ZMod 2))
    (c : Fin n → ZMod 2) : c ∈ queriedWordSet y A ↔ noiseEffect y c ∈ A := by
  rw [queriedWordSet_def, Finset.mem_image]
  exact ⟨fun ⟨z, hz, hzc⟩ ↦ by simpa [← hzc] using hz,
    fun hc ↦ ⟨noiseEffect y c, hc, noiseEffect_involutive y c⟩⟩

@[simp] lemma card_queriedWordSet {n : ℕ} (y : Fin n → ZMod 2) (A : Finset (Fin n → ZMod 2)) :
    (queriedWordSet y A).card = A.card := by
  rw [queriedWordSet_def]; exact Finset.card_image_of_injective _ (noiseEffect_injective y)

/-- Query-transcript event `E_q(ℓ) = {C : C ∩ B_q = ℓ}` fixing the codewords discovered on `A`
(`main.tex:736`). -/
def transcriptEvent {n : ℕ} (y : Fin n → ZMod 2) (A ℓ : Finset (Fin n → ZMod 2)) :
    Set (Finset (Fin n → ZMod 2)) := {C | C ∩ queriedWordSet y A = ℓ}

/-- Definitional unfolding of `transcriptEvent`. -/
lemma transcriptEvent_def {n : ℕ} (y : Fin n → ZMod 2) (A ℓ : Finset (Fin n → ZMod 2)) :
    transcriptEvent y A ℓ = {C | C ∩ queriedWordSet y A = ℓ} := by rfl

@[simp] lemma mem_transcriptEvent_iff {n : ℕ} (y : Fin n → ZMod 2)
    (A ℓ C : Finset (Fin n → ZMod 2)) :
    C ∈ transcriptEvent y A ℓ ↔ C ∩ queriedWordSet y A = ℓ := by rfl

/-- Fixed-size random-codebook measure conditioned on the query-transcript event `E_q(ℓ)`
(`main.tex:736`). -/
def transcriptCondMeasure (n M : ℕ) (y : Fin n → ZMod 2) (A ℓ : Finset (Fin n → ZMod 2)) :
    Measure (Finset (Fin n → ZMod 2)) :=
  (fixedSizeCodebookMeasure n M)[|transcriptEvent y A ℓ]

/-- Definitional unfolding of `transcriptCondMeasure`. -/
lemma transcriptCondMeasure_def (n M : ℕ) (y : Fin n → ZMod 2) (A ℓ : Finset (Fin n → ZMod 2)) :
    transcriptCondMeasure n M y A ℓ = (fixedSizeCodebookMeasure n M)[|transcriptEvent y A ℓ] := by
  rfl

instance instIsZeroOrProbabilityMeasureTranscriptCond (n M : ℕ) (y : Fin n → ZMod 2)
    (A ℓ : Finset (Fin n → ZMod 2)) :
    IsZeroOrProbabilityMeasure (transcriptCondMeasure n M y A ℓ) := by
  rw [transcriptCondMeasure_def]; infer_instance

/-- On any codebook `C`, the prefix codeword list `codewordList y C zOrd q` is `C ∩ B_q`. -/
theorem codewordList_eq_inter_queriedWordSet {n : ℕ} (y : Fin n → ZMod 2)
    (C : Finset (Fin n → ZMod 2)) (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) (q : ℕ) :
    codewordList y C zOrd q = C ∩ queriedWordSet y (queriedSet zOrd q) := by
  ext c; rw [mem_codewordList_iff, Finset.mem_inter, mem_queriedWordSet_iff, mem_queriedSet_iff,
    and_comm]

/-- On the transcript event `E_q(ℓ)` for `A_q = queriedSet zOrd q`, the realized list satisfies
`L_q = ℓ` (`main.tex:736`). -/
theorem codewordList_eq_of_mem_transcriptEvent {n : ℕ} (y : Fin n → ZMod 2)
    (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) (q : ℕ) {C ℓ : Finset (Fin n → ZMod 2)}
    (hC : C ∈ transcriptEvent y (queriedSet zOrd q) ℓ) :
    codewordList y C zOrd q = ℓ := by
  rw [codewordList_eq_inter_queriedWordSet]
  exact (mem_transcriptEvent_iff y (queriedSet zOrd q) ℓ C).mp hC

/-- On `E_q(ℓ)` for `A_q = queriedSet zOrd q`, the decoder's plug-in estimator `estUnqueriedMassAt`
evaluates to `estUnqueriedMass (occupancyProb n M |ℓ| q) (ambientTailMass zOrd q pi)`. -/
theorem estUnqueriedMassAt_eq_of_mem_transcriptEvent {n : ℕ} (y : Fin n → ZMod 2)
    (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) (M : ℕ) (pi : (Fin n → ZMod 2) → ℝ) (q : ℕ)
    {C ℓ : Finset (Fin n → ZMod 2)} (hC : C ∈ transcriptEvent y (queriedSet zOrd q) ℓ) :
    estUnqueriedMassAt y C zOrd M pi q =
      estUnqueriedMass (occupancyProb n M ℓ.card q) (ambientTailMass zOrd q pi) := by
  rw [estUnqueriedMassAt_def, codewordList_eq_of_mem_transcriptEvent y zOrd q hC]

private lemma card_univ_words (n : ℕ) :
    (Finset.univ : Finset (Fin n → ZMod 2)).card = 2 ^ n := by simp

private lemma card_sdiff_univ_words {n : ℕ} (A : Finset (Fin n → ZMod 2)) :
    (Finset.univ \ A).card = 2 ^ n - A.card := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), card_univ_words]

private lemma card_le_two_pow {n : ℕ} (A : Finset (Fin n → ZMod 2)) : A.card ≤ 2 ^ n := by
  simpa [card_univ_words] using Finset.card_le_univ A

private lemma uniformOn_cond_eq_inter {Ω : Type*} [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] {s t : Set Ω} (hs : s.Finite) :
    (ProbabilityTheory.uniformOn s)[|t] = ProbabilityTheory.uniformOn (s ∩ t) := by
  by_cases h0 : ProbabilityTheory.uniformOn s t = 0
  · rw [ProbabilityTheory.cond_eq_zero_of_meas_eq_zero h0,
      (ProbabilityTheory.uniformOn_eq_zero_iff hs).mp h0, ProbabilityTheory.uniformOn_empty_meas]
  · ext u -
    rw [ProbabilityTheory.cond_apply MeasurableSet.of_discrete,
      ProbabilityTheory.uniformOn_inter hs, mul_comm (ProbabilityTheory.uniformOn (s ∩ t) u),
      ← mul_assoc, ENNReal.inv_mul_cancel h0 (measure_ne_top _ _), one_mul]

private def transcriptFinset (n M : ℕ) (y : Fin n → ZMod 2)
    (A ℓ : Finset (Fin n → ZMod 2)) : Finset (Finset (Fin n → ZMod 2)) :=
  (Finset.univ.powersetCard M).filter fun C ↦ C ∩ queriedWordSet y A = ℓ

private lemma coe_transcriptFinset (n M : ℕ) (y : Fin n → ZMod 2)
    (A ℓ : Finset (Fin n → ZMod 2)) :
    (transcriptFinset n M y A ℓ : Set (Finset (Fin n → ZMod 2))) =
      ((Finset.univ.powersetCard M : Finset (Finset (Fin n → ZMod 2))) :
        Set (Finset (Fin n → ZMod 2))) ∩ transcriptEvent y A ℓ := by
  ext C; simp [transcriptFinset, transcriptEvent_def]

private lemma transcriptCondMeasure_eq_uniformOn (n M : ℕ) (y : Fin n → ZMod 2)
    (A ℓ : Finset (Fin n → ZMod 2)) :
    transcriptCondMeasure n M y A ℓ =
      ProbabilityTheory.uniformOn (transcriptFinset n M y A ℓ : Set (Finset (Fin n → ZMod 2))) := by
  rw [transcriptCondMeasure_def, fixedSizeCodebookMeasure_def,
    uniformOn_cond_eq_inter (Finset.finite_toSet _), coe_transcriptFinset]

private lemma card_powersetCard_filter_subset {α : Type*} [DecidableEq α]
    {U S : Finset α} {k : ℕ} (hSU : S ⊆ U) (hSk : S.card ≤ k) :
    ((U.powersetCard k).filter (fun D ↦ S ⊆ D)).card =
      (U.card - S.card).choose (k - S.card) := by
  rw [← Finset.card_sdiff_of_subset hSU, ← Finset.card_powersetCard]
  refine (Finset.card_bij (fun E _ ↦ S ∪ E) ?_ ?_ ?_).symm
  · intro E hE
    obtain ⟨hEU, hEcard⟩ := Finset.mem_powersetCard.mp hE
    have hdisj : Disjoint S E :=
      Disjoint.symm (Finset.disjoint_of_subset_left hEU disjoint_sdiff_self_left)
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.union_subset hSU (hEU.trans Finset.sdiff_subset), ?_⟩, Finset.subset_union_left⟩
    rw [Finset.card_union_of_disjoint hdisj, hEcard, Nat.add_sub_of_le hSk]
  · intro E₁ hE₁ E₂ hE₂ hEq
    have h1 := Finset.union_sdiff_cancel_left (Disjoint.symm (Finset.disjoint_of_subset_left
      (Finset.mem_powersetCard.mp hE₁).1 disjoint_sdiff_self_left))
    have h2 := Finset.union_sdiff_cancel_left (Disjoint.symm (Finset.disjoint_of_subset_left
      (Finset.mem_powersetCard.mp hE₂).1 disjoint_sdiff_self_left))
    rw [← h1, ← h2, hEq]
  · intro D hD
    obtain ⟨hDk, hSD⟩ := Finset.mem_filter.mp hD
    obtain ⟨hDU, hDcard⟩ := Finset.mem_powersetCard.mp hDk
    refine ⟨D \ S, Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff hDU Subset.rfl, ?_⟩,
      Finset.union_sdiff_of_subset hSD⟩
    rw [Finset.card_sdiff_of_subset hSD, hDcard]

private lemma card_transcriptFinset_filter_subset {n M : ℕ} {y : Fin n → ZMod 2}
    {A ℓ S : Finset (Fin n → ZMod 2)} (hℓ : ℓ ⊆ queriedWordSet y A) (hM : ℓ.card ≤ M)
    (hS : S ⊆ Finset.univ \ queriedWordSet y A) :
    ((transcriptFinset n M y A ℓ).filter (fun C ↦ S ⊆ C)).card =
      ((Finset.univ \ queriedWordSet y A).powersetCard (M - ℓ.card) |>.filter
        (fun D ↦ S ⊆ D)).card := by
  let B := queriedWordSet y A
  refine (Finset.card_bij (fun D _ ↦ ℓ ∪ D) ?_ ?_ ?_).symm
  · intro D hD
    obtain ⟨hDp, hSD⟩ := Finset.mem_filter.mp hD
    obtain ⟨hDW, hDcard⟩ := Finset.mem_powersetCard.mp hDp
    have hDB : Disjoint D B := Finset.disjoint_of_subset_left hDW disjoint_sdiff_self_left
    have hℓD : Disjoint ℓ D := Disjoint.mono_left hℓ hDB.symm
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, ?_⟩, ?_⟩, hSD.trans Finset.subset_union_right⟩
    · rw [Finset.card_union_of_disjoint hℓD, hDcard, Nat.add_sub_of_le hM]
    · change (ℓ ∪ D) ∩ B = ℓ
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hℓ,
        Finset.disjoint_iff_inter_eq_empty.mp hDB, Finset.union_empty]
  · intro D₁ hD₁ D₂ hD₂ hEq
    have hsub₁ := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hD₁).1).1
    have hsub₂ := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hD₂).1).1
    have h1 : (ℓ ∪ D₁) \ B = D₁ := by
      rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_empty_iff_subset.mpr hℓ, Finset.empty_union,
        Finset.sdiff_eq_self_of_disjoint
          (Finset.disjoint_of_subset_left hsub₁ disjoint_sdiff_self_left)]
    have h2 : (ℓ ∪ D₂) \ B = D₂ := by
      rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_empty_iff_subset.mpr hℓ, Finset.empty_union,
        Finset.sdiff_eq_self_of_disjoint
          (Finset.disjoint_of_subset_left hsub₂ disjoint_sdiff_self_left)]
    rw [← h1, ← h2, hEq]
  · intro C hC
    obtain ⟨hCt, hSC⟩ := Finset.mem_filter.mp hC
    obtain ⟨hCp, hCB⟩ := Finset.mem_filter.mp hCt
    have hCcard : C.card = M := (Finset.mem_powersetCard.mp hCp).2
    have hunion : ℓ ∪ (C \ B) = C := by
      rw [← hCB, Finset.union_comm, Finset.sdiff_union_inter]
    have hdisj : Disjoint ℓ (C \ B) := Disjoint.mono_left hℓ disjoint_sdiff_self_right
    have hDcard : (C \ B).card = M - ℓ.card := by
      have := Finset.card_union_of_disjoint hdisj; rw [hunion, hCcard] at this; omega
    have hSB : Disjoint S B := Finset.disjoint_of_subset_left hS disjoint_sdiff_self_left
    exact ⟨C \ B, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ C) Subset.rfl, hDcard⟩,
      Finset.subset_sdiff.mpr ⟨hSC, hSB⟩⟩, hunion⟩

private lemma card_transcriptFinset {n M : ℕ} {y : Fin n → ZMod 2}
    {A ℓ : Finset (Fin n → ZMod 2)} (hℓ : ℓ ⊆ queriedWordSet y A) (hM : ℓ.card ≤ M) :
    (transcriptFinset n M y A ℓ).card = (2 ^ n - A.card).choose (M - ℓ.card) := by
  have h0 := card_transcriptFinset_filter_subset (M := M) hℓ hM (Finset.empty_subset _)
  have hL : ((transcriptFinset n M y A ℓ).filter (fun C ↦ ∅ ⊆ C)) =
      transcriptFinset n M y A ℓ := Finset.filter_true_of_mem fun _ _ ↦ Finset.empty_subset _
  have hR : (((Finset.univ \ queriedWordSet y A).powersetCard (M - ℓ.card)).filter
      (fun D ↦ ∅ ⊆ D)) = (Finset.univ \ queriedWordSet y A).powersetCard (M - ℓ.card) :=
    Finset.filter_true_of_mem fun _ _ ↦ Finset.empty_subset _
  rwa [hL, hR, Finset.card_powersetCard, card_sdiff_univ_words, card_queriedWordSet] at h0

/-- Necessary and sufficient combinatorial conditions for `E_q(ℓ)` to have nonzero probability
under `fixedSizeCodebookMeasure n M`. -/
theorem transcriptEvent_meas_ne_zero_iff {n M : ℕ} {y : Fin n → ZMod 2}
    {A ℓ : Finset (Fin n → ZMod 2)} :
    fixedSizeCodebookMeasure n M (transcriptEvent y A ℓ) ≠ 0 ↔
      ℓ ⊆ queriedWordSet y A ∧ ℓ.card ≤ M ∧ M - ℓ.card ≤ 2 ^ n - A.card := by
  rw [fixedSizeCodebookMeasure_def, Ne,
    ProbabilityTheory.uniformOn_eq_zero_iff (Finset.finite_toSet _),
    ← coe_transcriptFinset, Finset.coe_eq_empty, ← ne_eq, ← Finset.nonempty_iff_ne_empty]
  constructor
  · rintro ⟨C, hC⟩
    obtain ⟨hCp, hCB⟩ := Finset.mem_filter.mp hC
    have hCcard : C.card = M := (Finset.mem_powersetCard.mp hCp).2
    have hℓsub : ℓ ⊆ queriedWordSet y A := hCB ▸ Finset.inter_subset_right
    have hℓM : ℓ.card ≤ M := hCcard ▸ (hCB ▸ Finset.card_le_card Finset.inter_subset_left)
    have hpos : 0 < (transcriptFinset n M y A ℓ).card := Finset.card_pos.mpr ⟨C, hC⟩
    rw [card_transcriptFinset hℓsub hℓM] at hpos
    exact ⟨hℓsub, hℓM, Nat.choose_ne_zero_iff.mp hpos.ne'⟩
  · rintro ⟨hℓ, hM, hKM⟩
    rw [← Finset.card_pos, card_transcriptFinset hℓ hM]; exact Nat.choose_pos hKM

/-- Positivity characterization `0 < P_C(E_q(ℓ))` in terms of `ℓ ⊆ B_q`, `|ℓ| ≤ M`, and
`M - |ℓ| ≤ 2^n - |A|` (`main.tex:736`). -/
theorem transcriptEvent_meas_pos_iff {n M : ℕ} {y : Fin n → ZMod 2}
    {A ℓ : Finset (Fin n → ZMod 2)} :
    0 < (fixedSizeCodebookMeasure n M).real (transcriptEvent y A ℓ) ↔
      ℓ ⊆ queriedWordSet y A ∧ ℓ.card ≤ M ∧ M - ℓ.card ≤ 2 ^ n - A.card := by
  rw [Measure.real, ENNReal.toReal_pos_iff, lt_top_iff_ne_top]
  exact ⟨fun h ↦ transcriptEvent_meas_ne_zero_iff.mp h.1.ne',
    fun h ↦ ⟨pos_iff_ne_zero.mpr (transcriptEvent_meas_ne_zero_iff.mpr h), measure_ne_top _ _⟩⟩

theorem isProbabilityMeasure_transcriptCondMeasure {n M : ℕ} {y : Fin n → ZMod 2}
    {A ℓ : Finset (Fin n → ZMod 2)}
    (hE : fixedSizeCodebookMeasure n M (transcriptEvent y A ℓ) ≠ 0) :
    IsProbabilityMeasure (transcriptCondMeasure n M y A ℓ) :=
  ProbabilityTheory.cond_isProbabilityMeasure hE

end EnsembleAndTranscript

/-! ### Conditional inclusion moments, expectation, variance, and Chebyshev concentration -/

section Theorem2UnqueriedDenominator

/-- Unqueried codebook-restricted denominator contribution
`U_A(C) = ∑_{z ∉ A} π(z) · 1{y^n ⊕ z ∈ C}` outside an arbitrary queried set `A` (`main.tex:736`).
-/
def setUnqueriedMass {n : ℕ} (y : Fin n → ZMod 2) (A : Finset (Fin n → ZMod 2))
    (pi : (Fin n → ZMod 2) → ℝ) (C : Finset (Fin n → ZMod 2)) : ℝ :=
  ∑ z ∈ Finset.univ \ A, if noiseEffect y z ∈ C then pi z else 0

/-- Definitional unfolding of `setUnqueriedMass`. -/
lemma setUnqueriedMass_def {n : ℕ} (y : Fin n → ZMod 2) (A : Finset (Fin n → ZMod 2))
    (pi : (Fin n → ZMod 2) → ℝ) (C : Finset (Fin n → ZMod 2)) :
    setUnqueriedMass y A pi C =
      ∑ z ∈ Finset.univ \ A, if noiseEffect y z ∈ C then pi z else 0 := by rfl

@[simp] lemma setUnqueriedMass_queriedSet {n : ℕ} (y : Fin n → ZMod 2)
    (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) (q : ℕ) (pi : (Fin n → ZMod 2) → ℝ)
    (C : Finset (Fin n → ZMod 2)) :
    setUnqueriedMass y (queriedSet zOrd q) pi C = unqueriedCodebookMass y C zOrd q pi := by
  rw [setUnqueriedMass_def, unqueriedCodebookMass_def]

/-- Ambient posterior tail mass `T_A = ∑_{z ∉ A} π(z)` outside a queried set `A` (`main.tex:736`).
-/
def setTailMass {n : ℕ} (A : Finset (Fin n → ZMod 2)) (pi : (Fin n → ZMod 2) → ℝ) : ℝ :=
  ∑ z ∈ Finset.univ \ A, pi z

/-- Definitional unfolding of `setTailMass`. -/
lemma setTailMass_def {n : ℕ} (A : Finset (Fin n → ZMod 2)) (pi : (Fin n → ZMod 2) → ℝ) :
    setTailMass A pi = ∑ z ∈ Finset.univ \ A, pi z := by rfl

@[simp] lemma setTailMass_queriedSet {n : ℕ} (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) (q : ℕ)
    (pi : (Fin n → ZMod 2) → ℝ) :
    setTailMass (queriedSet zOrd q) pi = ambientTailMass zOrd q pi := by
  rw [setTailMass_def, ambientTailMass_def]

/-- Identity `p_q = K_q / N_q = (M - |ℓ|) / (2^n - q)` in natural-subtraction cast form when
`E_q(ℓ)` has nonzero probability (`main.tex:736`). -/
theorem occupancyProb_eq_div_natSub {n M q : ℕ} {y : Fin n → ZMod 2}
    {A ℓ : Finset (Fin n → ZMod 2)} (hq : q < 2 ^ n)
    (hE : fixedSizeCodebookMeasure n M (transcriptEvent y A ℓ) ≠ 0) :
    occupancyProb n M ℓ.card q = ((M - ℓ.card : ℕ) : ℝ) / ((2 ^ n - q : ℕ) : ℝ) := by
  obtain ⟨_, hM, _⟩ := transcriptEvent_meas_ne_zero_iff.mp hE
  rw [occupancyProb_def, Nat.cast_sub hM, Nat.cast_sub hq.le]; push_cast; rfl

private lemma memLp_of_finite {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (X : Ω → ℝ) (p : ℝ≥0∞) : MemLp X p μ := by
  cases nonempty_fintype Ω
  exact MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable (∑ ω : Ω, ‖X ω‖)
    (Filter.Eventually.of_forall fun ω ↦
      Finset.single_le_sum (fun x _ ↦ norm_nonneg (X x)) (Finset.mem_univ ω))

private lemma integrable_of_finite {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] (X : Ω → ℝ) :
    Integrable X μ :=
  memLp_one_iff_integrable.mp (memLp_of_finite X 1)

private lemma integral_ite_mem_eq_measureReal {Ω : Type*} [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] (μ : Measure Ω)
    (P : Ω → Prop) [DecidablePred P] (v : ℝ) :
    (∫ ω, if P ω then v else 0 ∂μ) = v * μ.real {ω | P ω} := by
  have h1 : (fun ω ↦ if P ω then v else 0) = {ω | P ω}.indicator (fun _ ↦ v) := by
    ext ω; by_cases hP : P ω <;> simp [hP]
  rw [h1, integral_indicator_const _ MeasurableSet.of_discrete, smul_eq_mul, mul_comm]

private lemma transcriptCondMeasure_subset_real {n M : ℕ} {y : Fin n → ZMod 2}
    {A ℓ S : Finset (Fin n → ZMod 2)}
    (hE : fixedSizeCodebookMeasure n M (transcriptEvent y A ℓ) ≠ 0)
    (hS : S ⊆ Finset.univ \ queriedWordSet y A) :
    (transcriptCondMeasure n M y A ℓ).real {C | S ⊆ C} =
      (((Finset.univ \ queriedWordSet y A).powersetCard (M - ℓ.card) |>.filter
        (fun D ↦ S ⊆ D)).card : ℝ) /
      (((2 ^ n - A.card).choose (M - ℓ.card) : ℕ) : ℝ) := by
  obtain ⟨hℓ, hM, _⟩ := transcriptEvent_meas_ne_zero_iff.mp hE
  have hev : {C : Finset (Fin n → ZMod 2) | S ⊆ C} =
      ((Finset.univ.filter fun C : Finset (Fin n → ZMod 2) ↦ S ⊆ C) : Set _) := by ext C; simp
  have hinter : transcriptFinset n M y A ℓ ∩
      Finset.univ.filter (fun C : Finset (Fin n → ZMod 2) ↦ S ⊆ C) =
      (transcriptFinset n M y A ℓ).filter (fun C ↦ S ⊆ C) := by ext C; simp
  rw [Measure.real, transcriptCondMeasure_eq_uniformOn, hev,
    ProbabilityTheory.uniformOn_apply_finset, hinter,
    card_transcriptFinset_filter_subset hℓ hM hS, card_transcriptFinset hℓ hM,
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]

private lemma choose_pred_div_choose {N K : ℕ} (hN : 1 ≤ N) (hKN : K ≤ N) :
    ((if 1 ≤ K then (N - 1).choose (K - 1) else 0 : ℕ) : ℝ) / (N.choose K : ℝ) =
      (K : ℝ) / (N : ℝ) := by
  have hchoose_pos : (0 : ℝ) < (N.choose K : ℝ) := by exact_mod_cast Nat.choose_pos hKN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  split_ifs with hK
  · have hid : N * (N - 1).choose (K - 1) = N.choose K * K := by
      have := Nat.add_one_mul_choose_eq (N - 1) (K - 1)
      rwa [Nat.sub_add_cancel hN, Nat.sub_add_cancel hK] at this
    have hidR : (N : ℝ) * ((N - 1).choose (K - 1) : ℝ) = (N.choose K : ℝ) * (K : ℝ) := by
      exact_mod_cast hid
    rw [div_eq_div_iff hchoose_pos.ne' hN_pos.ne']; linarith
  · obtain rfl : K = 0 := by omega
    simp

private lemma choose_sub_two_div_choose {N K : ℕ} (hN : 2 ≤ N) (hKN : K ≤ N) :
    ((if 2 ≤ K then (N - 2).choose (K - 2) else 0 : ℕ) : ℝ) / (N.choose K : ℝ) =
      ((K : ℝ) * ((K : ℝ) - 1)) / ((N : ℝ) * ((N : ℝ) - 1)) := by
  have hchoose_pos : (0 : ℝ) < (N.choose K : ℝ) := by exact_mod_cast Nat.choose_pos hKN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  split_ifs with hK
  · have hid1 : N * (N - 1).choose (K - 1) = N.choose K * K := by
      have := Nat.add_one_mul_choose_eq (N - 1) (K - 1)
      rwa [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega)] at this
    have hid2 : (N - 1) * (N - 2).choose (K - 2) = (N - 1).choose (K - 1) * (K - 1) := by
      have := Nat.add_one_mul_choose_eq (N - 2) (K - 2)
      rwa [show N - 2 + 1 = N - 1 by omega, show K - 2 + 1 = K - 1 by omega] at this
    have hid : N * (N - 1) * (N - 2).choose (K - 2) = N.choose K * (K * (K - 1)) := by
      linear_combination N * hid2 + (K - 1) * hid1
    have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hcastK : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hidR : (N : ℝ) * ((N : ℝ) - 1) * ((N - 2).choose (K - 2) : ℝ) =
        (N.choose K : ℝ) * ((K : ℝ) * ((K : ℝ) - 1)) := by
      rw [← hcast, ← hcastK]; exact_mod_cast hid
    rw [div_eq_div_iff hchoose_pos.ne' (mul_ne_zero hN_pos.ne' hN1_pos.ne')]; linarith
  · rcases (show K = 0 ∨ K = 1 by omega) with rfl | rfl <;> simp

/-- Single-word conditional inclusion probability (`main.tex:770`): for `z ∉ A` with `|A| = q`,
`P_C{y^n ⊕ z ∈ C_n | E_q(ℓ)} = p_q`. -/
theorem cond_prob_mem_eq_occupancyProb {n M q : ℕ} {y z : Fin n → ZMod 2}
    {A ℓ : Finset (Fin n → ZMod 2)} (hAq : A.card = q) (hz : z ∉ A)
    (hE : fixedSizeCodebookMeasure n M (transcriptEvent y A ℓ) ≠ 0) :
    (transcriptCondMeasure n M y A ℓ).real {C | noiseEffect y z ∈ C} =
      occupancyProb n M ℓ.card q := by
  obtain ⟨_, _, hKM⟩ := transcriptEvent_meas_ne_zero_iff.mp hE
  have hq : q < 2 ^ n := by
    have hlt : A.card < (insert z A).card := by rw [Finset.card_insert_of_notMem hz]; omega
    exact hAq ▸ lt_of_lt_of_le hlt (card_le_two_pow _)
  have hcW : ({noiseEffect y z} : Finset _) ⊆ Finset.univ \ queriedWordSet y A := by
    rw [Finset.singleton_subset_iff, Finset.mem_sdiff]
    exact ⟨Finset.mem_univ _, by simpa [mem_queriedWordSet_iff] using hz⟩
  have hev : {C : Finset (Fin n → ZMod 2) | noiseEffect y z ∈ C} =
      {C | ({noiseEffect y z} : Finset _) ⊆ C} := by ext C; simp
  rw [hev, transcriptCondMeasure_subset_real hE hcW, hAq, occupancyProb_eq_div_natSub hq hE]
  set W := Finset.univ \ queriedWordSet y A
  have hWcard : W.card = 2 ^ n - q := by rw [card_sdiff_univ_words, card_queriedWordSet, hAq]
  have hcnt : ((W.powersetCard (M - ℓ.card)).filter
      (fun D ↦ ({noiseEffect y z} : Finset _) ⊆ D)).card =
      if 1 ≤ M - ℓ.card then (2 ^ n - q - 1).choose (M - ℓ.card - 1) else 0 := by
    split_ifs with hK
    · rw [card_powersetCard_filter_subset hcW (by simpa using hK), hWcard, Finset.card_singleton]
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro D hD hsub
      have := Finset.card_le_card hsub
      rw [(Finset.mem_powersetCard.mp hD).2, Finset.card_singleton] at this; omega
  rw [hcnt]; exact choose_pred_div_choose (by omega) (hAq ▸ hKM)

/-- Conditional variance of a single unqueried codeword-inclusion indicator (`main.tex:786`). -/
theorem cond_variance_indicator_eq {n M q : ℕ} {y z : Fin n → ZMod 2}
    {A ℓ : Finset (Fin n → ZMod 2)} (hAq : A.card = q) (hz : z ∉ A)
    (hE : fixedSizeCodebookMeasure n M (transcriptEvent y A ℓ) ≠ 0) :
    Var[fun C ↦ if noiseEffect y z ∈ C then (1 : ℝ) else 0;
      transcriptCondMeasure n M y A ℓ] =
      occupancyProb n M ℓ.card q * (1 - occupancyProb n M ℓ.card q) := by
  have := isProbabilityMeasure_transcriptCondMeasure hE
  set I : Finset (Fin n → ZMod 2) → ℝ := fun C ↦ if noiseEffect y z ∈ C then 1 else 0
  have hsq : I ^ 2 = I := by ext C; dsimp [I]; split_ifs <;> norm_num
  have hmean : (∫ C, I C ∂transcriptCondMeasure n M y A ℓ) = occupancyProb n M ℓ.card q := by
    rw [integral_ite_mem_eq_measureReal, one_mul, cond_prob_mem_eq_occupancyProb hAq hz hE]
  rw [ProbabilityTheory.variance_eq_sub (memLp_of_finite I 2), hsq, hmean]; ring

/-- Pairwise conditional inclusion probability for distinct `z, u ∉ A` (`main.tex:783-792`). -/
theorem cond_prob_pair_mem_eq {n M q : ℕ} {y z u : Fin n → ZMod 2}
    {A ℓ : Finset (Fin n → ZMod 2)} (hAq : A.card = q) (hz : z ∉ A) (hu : u ∉ A) (hzu : z ≠ u)
    (hE : fixedSizeCodebookMeasure n M (transcriptEvent y A ℓ) ≠ 0) :
    (transcriptCondMeasure n M y A ℓ).real {C | noiseEffect y z ∈ C ∧ noiseEffect y u ∈ C} =
      (((M - ℓ.card : ℕ) : ℝ) * (((M - ℓ.card : ℕ) : ℝ) - 1)) /
        (((2 ^ n - q : ℕ) : ℝ) * (((2 ^ n - q : ℕ) : ℝ) - 1)) := by
  obtain ⟨_, _, hKM⟩ := transcriptEvent_meas_ne_zero_iff.mp hE
  set W := Finset.univ \ queriedWordSet y A
  set S : Finset (Fin n → ZMod 2) := {noiseEffect y z, noiseEffect y u}
  have hScard : S.card = 2 := Finset.card_pair (by simpa [noiseEffect_inj] using hzu)
  have hSW : S ⊆ W := by
    intro c hc; rw [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl <;>
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simpa [mem_queriedWordSet_iff]⟩
  have hWcard : W.card = 2 ^ n - q := by rw [card_sdiff_univ_words, card_queriedWordSet, hAq]
  have hN2 : 2 ≤ 2 ^ n - q := by
    have := Finset.card_le_card hSW; rwa [hScard, hWcard] at this
  have hev : {C : Finset (Fin n → ZMod 2) | noiseEffect y z ∈ C ∧ noiseEffect y u ∈ C} =
      {C | S ⊆ C} := by ext C; simp [S, Finset.insert_subset_iff]
  rw [hev, transcriptCondMeasure_subset_real hE hSW, hAq]
  have hcnt : ((W.powersetCard (M - ℓ.card)).filter (fun D ↦ S ⊆ D)).card =
      if 2 ≤ M - ℓ.card then (2 ^ n - q - 2).choose (M - ℓ.card - 2) else 0 := by
    split_ifs with hK
    · rw [card_powersetCard_filter_subset hSW (by omega), hWcard, hScard]
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro D hD hsub
      have := Finset.card_le_card hsub
      rw [(Finset.mem_powersetCard.mp hD).2, hScard] at this; omega
  rw [hcnt]; exact choose_sub_two_div_choose hN2 (hAq ▸ hKM)

/-- Conditional covariance between distinct unqueried inclusion indicators (`main.tex:792`). -/
theorem cond_covariance_indicator_eq {n M q : ℕ} {y z u : Fin n → ZMod 2}
    {A ℓ : Finset (Fin n → ZMod 2)} (hAq : A.card = q) (hz : z ∉ A) (hu : u ∉ A) (hzu : z ≠ u)
    (hE : fixedSizeCodebookMeasure n M (transcriptEvent y A ℓ) ≠ 0) :
    cov[fun C ↦ if noiseEffect y z ∈ C then (1 : ℝ) else 0,
      fun C ↦ if noiseEffect y u ∈ C then (1 : ℝ) else 0;
      transcriptCondMeasure n M y A ℓ] =
      -(occupancyProb n M ℓ.card q * (1 - occupancyProb n M ℓ.card q)) /
        (((2 ^ n - q : ℕ) : ℝ) - 1) := by
  have := isProbabilityMeasure_transcriptCondMeasure hE
  have hN2 : 2 ≤ 2 ^ n - q := by
    have hsub : ({z, u} : Finset _) ⊆ Finset.univ \ A := by
      intro x hx; rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by assumption⟩
    have := Finset.card_le_card hsub
    rwa [Finset.card_pair hzu, card_sdiff_univ_words, hAq] at this
  have hq : q < 2 ^ n := by omega
  set Iz : Finset (Fin n → ZMod 2) → ℝ := fun C ↦ if noiseEffect y z ∈ C then 1 else 0
  set Iu : Finset (Fin n → ZMod 2) → ℝ := fun C ↦ if noiseEffect y u ∈ C then 1 else 0
  have hprod : Iz * Iu = fun C ↦ if noiseEffect y z ∈ C ∧ noiseEffect y u ∈ C then 1 else 0 := by
    ext C; dsimp [Iz, Iu]; by_cases h1 : noiseEffect y z ∈ C <;> by_cases h2 : noiseEffect y u ∈ C
      <;> simp [h1, h2]
  rw [ProbabilityTheory.covariance_eq_sub (memLp_of_finite Iz 2) (memLp_of_finite Iu 2), hprod,
    integral_ite_mem_eq_measureReal, one_mul, cond_prob_pair_mem_eq hAq hz hu hzu hE]
  have hmz : (∫ C, Iz C ∂transcriptCondMeasure n M y A ℓ) = occupancyProb n M ℓ.card q := by
    rw [integral_ite_mem_eq_measureReal, one_mul, cond_prob_mem_eq_occupancyProb hAq hz hE]
  have hmu : (∫ C, Iu C ∂transcriptCondMeasure n M y A ℓ) = occupancyProb n M ℓ.card q := by
    rw [integral_ite_mem_eq_measureReal, one_mul, cond_prob_mem_eq_occupancyProb hAq hu hE]
  change (((M - ℓ.card : ℕ) : ℝ) * (((M - ℓ.card : ℕ) : ℝ) - 1)) /
      (((2 ^ n - q : ℕ) : ℝ) * (((2 ^ n - q : ℕ) : ℝ) - 1)) -
      (∫ C, Iz C ∂transcriptCondMeasure n M y A ℓ) *
        (∫ C, Iu C ∂transcriptCondMeasure n M y A ℓ) = _
  rw [hmz, hmu, occupancyProb_eq_div_natSub hq hE]
  have hN2R : (2 : ℝ) ≤ ((2 ^ n - q : ℕ) : ℝ) := Nat.ofNat_le_cast.mpr hN2
  set N : ℝ := ((2 ^ n - q : ℕ) : ℝ)
  set K : ℝ := ((M - ℓ.card : ℕ) : ℝ)
  have hN0 : N ≠ 0 := by linarith
  have hN1 : N - 1 ≠ 0 := by linarith
  field_simp [hN0, hN1]; ring

/-- Conditional expectation `E_C[U_A | E_q(ℓ)] = p_q · T_A` under fixed-size random coding
(`main.tex:736, 776-780`). -/
theorem cond_expectation_setUnqueriedMass {n M q : ℕ} {y : Fin n → ZMod 2}
    {A ℓ : Finset (Fin n → ZMod 2)} (pi : (Fin n → ZMod 2) → ℝ)
    (hAq : A.card = q) (hq : q < 2 ^ n)
    (hE : fixedSizeCodebookMeasure n M (transcriptEvent y A ℓ) ≠ 0) :
    (∫ C, setUnqueriedMass y A pi C ∂transcriptCondMeasure n M y A ℓ) =
      occupancyProb n M ℓ.card q * setTailMass A pi := by
  rw [occupancyProb_eq_div_natSub hq hE]
  simp only [setUnqueriedMass_def, setTailMass_def]
  rw [integral_finsetSum _ (fun z _ ↦ integrable_of_finite _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  rw [integral_ite_mem_eq_measureReal,
    cond_prob_mem_eq_occupancyProb hAq (Finset.mem_sdiff.mp hz).2 hE,
    occupancyProb_eq_div_natSub hq hE, mul_comm]

/-- Conditional expectation `E_C[U_q | E_q(ℓ)] = Uhat_q = p_q · T_q` on the prefix `A_q`
(`main.tex:339, 736`). -/
theorem cond_expectation_unqueriedCodebookMass {n M q : ℕ} {y : Fin n → ZMod 2}
    (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) {ℓ : Finset (Fin n → ZMod 2)}
    (pi : (Fin n → ZMod 2) → ℝ) (hq : q < 2 ^ n)
    (hE : fixedSizeCodebookMeasure n M (transcriptEvent y (queriedSet zOrd q) ℓ) ≠ 0) :
    (∫ C, unqueriedCodebookMass y C zOrd q pi
      ∂transcriptCondMeasure n M y (queriedSet zOrd q) ℓ) =
      estUnqueriedMass (occupancyProb n M ℓ.card q) (ambientTailMass zOrd q pi) := by
  simp_rw [← setUnqueriedMass_queriedSet, estUnqueriedMass_def, ← setTailMass_queriedSet]
  exact cond_expectation_setUnqueriedMass pi (card_queriedSet_of_le zOrd hq.le) hq hE

/-- Section 3.5 bitwise conditional expectation (`main.tex:564`):
`E_C[U_{q,i}(a) | E_q(ℓ)] = p_q · T_{q,i}(a)`. -/
theorem cond_expectation_unqueriedBitMass {n M q : ℕ} {y : Fin n → ZMod 2}
    (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) {ℓ : Finset (Fin n → ZMod 2)}
    (pi : (Fin n → ZMod 2) → ℝ) (i : Fin n) (a : ZMod 2) (hq : q < 2 ^ n)
    (hE : fixedSizeCodebookMeasure n M (transcriptEvent y (queriedSet zOrd q) ℓ) ≠ 0) :
    (∫ C, unqueriedBitMass y C zOrd q pi i a
      ∂transcriptCondMeasure n M y (queriedSet zOrd q) ℓ) =
      occupancyProb n M ℓ.card q * tailBitMass y zOrd q pi i a := by
  let piBit : (Fin n → ZMod 2) → ℝ := fun z ↦ if noiseEffect y z i = a then pi z else 0
  have hfun : (fun C ↦ unqueriedBitMass y C zOrd q pi i a) =
      setUnqueriedMass y (queriedSet zOrd q) piBit := by
    ext C; rw [unqueriedBitMass_def, setUnqueriedMass_def]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    by_cases hc : noiseEffect y z ∈ C <;> simp [piBit, hc]
  have htail : setTailMass (queriedSet zOrd q) piBit = tailBitMass y zOrd q pi i a := by
    rw [setTailMass_def, tailBitMass_def]
  rw [hfun, ← htail]
  exact cond_expectation_setUnqueriedMass piBit (card_queriedSet_of_le zOrd hq.le) hq hE

private lemma offDiag_sum_eq_sq_sub {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℝ) :
    (∑ z ∈ s, ∑ u ∈ s.erase z, f z * f u) = (∑ z ∈ s, f z) ^ 2 - ∑ z ∈ s, f z ^ 2 := by
  have hsplit : ∀ z ∈ s, (∑ u ∈ s, f z * f u) = f z ^ 2 + ∑ u ∈ s.erase z, f z * f u :=
    fun z hz ↦ by rw [← Finset.add_sum_erase _ _ hz, sq]
  have htot : (∑ z ∈ s, f z) ^ 2 = ∑ z ∈ s, ∑ u ∈ s, f z * f u := by
    rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun z _ ↦ Finset.mul_sum _ _ _
  rw [htot, Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]; ring

/-- Exact conditional variance of `U_A` when `N_q = 2^n - q > 1` (`\label{eq:Uq_variance}`,
`main.tex:739-741, 798-806`). -/
theorem cond_variance_setUnqueriedMass_eq {n M q : ℕ} {y : Fin n → ZMod 2}
    {A ℓ : Finset (Fin n → ZMod 2)} (pi : (Fin n → ZMod 2) → ℝ)
    (hAq : A.card = q) (hNq : 1 < 2 ^ n - q)
    (hE : fixedSizeCodebookMeasure n M (transcriptEvent y A ℓ) ≠ 0) :
    Var[setUnqueriedMass y A pi; transcriptCondMeasure n M y A ℓ] =
      (((M - ℓ.card : ℕ) : ℝ) * ((2 ^ n - q - (M - ℓ.card) : ℕ) : ℝ)) /
        (((2 ^ n - q : ℕ) : ℝ) * ((2 ^ n - q - 1 : ℕ) : ℝ)) *
        ((∑ z ∈ Finset.univ \ A, pi z ^ 2) -
          setTailMass A pi ^ 2 / ((2 ^ n - q : ℕ) : ℝ)) := by
  have := isProbabilityMeasure_transcriptCondMeasure hE
  obtain ⟨_, _, hKM⟩ := transcriptEvent_meas_ne_zero_iff.mp hE
  have hKM' : M - ℓ.card ≤ 2 ^ n - q := hAq ▸ hKM
  have hq : q < 2 ^ n := by omega
  set μ := transcriptCondMeasure n M y A ℓ
  set s := Finset.univ \ A
  set I : (Fin n → ZMod 2) → Finset (Fin n → ZMod 2) → ℝ :=
    fun z C ↦ if noiseEffect y z ∈ C then 1 else 0
  have hfun : setUnqueriedMass y A pi = fun C ↦ ∑ z ∈ s, pi z * I z C := by
    ext C; rw [setUnqueriedMass_def]; refine Finset.sum_congr rfl fun z _ ↦ ?_
    dsimp [I]; split_ifs <;> ring
  rw [hfun, ProbabilityTheory.variance_fun_sum' (fun z _ ↦ memLp_of_finite _ 2)]
  have hNgt1R : (1 : ℝ) < ((2 ^ n - q : ℕ) : ℝ) := Nat.one_lt_cast.mpr hNq
  set p := occupancyProb n M ℓ.card q
  set N : ℝ := ((2 ^ n - q : ℕ) : ℝ)
  set K : ℝ := ((M - ℓ.card : ℕ) : ℝ)
  have hterm : ∀ z ∈ s, (∑ u ∈ s, cov[fun C ↦ pi z * I z C, fun C ↦ pi u * I u C; μ]) =
      pi z ^ 2 * (p * (1 - p)) +
        ∑ u ∈ s.erase z, pi z * pi u * (-(p * (1 - p)) / (N - 1)) := by
    intro z hz
    have hzA : z ∉ A := (Finset.mem_sdiff.mp hz).2
    rw [← Finset.add_sum_erase _ _ hz]; congr 1
    · rw [ProbabilityTheory.covariance_const_mul_left,
        ProbabilityTheory.covariance_const_mul_right,
        ProbabilityTheory.covariance_self Measurable.of_discrete.aemeasurable,
        cond_variance_indicator_eq hAq hzA hE]; ring
    · refine Finset.sum_congr rfl fun u hu ↦ ?_
      have hu_ne : u ≠ z := (Finset.mem_erase.mp hu).1
      have huA : u ∉ A := (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hu)).2
      rw [ProbabilityTheory.covariance_const_mul_left,
        ProbabilityTheory.covariance_const_mul_right,
        cond_covariance_indicator_eq hAq hzA huA hu_ne.symm hE]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul]
  have hoff : (∑ z ∈ s, ∑ u ∈ s.erase z, pi z * pi u * (-(p * (1 - p)) / (N - 1))) =
      (-(p * (1 - p)) / (N - 1)) * (setTailMass A pi ^ 2 - ∑ z ∈ s, pi z ^ 2) := by
    simp_rw [← Finset.sum_mul]; rw [offDiag_sum_eq_sq_sub s pi, setTailMass_def, mul_comm]
  rw [hoff]
  have hp : p = K / N := occupancyProb_eq_div_natSub hq hE
  have hNK : ((2 ^ n - q - (M - ℓ.card) : ℕ) : ℝ) = N - K := Nat.cast_sub hKM'
  have hN1_cast : ((2 ^ n - q - 1 : ℕ) : ℝ) = N - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hN0 : N ≠ 0 := by linarith
  have hN1 : N - 1 ≠ 0 := by linarith
  rw [hp, hNK, hN1_cast]; field_simp [hN0, hN1]; ring

/-- Specialized exact conditional variance of `unqueriedCodebookMass` on `A_q = queriedSet zOrd q`
when `N_q = 2^n - q > 1`. -/
theorem cond_variance_unqueriedCodebookMass_eq {n M q : ℕ} {y : Fin n → ZMod 2}
    (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) {ℓ : Finset (Fin n → ZMod 2)}
    (pi : (Fin n → ZMod 2) → ℝ) (hNq : 1 < 2 ^ n - q)
    (hE : fixedSizeCodebookMeasure n M (transcriptEvent y (queriedSet zOrd q) ℓ) ≠ 0) :
    Var[fun C ↦ unqueriedCodebookMass y C zOrd q pi;
      transcriptCondMeasure n M y (queriedSet zOrd q) ℓ] =
      (((M - ℓ.card : ℕ) : ℝ) * ((2 ^ n - q - (M - ℓ.card) : ℕ) : ℝ)) /
        (((2 ^ n - q : ℕ) : ℝ) * ((2 ^ n - q - 1 : ℕ) : ℝ)) *
        ((∑ z ∈ Finset.univ \ queriedSet zOrd q, pi z ^ 2) -
          ambientTailMass zOrd q pi ^ 2 / ((2 ^ n - q : ℕ) : ℝ)) := by
  simp_rw [← setUnqueriedMass_queriedSet, ← setTailMass_queriedSet]
  exact cond_variance_setUnqueriedMass_eq pi (card_queriedSet_of_le zOrd (by omega)) hNq hE

/-- When `N_q = 2^n - q = 1`, the remaining codebook membership is deterministic given `E_q(ℓ)`
and the conditional variance vanishes (`main.tex:746, 815`). -/
theorem cond_variance_setUnqueriedMass_eq_zero {n M q : ℕ} {y : Fin n → ZMod 2}
    {A ℓ : Finset (Fin n → ZMod 2)} (pi : (Fin n → ZMod 2) → ℝ)
    (hAq : A.card = q) (hNq : 2 ^ n - q = 1)
    (hE : fixedSizeCodebookMeasure n M (transcriptEvent y A ℓ) ≠ 0) :
    Var[setUnqueriedMass y A pi; transcriptCondMeasure n M y A ℓ] = 0 := by
  have := isProbabilityMeasure_transcriptCondMeasure hE
  obtain ⟨hℓ, hM, hKM⟩ := transcriptEvent_meas_ne_zero_iff.mp hE
  have hcard1 : (transcriptFinset n M y A ℓ).card = 1 := by
    rw [card_transcriptFinset hℓ hM, hAq, hNq]
    have hcases : M - ℓ.card = 0 ∨ M - ℓ.card = 1 := by omega
    rcases hcases with h0 | h1
    · rw [h0]; rfl
    · rw [h1]; rfl
  obtain ⟨C₀, hC₀⟩ := Finset.card_eq_one.mp hcard1
  have hae : setUnqueriedMass y A pi =ᵐ[transcriptCondMeasure n M y A ℓ]
      fun _ ↦ setUnqueriedMass y A pi C₀ := by
    rw [Filter.EventuallyEq, ae_iff]
    have hsub : {C | setUnqueriedMass y A pi C ≠ setUnqueriedMass y A pi C₀} ∩
        ((transcriptFinset n M y A ℓ : Finset _) : Set _) = ∅ := by ext C; simp [hC₀]
    rw [transcriptCondMeasure_eq_uniformOn,
      (ProbabilityTheory.uniformOn_eq_zero_iff (Finset.finite_toSet _)).mpr]
    simpa [Set.inter_comm] using hsub
  rw [ProbabilityTheory.variance_congr hae]
  simpa using ProbabilityTheory.variance_add_const (X := 0) (c := setUnqueriedMass y A pi C₀)
    aestronglyMeasurable_zero

/-- Specialized `N_q = 1` zero-variance identity on `A_q = queriedSet zOrd q` (`main.tex:746`). -/
theorem cond_variance_unqueriedCodebookMass_eq_zero {n M q : ℕ} {y : Fin n → ZMod 2}
    (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) {ℓ : Finset (Fin n → ZMod 2)}
    (pi : (Fin n → ZMod 2) → ℝ) (hNq : 2 ^ n - q = 1)
    (hE : fixedSizeCodebookMeasure n M (transcriptEvent y (queriedSet zOrd q) ℓ) ≠ 0) :
    Var[fun C ↦ unqueriedCodebookMass y C zOrd q pi;
      transcriptCondMeasure n M y (queriedSet zOrd q) ℓ] = 0 := by
  simp_rw [← setUnqueriedMass_queriedSet]
  exact cond_variance_setUnqueriedMass_eq_zero pi (card_queriedSet_of_le zOrd (by omega)) hNq hE

private lemma sum_sq_le_sq_sum_of_nonneg {α : Type*} (s : Finset α) {f : α → ℝ}
    (hf : ∀ z, 0 ≤ f z) : (∑ z ∈ s, f z ^ 2) ≤ (∑ z ∈ s, f z) ^ 2 := by
  classical
  have h := offDiag_sum_eq_sq_sub s f
  have hnn : 0 ≤ ∑ z ∈ s, ∑ u ∈ s.erase z, f z * f u :=
    Finset.sum_nonneg fun z _ ↦ Finset.sum_nonneg fun u _ ↦ mul_nonneg (hf z) (hf u)
  linarith

/-- Conditional variance upper bound `Var_C(U_A | E_q(ℓ)) ≤ p_q (1 - p_q) ∑_{z ∉ A} π(z)^2`
for all `q < 2^n` and nonnegative weights `π` (`\label{eq:Uq_variance}`, `main.tex:742, 811`). -/
theorem cond_variance_setUnqueriedMass_le {n M q : ℕ} {y : Fin n → ZMod 2}
    {A ℓ : Finset (Fin n → ZMod 2)} {pi : (Fin n → ZMod 2) → ℝ}
    (hAq : A.card = q) (hq : q < 2 ^ n)
    (hE : fixedSizeCodebookMeasure n M (transcriptEvent y A ℓ) ≠ 0)
    (hpi : ∀ z, 0 ≤ pi z) :
    Var[setUnqueriedMass y A pi; transcriptCondMeasure n M y A ℓ] ≤
      occupancyProb n M ℓ.card q * (1 - occupancyProb n M ℓ.card q) *
        ∑ z ∈ Finset.univ \ A, pi z ^ 2 := by
  obtain ⟨_, hM, hKM⟩ := transcriptEvent_meas_ne_zero_iff.mp hE
  have hKM' : M - ℓ.card ≤ 2 ^ n - q := hAq ▸ hKM
  have hp0 : 0 ≤ occupancyProb n M ℓ.card q := occupancyProb_nonneg hM hq
  have hp1 : 0 ≤ 1 - occupancyProb n M ℓ.card q := sub_nonneg.mpr (occupancyProb_le_one hKM' hq)
  have hS2 : 0 ≤ ∑ z ∈ Finset.univ \ A, pi z ^ 2 := Finset.sum_nonneg fun z _ ↦ sq_nonneg (pi z)
  rcases eq_or_lt_of_le (show 1 ≤ 2 ^ n - q by omega) with h1 | hgt
  · rw [cond_variance_setUnqueriedMass_eq_zero pi hAq h1.symm hE]
    exact mul_nonneg (mul_nonneg hp0 hp1) hS2
  · rw [cond_variance_setUnqueriedMass_eq pi hAq hgt hE]
    have hNgt1 : (1 : ℝ) < ((2 ^ n - q : ℕ) : ℝ) := Nat.one_lt_cast.mpr hgt
    have hKMR : ((M - ℓ.card : ℕ) : ℝ) ≤ ((2 ^ n - q : ℕ) : ℝ) := Nat.cast_le.mpr hKM'
    set N : ℝ := ((2 ^ n - q : ℕ) : ℝ)
    set K : ℝ := ((M - ℓ.card : ℕ) : ℝ)
    set S2 : ℝ := ∑ z ∈ Finset.univ \ A, pi z ^ 2
    have hp : occupancyProb n M ℓ.card q = K / N := occupancyProb_eq_div_natSub hq hE
    have hNK : ((2 ^ n - q - (M - ℓ.card) : ℕ) : ℝ) = N - K := Nat.cast_sub hKM'
    have hN1 : ((2 ^ n - q - 1 : ℕ) : ℝ) = N - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hK0 : 0 ≤ K := Nat.cast_nonneg _
    have hNK0 : 0 ≤ N - K := sub_nonneg.mpr hKMR
    have hT2 : S2 ≤ setTailMass A pi ^ 2 := by
      rw [setTailMass_def]; exact sum_sq_le_sq_sum_of_nonneg _ hpi
    rw [hp, hNK, hN1]
    have hdiff : K * (N - K) / (N * (N - 1)) * (S2 - setTailMass A pi ^ 2 / N) =
        K / N * (1 - K / N) * S2 -
          K * (N - K) / (N ^ 2 * (N - 1)) * (setTailMass A pi ^ 2 - S2) := by
      have hN0 : N ≠ 0 := by linarith
      have hN10 : N - 1 ≠ 0 := by linarith
      field_simp [hN0, hN10]; ring
    rw [hdiff]
    have hsub_nn : 0 ≤ K * (N - K) / (N ^ 2 * (N - 1)) * (setTailMass A pi ^ 2 - S2) := by
      refine mul_nonneg (div_nonneg (mul_nonneg hK0 hNK0) ?_) (sub_nonneg.mpr hT2)
      exact mul_nonneg (sq_nonneg N) (by linarith)
    linarith

/-- Specialized conditional variance upper bound on `A_q = queriedSet zOrd q`. -/
theorem cond_variance_unqueriedCodebookMass_le {n M q : ℕ} {y : Fin n → ZMod 2}
    (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) {ℓ : Finset (Fin n → ZMod 2)}
    {pi : (Fin n → ZMod 2) → ℝ} (hq : q < 2 ^ n)
    (hE : fixedSizeCodebookMeasure n M (transcriptEvent y (queriedSet zOrd q) ℓ) ≠ 0)
    (hpi : ∀ z, 0 ≤ pi z) :
    Var[fun C ↦ unqueriedCodebookMass y C zOrd q pi;
      transcriptCondMeasure n M y (queriedSet zOrd q) ℓ] ≤
      occupancyProb n M ℓ.card q * (1 - occupancyProb n M ℓ.card q) *
        ∑ z ∈ Finset.univ \ queriedSet zOrd q, pi z ^ 2 := by
  simp_rw [← setUnqueriedMass_queriedSet]
  exact cond_variance_setUnqueriedMass_le (card_queriedSet_of_le zOrd hq.le) hq hE hpi

/-- Effective unqueried tail support size
`N_eff(A) = (∑_{z ∉ A} π(z))^2 / ∑_{z ∉ A} π(z)^2` (`\label{eq:Neff_def}`, `main.tex:749`). -/
def effectiveTailSize {n : ℕ} (A : Finset (Fin n → ZMod 2)) (pi : (Fin n → ZMod 2) → ℝ) : ℝ :=
  (∑ z ∈ Finset.univ \ A, pi z) ^ 2 / ∑ z ∈ Finset.univ \ A, pi z ^ 2

/-- Definitional unfolding of `effectiveTailSize`. -/
lemma effectiveTailSize_def {n : ℕ} (A : Finset (Fin n → ZMod 2)) (pi : (Fin n → ZMod 2) → ℝ) :
    effectiveTailSize A pi =
      (∑ z ∈ Finset.univ \ A, pi z) ^ 2 / ∑ z ∈ Finset.univ \ A, pi z ^ 2 := by rfl

private lemma sum_sq_pos_of_setTailMass_pos {n : ℕ} {A : Finset (Fin n → ZMod 2)}
    {pi : (Fin n → ZMod 2) → ℝ} (hT : 0 < setTailMass A pi) :
    0 < ∑ z ∈ Finset.univ \ A, pi z ^ 2 := by
  by_contra hle; push Not at hle
  have hzero : ∑ z ∈ Finset.univ \ A, pi z ^ 2 = 0 :=
    le_antisymm hle (Finset.sum_nonneg fun z _ ↦ sq_nonneg (pi z))
  have hall : ∀ z ∈ Finset.univ \ A, pi z = 0 := fun z hz ↦ sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun u _ ↦ sq_nonneg (pi u))).mp hzero z hz)
  rw [setTailMass_def, Finset.sum_eq_zero hall] at hT
  exact lt_irrefl 0 hT

/-- Lower bound `1 ≤ N_eff(A)` whenever `π ≥ 0` and `T_A > 0`. -/
theorem one_le_effectiveTailSize {n : ℕ} {A : Finset (Fin n → ZMod 2)}
    {pi : (Fin n → ZMod 2) → ℝ} (hpi : ∀ z, 0 ≤ pi z) (hT : 0 < setTailMass A pi) :
    1 ≤ effectiveTailSize A pi := by
  rw [effectiveTailSize_def, one_le_div (sum_sq_pos_of_setTailMass_pos hT)]
  exact sum_sq_le_sq_sum_of_nonneg _ hpi

/-- Cauchy–Schwarz upper bound `N_eff(A) ≤ 2^n - |A|` whenever `T_A > 0`. -/
theorem effectiveTailSize_le_card {n : ℕ} {A : Finset (Fin n → ZMod 2)}
    {pi : (Fin n → ZMod 2) → ℝ} (hT : 0 < setTailMass A pi) :
    effectiveTailSize A pi ≤ (2 ^ n - A.card : ℝ) := by
  set s := Finset.univ \ A
  have hS2 : 0 < ∑ z ∈ s, pi z ^ 2 := sum_sq_pos_of_setTailMass_pos hT
  rw [effectiveTailSize_def, div_le_iff₀ hS2]
  have hscard : (s.card : ℝ) = (2 ^ n - A.card : ℝ) := by
    rw [card_sdiff_univ_words, Nat.cast_sub (card_le_two_pow A), Nat.cast_pow, Nat.cast_ofNat]
  rw [← hscard]
  have hnn : 0 ≤ ∑ z ∈ s, ∑ u ∈ s, (pi z - pi u) ^ 2 :=
    Finset.sum_nonneg fun z _ ↦ Finset.sum_nonneg fun u _ ↦ sq_nonneg _
  have hexp : (∑ z ∈ s, ∑ u ∈ s, (pi z - pi u) ^ 2) =
      2 * ((s.card : ℝ) * ∑ z ∈ s, pi z ^ 2 - (∑ z ∈ s, pi z) ^ 2) := by
    have h1 : ∀ z ∈ s, (∑ u ∈ s, (pi z - pi u) ^ 2) =
        (s.card : ℝ) * pi z ^ 2 - (2 * pi z) * (∑ u ∈ s, pi u) + ∑ u ∈ s, pi u ^ 2 := by
      intro z _
      have : (∑ u ∈ s, (pi z - pi u) ^ 2) =
          ∑ u ∈ s, (pi z ^ 2 - (2 * pi z) * pi u + pi u ^ 2) :=
        Finset.sum_congr rfl fun u _ ↦ by ring
      rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    ring
  linarith

/-- Chebyshev relative-error concentration bound (`\label{eq:Uq_concentration}`,
`main.tex:755-756, 818-820`):
`P_C(|U_A - p_q T_A| ≥ ε p_q T_A | E_q(ℓ)) ≤ (1 - p_q) / (ε^2 p_q N_eff(A))`. -/
theorem cond_prob_abs_unqueried_sub_ge_le {n M q : ℕ} {y : Fin n → ZMod 2}
    {A ℓ : Finset (Fin n → ZMod 2)} {pi : (Fin n → ZMod 2) → ℝ} {ε : ℝ}
    (hAq : A.card = q) (hq : q < 2 ^ n)
    (hE : fixedSizeCodebookMeasure n M (transcriptEvent y A ℓ) ≠ 0)
    (hpi : ∀ z, 0 ≤ pi z) (hp : 0 < occupancyProb n M ℓ.card q)
    (hT : 0 < setTailMass A pi) (hε : 0 < ε) :
    (transcriptCondMeasure n M y A ℓ).real
        {C | ε * occupancyProb n M ℓ.card q * setTailMass A pi ≤
          |setUnqueriedMass y A pi C - occupancyProb n M ℓ.card q * setTailMass A pi|} ≤
      (1 - occupancyProb n M ℓ.card q) /
        (ε ^ 2 * occupancyProb n M ℓ.card q * effectiveTailSize A pi) := by
  have := isProbabilityMeasure_transcriptCondMeasure hE
  set μ := transcriptCondMeasure n M y A ℓ
  set p := occupancyProb n M ℓ.card q
  set T := setTailMass A pi
  set S2 := ∑ z ∈ Finset.univ \ A, pi z ^ 2
  have hc : 0 < ε * p * T := mul_pos (mul_pos hε hp) hT
  have hS2 : 0 < S2 := sum_sq_pos_of_setTailMass_pos hT
  have hmean : μ[setUnqueriedMass y A pi] = p * T :=
    cond_expectation_setUnqueriedMass pi hAq hq hE
  have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq
    (μ := μ) (memLp_of_finite (setUnqueriedMass y A pi) 2) hc
  rw [hmean] at hcheb
  have hv_nn : 0 ≤ Var[setUnqueriedMass y A pi; μ] / (ε * p * T) ^ 2 :=
    div_nonneg (ProbabilityTheory.variance_nonneg _ _) (sq_nonneg _)
  have hreal : μ.real {C | ε * p * T ≤ |setUnqueriedMass y A pi C - p * T|} ≤
      Var[setUnqueriedMass y A pi; μ] / (ε * p * T) ^ 2 := by
    rw [Measure.real, ← ENNReal.toReal_ofReal hv_nn]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
  have hv_le : Var[setUnqueriedMass y A pi; μ] / (ε * p * T) ^ 2 ≤
      (p * (1 - p) * S2) / (ε * p * T) ^ 2 :=
    div_le_div_of_nonneg_right (cond_variance_setUnqueriedMass_le hAq hq hE hpi) (sq_nonneg _)
  have heq : (p * (1 - p) * S2) / (ε * p * T) ^ 2 =
      (1 - p) / (ε ^ 2 * p * effectiveTailSize A pi) := by
    rw [effectiveTailSize_def, ← setTailMass_def]
    change (p * (1 - p) * S2) / (ε * p * T) ^ 2 = (1 - p) / (ε ^ 2 * p * (T ^ 2 / S2))
    field_simp [hε.ne', hp.ne', hT.ne', hS2.ne']
  exact (hreal.trans hv_le).trans_eq heq

/-- Specialized Chebyshev relative-error concentration bound for `unqueriedCodebookMass` on the
ordered query prefix `A_q = queriedSet zOrd q`. -/
theorem cond_prob_abs_unqueriedCodebookMass_sub_ge_le {n M q : ℕ} {y : Fin n → ZMod 2}
    (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) {ℓ : Finset (Fin n → ZMod 2)}
    {pi : (Fin n → ZMod 2) → ℝ} {ε : ℝ} (hq : q < 2 ^ n)
    (hE : fixedSizeCodebookMeasure n M (transcriptEvent y (queriedSet zOrd q) ℓ) ≠ 0)
    (hpi : ∀ z, 0 ≤ pi z) (hp : 0 < occupancyProb n M ℓ.card q)
    (hT : 0 < ambientTailMass zOrd q pi) (hε : 0 < ε) :
    (transcriptCondMeasure n M y (queriedSet zOrd q) ℓ).real
        {C | ε * estUnqueriedMass (occupancyProb n M ℓ.card q) (ambientTailMass zOrd q pi) ≤
          |unqueriedCodebookMass y C zOrd q pi -
            estUnqueriedMass (occupancyProb n M ℓ.card q) (ambientTailMass zOrd q pi)|} ≤
      (1 - occupancyProb n M ℓ.card q) /
        (ε ^ 2 * occupancyProb n M ℓ.card q * effectiveTailSize (queriedSet zOrd q) pi) := by
  simp_rw [estUnqueriedMass_def, ← mul_assoc, ← setUnqueriedMass_queriedSet,
    ← setTailMass_queriedSet]
  exact cond_prob_abs_unqueried_sub_ge_le (card_queriedSet_of_le zOrd hq.le) hq hE hpi hp
    (by rwa [setTailMass_queriedSet]) hε

end Theorem2UnqueriedDenominator

/-! ### Random-linear-code conditional non-uniformity counterexample (`main.tex:831-835`) -/

section RandomLinearCodeCounterexample

/-- Family of `k`-dimensional binary linear codebooks `C = V ⊆ {0, 1}^n` (`main.tex:833`). -/
def linearCodebookSet (n k : ℕ) : Set (Finset (Fin n → ZMod 2)) :=
  {C | ∃ V : Submodule (ZMod 2) (Fin n → ZMod 2),
    Module.finrank (ZMod 2) V = k ∧ (Set.toFinite (V : Set (Fin n → ZMod 2))).toFinset = C}

/-- Definitional unfolding of `linearCodebookSet`. -/
lemma linearCodebookSet_def (n k : ℕ) :
    linearCodebookSet n k =
      {C | ∃ V : Submodule (ZMod 2) (Fin n → ZMod 2),
        Module.finrank (ZMod 2) V = k ∧
          (Set.toFinite (V : Set (Fin n → ZMod 2))).toFinset = C} := by rfl

/-- Distinct subspaces determine distinct `Finset` codebooks, giving a canonical bijection between
`{V : Submodule (ZMod 2) (Fin n → ZMod 2) | Module.finrank (ZMod 2) V = k}` and
`linearCodebookSet n k`. -/
theorem submodule_toFinset_injective (n : ℕ) :
    Function.Injective
      (fun V : Submodule (ZMod 2) (Fin n → ZMod 2) ↦
        (Set.toFinite (V : Set (Fin n → ZMod 2))).toFinset) := by
  intro V₁ V₂ h; ext x; simpa using congrArg (x ∈ ·) h

/-- Uniform random `k`-dimensional binary linear code ensemble (`main.tex:833`). -/
def randomLinearCodeMeasure (n k : ℕ) : Measure (Finset (Fin n → ZMod 2)) :=
  ProbabilityTheory.uniformOn (linearCodebookSet n k)

/-- Definitional unfolding of `randomLinearCodeMeasure`. -/
lemma randomLinearCodeMeasure_def (n k : ℕ) :
    randomLinearCodeMeasure n k = ProbabilityTheory.uniformOn (linearCodebookSet n k) := by rfl

instance instIsZeroOrProbabilityMeasureRandomLinearCode (n k : ℕ) :
    IsZeroOrProbabilityMeasure (randomLinearCodeMeasure n k) := by
  rw [randomLinearCodeMeasure_def]; infer_instance

/-- Random-linear-code ensemble conditioned on the transcript event `E_q(ℓ)` (`main.tex:833`). -/
def rlcTranscriptCondMeasure (n k : ℕ) (y : Fin n → ZMod 2) (A ℓ : Finset (Fin n → ZMod 2)) :
    Measure (Finset (Fin n → ZMod 2)) :=
  (randomLinearCodeMeasure n k)[|transcriptEvent y A ℓ]

/-- Definitional unfolding of `rlcTranscriptCondMeasure`. -/
lemma rlcTranscriptCondMeasure_def (n k : ℕ) (y : Fin n → ZMod 2)
    (A ℓ : Finset (Fin n → ZMod 2)) :
    rlcTranscriptCondMeasure n k y A ℓ =
      (randomLinearCodeMeasure n k)[|transcriptEvent y A ℓ] := by rfl

instance instIsZeroOrProbabilityMeasureRlcTranscriptCond (n k : ℕ) (y : Fin n → ZMod 2)
    (A ℓ : Finset (Fin n → ZMod 2)) :
    IsZeroOrProbabilityMeasure (rlcTranscriptCondMeasure n k y A ℓ) := by
  rw [rlcTranscriptCondMeasure_def]; infer_instance

private def embedPlane23 : (Fin 2 → ZMod 2) →ₗ[ZMod 2] (Fin 3 → ZMod 2) where
  toFun u := ![u 0, u 1, 0]
  map_add' u v := by ext i; fin_cases i <;> simp
  map_smul' r u := by ext i; fin_cases i <;> simp

private lemma embedPlane23_injective : Function.Injective embedPlane23 := by
  intro u v h; ext j; fin_cases j
  · simpa [embedPlane23] using congrFun h 0
  · simpa [embedPlane23] using congrFun h 1

/-- Explicit counterexample (`n = 3, k = 2, M = 4, y = 0`) formalizing the post-proof Remark
(`main.tex:831-835`): querying `A = {0, e₁, e₂}` with realized list `ℓ = {0, e₁, e₂}` has
positive random-linear-code probability, forces the unqueried sum `e₁ + e₂` to lie in the code
with conditional probability `1` by subspace linearity whereas `p_q = K_q / N_q = 1 / 5`, and
breaks the conditional-mean identity `E_{RLC}[U_q | E_q(ℓ)] = p_q T_q` even for a strictly
positive normalized posterior `π`. -/
theorem rlc_conditional_nonuniformity_counterexample :
    let e₁ : Fin 3 → ZMod 2 := ![1, 0, 0]
    let e₂ : Fin 3 → ZMod 2 := ![0, 1, 0]
    let A : Finset (Fin 3 → ZMod 2) := {0, e₁, e₂}
    let ℓ : Finset (Fin 3 → ZMod 2) := {0, e₁, e₂}
    let pi : (Fin 3 → ZMod 2) → ℝ := fun z ↦ if z = e₁ + e₂ then 1 / 2 else 1 / 14
    A.card = 3 ∧ e₁ + e₂ ∉ A ∧ (∀ z, 0 < pi z) ∧ (∑ z : Fin 3 → ZMod 2, pi z = 1) ∧
      randomLinearCodeMeasure 3 2 (transcriptEvent 0 A ℓ) ≠ 0 ∧
      (rlcTranscriptCondMeasure 3 2 0 A ℓ).real {C | noiseEffect 0 (e₁ + e₂) ∈ C} = 1 ∧
      occupancyProb 3 (2 ^ 2) ℓ.card 3 = 1 / 5 ∧
      (∫ C, setUnqueriedMass 0 A pi C ∂rlcTranscriptCondMeasure 3 2 0 A ℓ) ≠
        occupancyProb 3 (2 ^ 2) ℓ.card 3 * setTailMass A pi := by
  dsimp only
  set e₁ : Fin 3 → ZMod 2 := ![1, 0, 0]
  set e₂ : Fin 3 → ZMod 2 := ![0, 1, 0]
  set A : Finset (Fin 3 → ZMod 2) := {0, e₁, e₂}
  set pi : (Fin 3 → ZMod 2) → ℝ := fun z ↦ if z = e₁ + e₂ then 1 / 2 else 1 / 14
  have hAcard : A.card = 3 := by decide
  have hsum_notMem : e₁ + e₂ ∉ A := by decide
  have hpi_pos : ∀ z, 0 < pi z := fun z ↦ by dsimp [pi]; split_ifs <;> norm_num
  have hpi_sum : ∑ z : Fin 3 → ZMod 2, pi z = 1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (e₁ + e₂))]
    have hrest : ∑ x ∈ (Finset.univ : Finset (Fin 3 → ZMod 2)).erase (e₁ + e₂), pi x =
        ∑ _x ∈ (Finset.univ : Finset (Fin 3 → ZMod 2)).erase (e₁ + e₂), (1 / 14 : ℝ) :=
      Finset.sum_congr rfl fun z hz ↦ by simp [pi, (Finset.mem_erase.mp hz).1]
    have hcnt : ((Finset.univ : Finset (Fin 3 → ZMod 2)).erase (e₁ + e₂)).card = 7 := by decide
    rw [hrest, Finset.sum_const, hcnt]; simp [pi]; norm_num
  set V₀ : Submodule (ZMod 2) (Fin 3 → ZMod 2) := LinearMap.range embedPlane23
  have hV₀_rank : Module.finrank (ZMod 2) V₀ = 2 := by
    rw [LinearMap.finrank_range_of_inj embedPlane23_injective, Module.finrank_fin_fun]
  have hmem_V₀ : ∀ v : Fin 3 → ZMod 2, v ∈ V₀ ↔ v 2 = 0 := fun v ↦
    ⟨fun ⟨u, hu⟩ ↦ hu ▸ rfl,
      fun hv2 ↦ ⟨![v 0, v 1], by ext i; fin_cases i <;> simp [embedPlane23, hv2]⟩⟩
  set C₀ : Finset (Fin 3 → ZMod 2) := (Set.toFinite (V₀ : Set (Fin 3 → ZMod 2))).toFinset
  have hB : queriedWordSet 0 A = A := by ext c; simp [mem_queriedWordSet_iff, noiseEffect_def]
  have hC₀_event : C₀ ∈ linearCodebookSet 3 2 ∩ transcriptEvent 0 A A := by
    refine ⟨⟨V₀, hV₀_rank, rfl⟩, ?_⟩
    rw [mem_transcriptEvent_iff, hB]; ext v; rw [Finset.mem_inter]
    refine ⟨fun h ↦ h.2, fun hvA ↦ ⟨?_, hvA⟩⟩
    rw [Set.Finite.mem_toFinset, SetLike.mem_coe, hmem_V₀]
    rcases (by simpa [A] using hvA : v = 0 ∨ v = e₁ ∨ v = e₂) with rfl | rfl | rfl <;> decide
  have hmeas_ne : randomLinearCodeMeasure 3 2 (transcriptEvent 0 A A) ≠ 0 := by
    rw [randomLinearCodeMeasure_def, Ne, ProbabilityTheory.uniformOn_eq_zero_iff (Set.toFinite _)]
    exact Set.nonempty_iff_ne_empty.mp ⟨C₀, hC₀_event⟩
  have hsub_sum : linearCodebookSet 3 2 ∩ transcriptEvent 0 A A ⊆
      {C | noiseEffect 0 (e₁ + e₂) ∈ C} := by
    rintro C ⟨⟨V, _, rfl⟩, hCE⟩
    rw [mem_transcriptEvent_iff, hB] at hCE
    have hmemV : ∀ w ∈ A, w ∈ V := fun w hw ↦ by
      rw [← hCE, Finset.mem_inter, Set.Finite.mem_toFinset] at hw; exact hw.1
    change noiseEffect 0 (e₁ + e₂) ∈ (Set.toFinite (V : Set (Fin 3 → ZMod 2))).toFinset
    rw [Set.Finite.mem_toFinset, SetLike.mem_coe, noiseEffect_def, zero_add]
    exact V.add_mem (hmemV e₁ (by simp [A])) (hmemV e₂ (by simp [A]))
  have hcond_eq : rlcTranscriptCondMeasure 3 2 0 A A =
      ProbabilityTheory.uniformOn (linearCodebookSet 3 2 ∩ transcriptEvent 0 A A) := by
    rw [rlcTranscriptCondMeasure_def, randomLinearCodeMeasure_def,
      uniformOn_cond_eq_inter (Set.toFinite _)]
  have hprob1 :
      (rlcTranscriptCondMeasure 3 2 0 A A).real {C | noiseEffect 0 (e₁ + e₂) ∈ C} = 1 := by
    rw [Measure.real, hcond_eq,
      ProbabilityTheory.uniformOn_eq_one_of (Set.toFinite _) ⟨C₀, hC₀_event⟩ hsub_sum,
      ENNReal.toReal_one]
  have hpq : occupancyProb 3 (2 ^ 2) A.card 3 = 1 / 5 := by
    rw [occupancyProb_def, hAcard]; norm_num
  have hT_le : setTailMass A pi ≤ 1 := by
    rw [setTailMass_def, ← hpi_sum]
    exact Finset.sum_le_univ_sum_of_nonneg fun z ↦ (hpi_pos z).le
  have hint_ge : (1 / 2 : ℝ) ≤
      ∫ C, setUnqueriedMass 0 A pi C ∂rlcTranscriptCondMeasure 3 2 0 A A := by
    have : IsProbabilityMeasure (rlcTranscriptCondMeasure 3 2 0 A A) :=
      ProbabilityTheory.cond_isProbabilityMeasure hmeas_ne
    have hpt : ∀ C ∈ linearCodebookSet 3 2 ∩ transcriptEvent 0 A A,
        (1 / 2 : ℝ) ≤ setUnqueriedMass 0 A pi C := fun C hC ↦ by
      have hin : noiseEffect 0 (e₁ + e₂) ∈ C := hsub_sum hC
      have hle := Finset.single_le_sum (f := fun z ↦ if noiseEffect 0 z ∈ C then pi z else 0)
        (fun z _ ↦ by split_ifs; exacts [(hpi_pos z).le, le_rfl])
        (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hsum_notMem⟩)
      simpa [setUnqueriedMass_def, hin, pi] using hle
    have hae : (fun _ : Finset (Fin 3 → ZMod 2) ↦ (1 / 2 : ℝ)) ≤ᵐ[
        rlcTranscriptCondMeasure 3 2 0 A A] setUnqueriedMass 0 A pi := by
      rw [Filter.EventuallyLE, ae_iff, hcond_eq,
        ProbabilityTheory.uniformOn_eq_zero_iff (Set.toFinite _)]
      ext C; exact ⟨fun ⟨hC, hnot⟩ ↦ False.elim (hnot (hpt C hC)), False.elim⟩
    calc (1 / 2 : ℝ) = ∫ _, (1 / 2 : ℝ) ∂rlcTranscriptCondMeasure 3 2 0 A A := by simp
      _ ≤ ∫ C, setUnqueriedMass 0 A pi C ∂rlcTranscriptCondMeasure 3 2 0 A A :=
        integral_mono_ae (integrable_of_finite _) (integrable_of_finite _) hae
  have hneq : (∫ C, setUnqueriedMass 0 A pi C ∂rlcTranscriptCondMeasure 3 2 0 A A) ≠
      occupancyProb 3 (2 ^ 2) A.card 3 * setTailMass A pi := by rw [hpq]; linarith
  exact ⟨hAcard, hsum_notMem, hpi_pos, hpi_sum, hmeas_ne, hprob1, hpq, hneq⟩

end RandomLinearCodeCounterexample

/-! ### Concrete intended-domain joint non-vacuity check -/

section NonVacuity

/-- Explicit `n = 3, M = 4, q = 2` witness with strictly positive normalized posterior `π` on
`{0, 1}^3` jointly satisfying all hypotheses of Theorem 2 with `1 < N_q`, `0 < p_q < 1`,
`0 < T_q`, strictly positive conditional variance `Var_C(U_q | E_q(ℓ)) > 0`, and a nontrivial
Chebyshev concentration bound `< 1` at relative tolerance `ε = 1 / 2`. -/
theorem randomCodebook_theorem2_nonvacuous :
    ∃ (zOrd : Fin (2 ^ 3) ≃ (Fin 3 → ZMod 2)) (ℓ : Finset (Fin 3 → ZMod 2))
      (pi : (Fin 3 → ZMod 2) → ℝ),
      (∀ z, 0 < pi z) ∧ (∑ z : Fin 3 → ZMod 2, pi z = 1) ∧
      fixedSizeCodebookMeasure 3 4 (transcriptEvent 0 (queriedSet zOrd 2) ℓ) ≠ 0 ∧
      1 < 2 ^ 3 - 2 ∧
      0 < occupancyProb 3 4 ℓ.card 2 ∧ occupancyProb 3 4 ℓ.card 2 < 1 ∧
      0 < ambientTailMass zOrd 2 pi ∧
      0 < Var[fun C ↦ unqueriedCodebookMass 0 C zOrd 2 pi;
        transcriptCondMeasure 3 4 0 (queriedSet zOrd 2) ℓ] ∧
      (1 - occupancyProb 3 4 ℓ.card 2) /
        ((1 / 2 : ℝ) ^ 2 * occupancyProb 3 4 ℓ.card 2 *
          effectiveTailSize (queriedSet zOrd 2) pi) < 1 ∧
      (transcriptCondMeasure 3 4 0 (queriedSet zOrd 2) ℓ).real
        {C | (1 / 2 : ℝ) * estUnqueriedMass (occupancyProb 3 4 ℓ.card 2)
            (ambientTailMass zOrd 2 pi) ≤
          |unqueriedCodebookMass 0 C zOrd 2 pi -
            estUnqueriedMass (occupancyProb 3 4 ℓ.card 2) (ambientTailMass zOrd 2 pi)|} < 1 := by
  have hcard : Fintype.card (Fin 3 → ZMod 2) = Fintype.card (Fin (2 ^ 3)) := by decide
  let zOrd : Fin (2 ^ 3) ≃ (Fin 3 → ZMod 2) := (Fintype.equivOfCardEq hcard).symm
  let ℓ : Finset (Fin 3 → ZMod 2) := {noiseEffect 0 (zOrd 0)}
  let pi : (Fin 3 → ZMod 2) → ℝ := fun z ↦
    let j := (zOrd.symm z).1
    if j < 2 then 1 / 20 else if j = 2 then 1 / 5 else 7 / 50
  refine ⟨zOrd, ℓ, pi, ?_⟩
  have hℓ_card : ℓ.card = 1 := Finset.card_singleton _
  have hA_card : (queriedSet zOrd 2).card = 2 := card_queriedSet_of_le zOrd (by norm_num)
  have hE : fixedSizeCodebookMeasure 3 4 (transcriptEvent 0 (queriedSet zOrd 2) ℓ) ≠ 0 := by
    rw [transcriptEvent_meas_ne_zero_iff]
    refine ⟨?_, by rw [hℓ_card]; norm_num, by rw [hℓ_card, hA_card]; norm_num⟩
    rw [Finset.singleton_subset_iff, mem_queriedWordSet_iff, noiseEffect_involutive,
      mem_queriedSet_iff]; simp
  have hpi_pos : ∀ z, 0 < pi z := fun z ↦ by dsimp [pi]; split_ifs <;> norm_num
  have hpi_sum : ∑ z : Fin 3 → ZMod 2, pi z = 1 := by
    rw [← Equiv.sum_comp zOrd pi]; simp only [pi, Equiv.symm_apply_apply]
    change ∑ j : Fin 8,
      (if j.1 < 2 then (1 / 20 : ℝ) else if j.1 = 2 then 1 / 5 else 7 / 50) = 1
    rw [Fin.sum_univ_eight]; norm_num
  have htail_sum : ∀ g : (Fin 3 → ZMod 2) → ℝ,
      (∑ z ∈ Finset.univ \ queriedSet zOrd 2, g z) =
        ∑ j : Fin 8, if ¬ j.1 < 2 then g (zOrd j) else 0 := fun g ↦ by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun z _ ↦ zOrd.symm z) ?_ (fun _ _ _ _ h ↦ zOrd.symm.injective h)
      ?_ (fun _ _ ↦ by simp)
    · intro z hz; rw [Finset.mem_sdiff, mem_queriedSet_iff] at hz
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz.2⟩
    · intro j hj
      refine ⟨zOrd j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩, zOrd.symm_apply_apply j⟩
      rw [mem_queriedSet_iff, zOrd.symm_apply_apply]; exact (Finset.mem_filter.mp hj).2
  have hT_val : ambientTailMass zOrd 2 pi = 9 / 10 := by
    rw [ambientTailMass_def, htail_sum pi]; simp only [pi, Equiv.symm_apply_apply]
    rw [Fin.sum_univ_eight]; norm_num
  have hS2_val : (∑ z ∈ Finset.univ \ queriedSet zOrd 2, pi z ^ 2) = 69 / 500 := by
    rw [htail_sum (fun z ↦ pi z ^ 2)]; simp only [pi, Equiv.symm_apply_apply]
    rw [Fin.sum_univ_eight]; norm_num
  have hp_val : occupancyProb 3 4 ℓ.card 2 = 1 / 2 := by
    rw [occupancyProb_def, hℓ_card]; norm_num
  have hvar_pos : 0 < Var[fun C ↦ unqueriedCodebookMass 0 C zOrd 2 pi;
      transcriptCondMeasure 3 4 0 (queriedSet zOrd 2) ℓ] := by
    rw [cond_variance_unqueriedCodebookMass_eq zOrd pi (by norm_num) hE, hℓ_card, hS2_val, hT_val]
    norm_num
  have hNeff_val : effectiveTailSize (queriedSet zOrd 2) pi = 135 / 23 := by
    rw [effectiveTailSize_def, ← ambientTailMass_def, hT_val, hS2_val]; norm_num
  have hbound_lt : (1 - occupancyProb 3 4 ℓ.card 2) /
      ((1 / 2 : ℝ) ^ 2 * occupancyProb 3 4 ℓ.card 2 *
        effectiveTailSize (queriedSet zOrd 2) pi) < 1 := by rw [hp_val, hNeff_val]; norm_num
  have hprob_lt : (transcriptCondMeasure 3 4 0 (queriedSet zOrd 2) ℓ).real
      {C | (1 / 2 : ℝ) * estUnqueriedMass (occupancyProb 3 4 ℓ.card 2)
          (ambientTailMass zOrd 2 pi) ≤
        |unqueriedCodebookMass 0 C zOrd 2 pi -
          estUnqueriedMass (occupancyProb 3 4 ℓ.card 2) (ambientTailMass zOrd 2 pi)|} < 1 :=
    (cond_prob_abs_unqueriedCodebookMass_sub_ge_le zOrd (by norm_num) hE
      (fun z ↦ (hpi_pos z).le) (by rw [hp_val]; norm_num) (by rw [hT_val]; norm_num)
      (by norm_num)).trans_lt hbound_lt
  exact ⟨hpi_pos, hpi_sum, hE, by norm_num, by rw [hp_val]; norm_num, by rw [hp_val]; norm_num,
    by rw [hT_val]; norm_num, hvar_pos, hbound_lt, hprob_lt⟩

end NonVacuity

end Papers.arxiv_2608_04068
