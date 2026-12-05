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

public import Mathlib.Data.EReal.Basic
public import Papers.arxiv_2608_04068.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tail-Calibrated Soft-Output GRAND: Stopping Rules, Soft Output, and Calibration

Stopping modes, iterative decoder loop correctness, bitwise posterior tail masses, finite-state
forward-backward smoothing, plug-in bitwise APP and log-likelihood ratio estimators, extrinsic
information with a priori bit LLRs, expected calibration error, and the software-work proxy.

## Main declarations

* `Papers.arxiv_2608_04068.firstHitIndex`, `Papers.arxiv_2608_04068.firstListedCodeword`,
  `Papers.arxiv_2608_04068.firstHitStop`, `Papers.arxiv_2608_04068.listSizeStop`,
  `Papers.arxiv_2608_04068.tailCalibratedStop`,
  `Papers.arxiv_2608_04068.firstListedCodeword_tailCalibratedStop`,
  `Papers.arxiv_2608_04068.TailCalibratedTranscript`,
  `Papers.arxiv_2608_04068.runTailCalibratedAlg`,
  `Papers.arxiv_2608_04068.runTailCalibratedAlg_correct`: first-hit codeword, stopping rules,
  hard-decision invariance, and iterative decoder procedure correctness.
* `Papers.arxiv_2608_04068.tailBitMass`, `Papers.arxiv_2608_04068.tailBitMarginal`,
  `Papers.arxiv_2608_04068.fullSpaceBitMass`, `Papers.arxiv_2608_04068.backwardMass`,
  `Papers.arxiv_2608_04068.forwardMass_mul_backwardMass_eq_sum`,
  `Papers.arxiv_2608_04068.fullSpaceBitMass_gibbsPosterior_firstOrderEnergy`,
  `Papers.arxiv_2608_04068.queriedBitMass`, `Papers.arxiv_2608_04068.unqueriedBitMass`,
  `Papers.arxiv_2608_04068.estBitAPP`, `Papers.arxiv_2608_04068.appLLR`,
  `Papers.arxiv_2608_04068.appLLREReal`: bitwise soft-output quantities and forward-backward
  smoothing under standard Lean axioms.
* `Papers.arxiv_2608_04068.priorLLR`, `Papers.arxiv_2608_04068.priorAugmentedEnergy`,
  `Papers.arxiv_2608_04068.priorAugmentedAlpha`, `Papers.arxiv_2608_04068.extrinsicLLR`,
  `Papers.arxiv_2608_04068.expectedCalibrationError`,
  `Papers.arxiv_2608_04068.softwareWorkProxy`: extrinsic LLRs, calibration error, and work proxy.

## Source correspondence

From `main.tex` (`arXiv:2608.04068v1`):
* Section 3 (`main.tex:275-276`), Section 3.4 (`\label{eq:pmiss_hat}`, `main.tex:506-526`),
  Section 3.6 Algorithm 1 (`\label{alg:tail_calibrated_sogrand}`, `main.tex:611-664`), and
  Remark 2 (`\label{rem:decoding_modes}`, `main.tex:673-693`).
* Section 3.5 (`\label{subsec:bitwise_soft_output}`,
  `main.tex:532-587`) and Remark 1 (`main.tex:590-594`).
* Section 5.1 (`main.tex:992-999`) and Section 5.2 (`\label{eq:C_sw}`, `main.tex:1156-1162`).
-/

public section
noncomputable section
namespace Papers.arxiv_2608_04068
open Finset Real

/-! ### First-hit codeword, stopping rules, and iterative decoder procedure -/

/-- Earliest successful query index `j_q^{\mathrm{first}} = \min J_q` when `J_q` is nonempty. -/
def firstHitIndex {n : ℕ} (y : Fin n → ZMod 2) (C : Finset (Fin n → ZMod 2))
    (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) (q : ℕ) (h : (hitIndices y C zOrd q).Nonempty) :
    Fin (2 ^ n) := (hitIndices y C zOrd q).min' h

/-- Definitional unfolding of `firstHitIndex`. -/
lemma firstHitIndex_def {n : ℕ} (y : Fin n → ZMod 2) (C : Finset (Fin n → ZMod 2))
    (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) (q : ℕ) (h : (hitIndices y C zOrd q).Nonempty) :
    firstHitIndex y C zOrd q h = (hitIndices y C zOrd q).min' h := by rfl

/-- First codeword `c_q^{\mathrm{first}} = y^n ⊕ z^{(j_q^{\mathrm{first}})}` found during the
first `q` membership queries, or `none` if no codeword has been found yet. -/
def firstListedCodeword {n : ℕ} (y : Fin n → ZMod 2) (C : Finset (Fin n → ZMod 2))
    (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) (q : ℕ) : Option (Fin n → ZMod 2) :=
  if h : (hitIndices y C zOrd q).Nonempty then
    some (noiseEffect y (zOrd (firstHitIndex y C zOrd q h))) else none

/-- Definitional unfolding of `firstListedCodeword`. -/
lemma firstListedCodeword_def {n : ℕ} (y : Fin n → ZMod 2) (C : Finset (Fin n → ZMod 2))
    (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) (q : ℕ) :
    firstListedCodeword y C zOrd q = if h : (hitIndices y C zOrd q).Nonempty then
      some (noiseEffect y (zOrd (firstHitIndex y C zOrd q h))) else none := by rfl

lemma hitIndices_mono {n : ℕ} (y : Fin n → ZMod 2) (C : Finset (Fin n → ZMod 2))
    (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) {q₁ q₂ : ℕ} (hq : q₁ ≤ q₂) :
    hitIndices y C zOrd q₁ ⊆ hitIndices y C zOrd q₂ := fun _ hj ↦ by
  rw [mem_hitIndices_iff] at hj ⊢; exact ⟨lt_of_lt_of_le hj.1 hq, hj.2⟩

lemma codewordList_mono {n : ℕ} (y : Fin n → ZMod 2) (C : Finset (Fin n → ZMod 2))
    (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) {q₁ q₂ : ℕ} (hq : q₁ ≤ q₂) :
    codewordList y C zOrd q₁ ⊆ codewordList y C zOrd q₂ := fun _ hc ↦ by
  rw [mem_codewordList_iff] at hc ⊢; exact ⟨lt_of_lt_of_le hc.1 hq, hc.2⟩

private lemma codewordList_nonempty_iff_hitIndices {n : ℕ} (y : Fin n → ZMod 2)
    (C : Finset (Fin n → ZMod 2)) (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) (q : ℕ) :
    (codewordList y C zOrd q).Nonempty ↔ (hitIndices y C zOrd q).Nonempty := by
  rw [← Finset.card_pos, ← Finset.card_pos, card_codewordList_eq_card_hitIndices]

@[simp] lemma hitIndices_zero {n : ℕ} (y : Fin n → ZMod 2) (C : Finset (Fin n → ZMod 2))
    (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) : hitIndices y C zOrd 0 = ∅ := by
  ext j; simp [mem_hitIndices_iff]

@[simp] lemma codewordList_zero {n : ℕ} (y : Fin n → ZMod 2) (C : Finset (Fin n → ZMod 2))
    (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) : codewordList y C zOrd 0 = ∅ := by
  ext c; simp [mem_codewordList_iff]

/-- Whenever `firstListedCodeword` returns `some c`, `c` belongs to `codewordList y C zOrd q`. -/
theorem firstListedCodeword_mem_codewordList {n : ℕ} (y : Fin n → ZMod 2)
    (C : Finset (Fin n → ZMod 2)) (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) (q : ℕ)
    {c : Fin n → ZMod 2} (hc : firstListedCodeword y C zOrd q = some c) :
    c ∈ codewordList y C zOrd q := by
  rw [firstListedCodeword_def] at hc; split_ifs at hc with h
  injection hc with hc'; rw [← hc', codewordList_def, firstHitIndex_def]
  exact Finset.mem_image_of_mem _ (Finset.min'_mem _ h)

@[simp] theorem firstListedCodeword_eq_none_iff {n : ℕ} (y : Fin n → ZMod 2)
    (C : Finset (Fin n → ZMod 2)) (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) (q : ℕ) :
    firstListedCodeword y C zOrd q = none ↔ codewordList y C zOrd q = ∅ := by
  rw [firstListedCodeword_def, ← Finset.not_nonempty_iff_eq_empty,
    codewordList_nonempty_iff_hitIndices]; split_ifs with h <;> simp [h]

/-- Once a codeword is found by query `q₁`, queries `q₂ ≥ q₁` leave `firstHitIndex` unchanged. -/
theorem firstHitIndex_eq_of_le {n : ℕ} (y : Fin n → ZMod 2) (C : Finset (Fin n → ZMod 2))
    (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) {q₁ q₂ : ℕ} (hq : q₁ ≤ q₂)
    (h₁ : (hitIndices y C zOrd q₁).Nonempty) :
    firstHitIndex y C zOrd q₂ (h₁.mono (hitIndices_mono y C zOrd hq)) =
      firstHitIndex y C zOrd q₁ h₁ := by
  have h₂ := h₁.mono (hitIndices_mono y C zOrd hq); rw [firstHitIndex_def, firstHitIndex_def]
  have hle : (hitIndices y C zOrd q₂).min' h₂ ≤ (hitIndices y C zOrd q₁).min' h₁ :=
    Finset.min'_le _ _ (hitIndices_mono y C zOrd hq (Finset.min'_mem _ h₁))
  refine le_antisymm hle (Finset.min'_le _ _ ?_)
  have hm₁ := (mem_hitIndices_iff y C zOrd q₁ _).mp (Finset.min'_mem _ h₁)
  have hm₂ := (mem_hitIndices_iff y C zOrd q₂ _).mp (Finset.min'_mem _ h₂)
  exact (mem_hitIndices_iff y C zOrd q₁ _).mpr ⟨lt_of_le_of_lt (Fin.le_def.mp hle) hm₁.1, hm₂.2⟩

/-- Once a codeword is found by query `q₁`, continuing to `q₂ ≥ q₁` keeps `firstListedCodeword`. -/
theorem firstListedCodeword_eq_of_le {n : ℕ} (y : Fin n → ZMod 2) (C : Finset (Fin n → ZMod 2))
    (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) {q₁ q₂ : ℕ} (hq : q₁ ≤ q₂)
    (h₁ : (hitIndices y C zOrd q₁).Nonempty) :
    firstListedCodeword y C zOrd q₂ = firstListedCodeword y C zOrd q₁ := by
  have _ : (hitIndices y C zOrd q₂).Nonempty := h₁.mono (hitIndices_mono y C zOrd hq)
  rw [firstListedCodeword_def, firstListedCodeword_def]; split_ifs
  rw [firstHitIndex_eq_of_le y C zOrd hq h₁]

private def boundedStop (P : ℕ → Prop) [DecidablePred P] (qMax : ℕ) : ℕ :=
  if h : ((Finset.range (qMax + 1)).filter P).Nonempty then
    ((Finset.range (qMax + 1)).filter P).min' h else qMax

private lemma boundedStop_le_qMax (P : ℕ → Prop) [DecidablePred P] (qMax : ℕ) :
    boundedStop P qMax ≤ qMax := by
  unfold boundedStop; split_ifs with h
  · have := Finset.mem_range.mp (Finset.mem_of_mem_filter _ (Finset.min'_mem _ h)); omega
  · exact le_rfl

private lemma boundedStop_le_of_holds (P : ℕ → Prop) [DecidablePred P] {q qMax : ℕ}
    (hq : q ≤ qMax) (hP : P q) : boundedStop P qMax ≤ q := by
  have hm : q ∈ (Finset.range (qMax + 1)).filter P :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hP⟩
  unfold boundedStop; split_ifs with h
  · exact Finset.min'_le _ q hm
  · exact False.elim (h ⟨q, hm⟩)

private lemma boundedStop_spec_of_exists (P : ℕ → Prop) [DecidablePred P] {q qMax : ℕ}
    (hq : q ≤ qMax) (hP : P q) : P (boundedStop P qMax) := by
  have hm : q ∈ (Finset.range (qMax + 1)).filter P :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hP⟩
  unfold boundedStop; split_ifs with h
  · exact (Finset.mem_filter.mp (Finset.min'_mem _ h)).2
  · exact False.elim (h ⟨q, hm⟩)

private lemma boundedStop_spec_of_lt (P : ℕ → Prop) [DecidablePred P] {qMax : ℕ}
    (hlt : boundedStop P qMax < qMax) : P (boundedStop P qMax) := by
  unfold boundedStop at hlt ⊢; split_ifs at hlt ⊢ with h
  · exact (Finset.mem_filter.mp (Finset.min'_mem _ h)).2
  · omega

private lemma boundedStop_eq_qMax_of_forall_not (P : ℕ → Prop) [DecidablePred P] {qMax : ℕ}
    (hnot : ∀ q ≤ qMax, ¬ P q) : boundedStop P qMax = qMax := by
  unfold boundedStop; split_ifs with h
  · obtain ⟨q, hq⟩ := h; obtain ⟨hqr, hPq⟩ := Finset.mem_filter.mp hq
    exact False.elim (hnot q (by have := Finset.mem_range.mp hqr; omega) hPq)
  · rfl

private lemma boundedStop_mono_pred (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ q, Q q → P q) (qMax : ℕ) : boundedStop P qMax ≤ boundedStop Q qMax := by
  classical
  by_cases h : ∃ q ≤ qMax, Q q
  · obtain ⟨q, hq, hQq⟩ := h
    exact boundedStop_le_of_holds P (boundedStop_le_qMax Q qMax)
      (hPQ _ (boundedStop_spec_of_exists Q hq hQq))
  · push Not at h; rw [boundedStop_eq_qMax_of_forall_not Q h]; exact boundedStop_le_qMax P qMax

/-- First-hit stopping time
`q_{\mathrm{FH}} = \inf\{q ≤ q_{\max} : \mathcal{L}_q ≠ ∅\} ∧ q_{\max}`. -/
def firstHitStop {n : ℕ} (y : Fin n → ZMod 2) (C : Finset (Fin n → ZMod 2))
    (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) (qMax : ℕ) : ℕ :=
  boundedStop (fun q ↦ (codewordList y C zOrd q).Nonempty) qMax

/-- Definitional unfolding of `firstHitStop`. -/
lemma firstHitStop_def {n : ℕ} (y : Fin n → ZMod 2) (C : Finset (Fin n → ZMod 2))
    (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) (qMax : ℕ) :
    firstHitStop y C zOrd qMax =
      if h : ((Finset.range (qMax + 1)).filter
          (fun q ↦ (codewordList y C zOrd q).Nonempty)).Nonempty then
        ((Finset.range (qMax + 1)).filter (fun q ↦ (codewordList y C zOrd q).Nonempty)).min' h
      else qMax := by unfold firstHitStop boundedStop; rfl

/-- List-size stopping time `q_L = \inf\{q ≤ q_{\max} : |\mathcal{L}_q| ≥ L\} ∧ q_{\max}`. -/
def listSizeStop {n : ℕ} (y : Fin n → ZMod 2) (C : Finset (Fin n → ZMod 2))
    (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) (L qMax : ℕ) : ℕ :=
  boundedStop (fun q ↦ L ≤ (codewordList y C zOrd q).card) qMax

/-- Definitional unfolding of `listSizeStop`. -/
lemma listSizeStop_def {n : ℕ} (y : Fin n → ZMod 2) (C : Finset (Fin n → ZMod 2))
    (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) (L qMax : ℕ) :
    listSizeStop y C zOrd L qMax =
      if h : ((Finset.range (qMax + 1)).filter
          (fun q ↦ L ≤ (codewordList y C zOrd q).card)).Nonempty then
        ((Finset.range (qMax + 1)).filter (fun q ↦ L ≤ (codewordList y C zOrd q).card)).min' h
      else qMax := by unfold listSizeStop boundedStop; rfl

/-- Plug-in unqueried codebook-restricted denominator estimate `Uhat_q = p_q · T_q` at query `q`. -/
def estUnqueriedMassAt {n : ℕ} (y : Fin n → ZMod 2) (C : Finset (Fin n → ZMod 2))
    (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) (M : ℕ) (pi : (Fin n → ZMod 2) → ℝ) (q : ℕ) : ℝ :=
  estUnqueriedMass (occupancyProb n M (codewordList y C zOrd q).card q) (ambientTailMass zOrd q pi)

/-- Definitional unfolding of `estUnqueriedMassAt`. -/
lemma estUnqueriedMassAt_def {n : ℕ} (y : Fin n → ZMod 2) (C : Finset (Fin n → ZMod 2))
    (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) (M : ℕ) (pi : (Fin n → ZMod 2) → ℝ) (q : ℕ) :
    estUnqueriedMassAt y C zOrd M pi q = estUnqueriedMass
      (occupancyProb n M (codewordList y C zOrd q).card q) (ambientTailMass zOrd q pi) := by rfl

/-- Tail-calibrated stopping condition `|\mathcal{L}_q| > 0`, `S_q + \widehat{U}_q > 0`, and
`\widehat{U}_q / (S_q + \widehat{U}_q) ≤ η` at query count `q`. -/
def IsTailCalibratedStopAt {n : ℕ} (y : Fin n → ZMod 2) (C : Finset (Fin n → ZMod 2))
    (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) (M : ℕ) (pi : (Fin n → ZMod 2) → ℝ)
    (η : ℝ) (q : ℕ) : Prop :=
  0 < (codewordList y C zOrd q).card ∧
    0 < queriedCodebookMass y C zOrd q pi + estUnqueriedMassAt y C zOrd M pi q ∧
    estMissingListProb (queriedCodebookMass y C zOrd q pi)
      (estUnqueriedMassAt y C zOrd M pi q) ≤ η

/-- Classical decidability of `IsTailCalibratedStopAt` for bounded stopping-time selection. -/
local instance instDecidablePredIsTailCalibratedStopAt {n : ℕ} (y : Fin n → ZMod 2)
    (C : Finset (Fin n → ZMod 2)) (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) (M : ℕ)
    (pi : (Fin n → ZMod 2) → ℝ) (η : ℝ) : DecidablePred (IsTailCalibratedStopAt y C zOrd M pi η) :=
  fun q ↦ inferInstanceAs (Decidable (0 < (codewordList y C zOrd q).card ∧
    0 < queriedCodebookMass y C zOrd q pi + estUnqueriedMassAt y C zOrd M pi q ∧
    estMissingListProb (queriedCodebookMass y C zOrd q pi)
      (estUnqueriedMassAt y C zOrd M pi q) ≤ η))

/-- Definitional unfolding of `IsTailCalibratedStopAt`. -/
lemma isTailCalibratedStopAt_def {n : ℕ} (y : Fin n → ZMod 2) (C : Finset (Fin n → ZMod 2))
    (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) (M : ℕ) (pi : (Fin n → ZMod 2) → ℝ) (η : ℝ) (q : ℕ) :
    IsTailCalibratedStopAt y C zOrd M pi η q = (0 < (codewordList y C zOrd q).card ∧
      0 < queriedCodebookMass y C zOrd q pi + estUnqueriedMassAt y C zOrd M pi q ∧
      estMissingListProb (queriedCodebookMass y C zOrd q pi)
        (estUnqueriedMassAt y C zOrd M pi q) ≤ η) := by rfl

@[simp] theorem isTailCalibratedStopAt_iff {n : ℕ} {y : Fin n → ZMod 2}
    {C : Finset (Fin n → ZMod 2)} {zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)} {M : ℕ}
    {pi : (Fin n → ZMod 2) → ℝ} {η : ℝ} {q : ℕ} :
    IsTailCalibratedStopAt y C zOrd M pi η q ↔ 0 < (codewordList y C zOrd q).card ∧
      0 < queriedCodebookMass y C zOrd q pi + estUnqueriedMassAt y C zOrd M pi q ∧
      estMissingListProb (queriedCodebookMass y C zOrd q pi)
        (estUnqueriedMassAt y C zOrd M pi q) ≤ η := by rfl

lemma not_isTailCalibratedStopAt_zero {n : ℕ} (y : Fin n → ZMod 2)
    (C : Finset (Fin n → ZMod 2)) (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2))
    (M : ℕ) (pi : (Fin n → ZMod 2) → ℝ) (η : ℝ) :
    ¬ IsTailCalibratedStopAt y C zOrd M pi η 0 := by simp [isTailCalibratedStopAt_iff]

/-- Tail-calibrated stopping time `q_η = \inf\{q ≤ q_{\max} : |\mathcal{L}_q| > 0,
S_q + \widehat{U}_q > 0, \widehat{U}_q / (S_q + \widehat{U}_q) ≤ η\} ∧ q_{\max}`. -/
def tailCalibratedStop {n : ℕ} (y : Fin n → ZMod 2) (C : Finset (Fin n → ZMod 2))
    (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) (M : ℕ) (pi : (Fin n → ZMod 2) → ℝ)
    (η : ℝ) (qMax : ℕ) : ℕ :=
  boundedStop (IsTailCalibratedStopAt y C zOrd M pi η) qMax

/-- Definitional unfolding of `tailCalibratedStop`. -/
lemma tailCalibratedStop_def {n : ℕ} (y : Fin n → ZMod 2) (C : Finset (Fin n → ZMod 2))
    (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) (M : ℕ) (pi : (Fin n → ZMod 2) → ℝ) (η : ℝ) (qMax : ℕ) :
    tailCalibratedStop y C zOrd M pi η qMax =
      if h : ((Finset.range (qMax + 1)).filter
          (IsTailCalibratedStopAt y C zOrd M pi η)).Nonempty then
        ((Finset.range (qMax + 1)).filter (IsTailCalibratedStopAt y C zOrd M pi η)).min' h
      else qMax := by unfold tailCalibratedStop boundedStop; rfl

/-- The first-hit stopping index never exceeds the query limit `qMax`. -/
theorem firstHitStop_le_qMax {n : ℕ} (y : Fin n → ZMod 2) (C : Finset (Fin n → ZMod 2))
    (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) (qMax : ℕ) :
    firstHitStop y C zOrd qMax ≤ qMax := by unfold firstHitStop; exact boundedStop_le_qMax _ qMax

/-- The list-size stopping index never exceeds the query limit `qMax`. -/
theorem listSizeStop_le_qMax {n : ℕ} (y : Fin n → ZMod 2) (C : Finset (Fin n → ZMod 2))
    (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) (L qMax : ℕ) :
    listSizeStop y C zOrd L qMax ≤ qMax := by unfold listSizeStop; exact boundedStop_le_qMax _ qMax

/-- The tail-calibrated stopping index never exceeds the query limit `qMax`. -/
theorem tailCalibratedStop_le_qMax {n : ℕ} (y : Fin n → ZMod 2) (C : Finset (Fin n → ZMod 2))
    (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) (M : ℕ) (pi : (Fin n → ZMod 2) → ℝ) (η : ℝ) (qMax : ℕ) :
    tailCalibratedStop y C zOrd M pi η qMax ≤ qMax := by
  unfold tailCalibratedStop; exact boundedStop_le_qMax _ qMax

/-- Because tail-calibrated stopping requires `|\mathcal{L}_q| > 0`, `q_{\mathrm{FH}} ≤ q_η`. -/
theorem firstHitStop_le_tailCalibratedStop {n : ℕ} (y : Fin n → ZMod 2)
    (C : Finset (Fin n → ZMod 2)) (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2))
    (M : ℕ) (pi : (Fin n → ZMod 2) → ℝ) (η : ℝ) (qMax : ℕ) :
    firstHitStop y C zOrd qMax ≤ tailCalibratedStop y C zOrd M pi η qMax := by
  unfold firstHitStop tailCalibratedStop
  exact boundedStop_mono_pred _ _ (fun _ hq ↦ Finset.card_pos.mp hq.1) qMax

/-- Nonemptiness of the found-codeword list at `firstHitStop` coincides with nonemptiness at
`qMax`. -/
theorem codewordList_nonempty_firstHitStop_iff {n : ℕ} (y : Fin n → ZMod 2)
    (C : Finset (Fin n → ZMod 2)) (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) (qMax : ℕ) :
    (codewordList y C zOrd (firstHitStop y C zOrd qMax)).Nonempty ↔
      (codewordList y C zOrd qMax).Nonempty :=
  ⟨fun h ↦ h.mono (codewordList_mono y C zOrd (firstHitStop_le_qMax y C zOrd qMax)),
    fun h ↦ by
      unfold firstHitStop
      exact boundedStop_spec_of_exists (fun q ↦ (codewordList y C zOrd q).Nonempty) le_rfl h⟩

/-- Nonemptiness of the found-codeword list coincides under `tailCalibratedStop` and
`firstHitStop`. -/
theorem codewordList_nonempty_tailCalibratedStop_iff {n : ℕ} (y : Fin n → ZMod 2)
    (C : Finset (Fin n → ZMod 2)) (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2))
    (M : ℕ) (pi : (Fin n → ZMod 2) → ℝ) (η : ℝ) (qMax : ℕ) :
    (codewordList y C zOrd (tailCalibratedStop y C zOrd M pi η qMax)).Nonempty ↔
      (codewordList y C zOrd (firstHitStop y C zOrd qMax)).Nonempty :=
  ⟨fun h ↦ (codewordList_nonempty_firstHitStop_iff y C zOrd qMax).mpr
      (h.mono (codewordList_mono y C zOrd (tailCalibratedStop_le_qMax y C zOrd M pi η qMax))),
    fun h ↦ h.mono (codewordList_mono y C zOrd
      (firstHitStop_le_tailCalibratedStop y C zOrd M pi η qMax))⟩

/-- Nonemptiness of the found-codeword list at `tailCalibratedStop` coincides with nonemptiness at
`qMax`. -/
theorem codewordList_nonempty_tailCalibratedStop_iff_qMax {n : ℕ} (y : Fin n → ZMod 2)
    (C : Finset (Fin n → ZMod 2)) (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2))
    (M : ℕ) (pi : (Fin n → ZMod 2) → ℝ) (η : ℝ) (qMax : ℕ) :
    (codewordList y C zOrd (tailCalibratedStop y C zOrd M pi η qMax)).Nonempty ↔
      (codewordList y C zOrd qMax).Nonempty :=
  (codewordList_nonempty_tailCalibratedStop_iff y C zOrd M pi η qMax).trans
    (codewordList_nonempty_firstHitStop_iff y C zOrd qMax)

/-- Hard-decision invariance: the extra queries performed after the first hit by
`tailCalibratedStop` never alter `firstListedCodeword`. -/
theorem firstListedCodeword_tailCalibratedStop {n : ℕ} (y : Fin n → ZMod 2)
    (C : Finset (Fin n → ZMod 2)) (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2))
    (M : ℕ) (pi : (Fin n → ZMod 2) → ℝ) (η : ℝ) (qMax : ℕ) :
    firstListedCodeword y C zOrd (tailCalibratedStop y C zOrd M pi η qMax) =
      firstListedCodeword y C zOrd (firstHitStop y C zOrd qMax) := by
  by_cases h : (hitIndices y C zOrd (firstHitStop y C zOrd qMax)).Nonempty
  · exact firstListedCodeword_eq_of_le y C zOrd
      (firstHitStop_le_tailCalibratedStop y C zOrd M pi η qMax) h
  · have he₁ : codewordList y C zOrd (firstHitStop y C zOrd qMax) = ∅ := by
      rwa [← Finset.not_nonempty_iff_eq_empty, codewordList_nonempty_iff_hitIndices]
    have he₂ : codewordList y C zOrd (tailCalibratedStop y C zOrd M pi η qMax) = ∅ := by
      rw [← Finset.not_nonempty_iff_eq_empty, codewordList_nonempty_tailCalibratedStop_iff,
        Finset.not_nonempty_iff_eq_empty]; exact he₁
    rw [(firstListedCodeword_eq_none_iff y C zOrd _).mpr he₂,
      (firstListedCodeword_eq_none_iff y C zOrd _).mpr he₁]

/-- Whenever `tailCalibratedStop` stops strictly before `qMax`, the stopping tolerance guarantee
holds at `q_η = tailCalibratedStop y C zOrd M pi η qMax`. -/
theorem isTailCalibratedStopAt_of_lt_qMax {n : ℕ} {y : Fin n → ZMod 2}
    {C : Finset (Fin n → ZMod 2)} {zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)}
    {M : ℕ} {pi : (Fin n → ZMod 2) → ℝ} {η : ℝ} {qMax : ℕ}
    (hlt : tailCalibratedStop y C zOrd M pi η qMax < qMax) :
    (codewordList y C zOrd (tailCalibratedStop y C zOrd M pi η qMax)).Nonempty ∧
      0 < queriedCodebookMass y C zOrd (tailCalibratedStop y C zOrd M pi η qMax) pi +
        estUnqueriedMassAt y C zOrd M pi (tailCalibratedStop y C zOrd M pi η qMax) ∧
      estMissingListProb (queriedCodebookMass y C zOrd (tailCalibratedStop y C zOrd M pi η qMax) pi)
        (estUnqueriedMassAt y C zOrd M pi (tailCalibratedStop y C zOrd M pi η qMax)) ≤ η := by
  have hspec : IsTailCalibratedStopAt y C zOrd M pi η
      (tailCalibratedStop y C zOrd M pi η qMax) := by
    unfold tailCalibratedStop at hlt ⊢; exact boundedStop_spec_of_lt _ hlt
  exact ⟨Finset.card_pos.mp hspec.1, hspec.2.1, hspec.2.2⟩

/-- If some `q ≤ qMax` satisfies `IsTailCalibratedStopAt`, then `tailCalibratedStop` achieves it. -/
theorem isTailCalibratedStopAt_of_exists {n : ℕ} {y : Fin n → ZMod 2}
    {C : Finset (Fin n → ZMod 2)} {zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)}
    {M : ℕ} {pi : (Fin n → ZMod 2) → ℝ} {η : ℝ} {q qMax : ℕ}
    (hq : q ≤ qMax) (hstop : IsTailCalibratedStopAt y C zOrd M pi η q) :
    IsTailCalibratedStopAt y C zOrd M pi η (tailCalibratedStop y C zOrd M pi η qMax) := by
  unfold tailCalibratedStop; exact boundedStop_spec_of_exists _ hq hstop

private lemma one_le_tailCalibratedStop {n : ℕ} (y : Fin n → ZMod 2)
    (C : Finset (Fin n → ZMod 2)) (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2))
    (M : ℕ) (pi : (Fin n → ZMod 2) → ℝ) (η : ℝ) {qMax : ℕ} (hqMax : 1 ≤ qMax) :
    1 ≤ tailCalibratedStop y C zOrd M pi η qMax := by
  by_contra hlt; have hzero : tailCalibratedStop y C zOrd M pi η qMax = 0 := by omega
  have hspec := (isTailCalibratedStopAt_of_lt_qMax (qMax := qMax) (y := y) (C := C)
    (zOrd := zOrd) (M := M) (pi := pi) (η := η) (by omega)).1
  rw [hzero] at hspec; simp at hspec

/-- Accumulated query-loop transcript maintained across membership queries in the tail-calibrated
SOGRAND procedure. -/
@[ext]
structure TailCalibratedTranscript (n : ℕ) where
  /-- Accumulated listed codebook-restricted posterior mass `S`. -/
  listedMass : ℝ
  /-- Accumulated queried ambient full-space posterior mass `B^{\mathrm{amb}}`. -/
  queriedAmbientMass : ℝ
  /-- Plug-in estimate `\widehat{U}` of the unqueried codebook-restricted denominator. -/
  estUnqueried : ℝ
  /-- Ordered list `\mathcal{L}` of codewords discovered so far. -/
  listedCodewords : List (Fin n → ZMod 2)
  /-- Transcript `\mathcal{Q}` of queried triples `(z^{(q)}, c^{(q)}, w_q)`. -/
  queryLog : List ((Fin n → ZMod 2) × (Fin n → ZMod 2) × ℝ)
  /-- Number of queries `q_⋆` executed up to the stopping point. -/
  stopQuery : ℕ

/-- Initial transcript before query `q = 1` in the tail-calibrated SOGRAND procedure. -/
def initTailCalibratedTranscript (n : ℕ) : TailCalibratedTranscript n :=
  { listedMass := 0, queriedAmbientMass := 0, estUnqueried := 0,
    listedCodewords := [], queryLog := [], stopQuery := 0 }

/-- Definitional unfolding of `initTailCalibratedTranscript`. -/
lemma initTailCalibratedTranscript_def (n : ℕ) : initTailCalibratedTranscript n =
    { listedMass := 0, queriedAmbientMass := 0, estUnqueried := 0,
      listedCodewords := [], queryLog := [], stopQuery := 0 } := by rfl

/-- Single-query update at 1-indexed query step `q` (`1 ≤ q ≤ qMax < 2^n`). -/
def tailCalibratedLoopStep {n : ℕ} (y : Fin n → ZMod 2) (C : Finset (Fin n → ZMod 2))
    (E : (Fin n → ZMod 2) → ℝ) (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2))
    (M q : ℕ) (st : TailCalibratedTranscript n) : TailCalibratedTranscript n :=
  if hq : q - 1 < 2 ^ n then
    let z := zOrd ⟨q - 1, hq⟩; let w := Real.exp (-E z) / energyPartition E
    let B_amb' := st.queriedAmbientMass + w; let c := noiseEffect y z
    let L_list' := if c ∈ C then st.listedCodewords ++ [c] else st.listedCodewords
    let S' := if c ∈ C then st.listedMass + w else st.listedMass
    let Uhat' := (((M : ℝ) - (L_list'.length : ℝ)) / ((2 ^ n : ℝ) - (q : ℝ))) * (1 - B_amb')
    { listedMass := S', queriedAmbientMass := B_amb', estUnqueried := Uhat',
      listedCodewords := L_list', queryLog := st.queryLog ++ [(z, c, w)], stopQuery := q } else st

/-- Definitional unfolding of `tailCalibratedLoopStep`. -/
lemma tailCalibratedLoopStep_def {n : ℕ} (y : Fin n → ZMod 2) (C : Finset (Fin n → ZMod 2))
    (E : (Fin n → ZMod 2) → ℝ) (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2))
    (M q : ℕ) (st : TailCalibratedTranscript n) :
    tailCalibratedLoopStep y C E zOrd M q st = if hq : q - 1 < 2 ^ n then
      let z := zOrd ⟨q - 1, hq⟩; let w := Real.exp (-E z) / energyPartition E
      let B_amb' := st.queriedAmbientMass + w; let c := noiseEffect y z
      let L_list' := if c ∈ C then st.listedCodewords ++ [c] else st.listedCodewords
      let S' := if c ∈ C then st.listedMass + w else st.listedMass
      let Uhat' := (((M : ℝ) - (L_list'.length : ℝ)) / ((2 ^ n : ℝ) - (q : ℝ))) * (1 - B_amb')
      { listedMass := S', queriedAmbientMass := B_amb', estUnqueried := Uhat',
        listedCodewords := L_list', queryLog := st.queryLog ++ [(z, c, w)],
        stopQuery := q } else st := by rfl

/-- Break condition `|\mathcal{L}| > 0`, `S + \widehat{U} > 0`, and
`\widehat{U} / (S + \widehat{U}) ≤ η` of the iterative query loop. -/
def tailCalibratedBreak (η : ℝ) {n : ℕ} (st : TailCalibratedTranscript n) : Prop :=
  0 < st.listedCodewords.length ∧ 0 < st.listedMass + st.estUnqueried ∧
    st.estUnqueried / (st.listedMass + st.estUnqueried) ≤ η

/-- Classical decidability of the query-loop break predicate `tailCalibratedBreak`. -/
local instance instDecidableTailCalibratedBreak (η : ℝ) {n : ℕ} (st : TailCalibratedTranscript n) :
    Decidable (tailCalibratedBreak η st) := inferInstanceAs (Decidable
  (0 < st.listedCodewords.length ∧ 0 < st.listedMass + st.estUnqueried ∧
    st.estUnqueried / (st.listedMass + st.estUnqueried) ≤ η))

/-- Definitional unfolding of `tailCalibratedBreak`. -/
lemma tailCalibratedBreak_def (η : ℝ) {n : ℕ} (st : TailCalibratedTranscript n) :
    tailCalibratedBreak η st =
      (0 < st.listedCodewords.length ∧ 0 < st.listedMass + st.estUnqueried ∧
        st.estUnqueried / (st.listedMass + st.estUnqueried) ≤ η) := by rfl

@[simp] theorem tailCalibratedBreak_iff {η : ℝ} {n : ℕ} {st : TailCalibratedTranscript n} :
    tailCalibratedBreak η st ↔
      0 < st.listedCodewords.length ∧ 0 < st.listedMass + st.estUnqueried ∧
        st.estUnqueried / (st.listedMass + st.estUnqueried) ≤ η := by rfl

/-- Tail-recursive execution of `rem` remaining iterations starting from 1-indexed query `q`. -/
def runTailCalibratedLoopAux {n : ℕ} (y : Fin n → ZMod 2) (C : Finset (Fin n → ZMod 2))
    (E : (Fin n → ZMod 2) → ℝ) (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) (M : ℕ) (η : ℝ) :
    ℕ → ℕ → TailCalibratedTranscript n → TailCalibratedTranscript n
  | _, 0, st => st
  | q, rem + 1, st =>
      let st' := tailCalibratedLoopStep y C E zOrd M q st
      if tailCalibratedBreak η st' then st'
      else runTailCalibratedLoopAux y C E zOrd M η (q + 1) rem st'

@[simp] lemma runTailCalibratedLoopAux_zero {n : ℕ} (y : Fin n → ZMod 2)
    (C : Finset (Fin n → ZMod 2)) (E : (Fin n → ZMod 2) → ℝ)
    (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) (M : ℕ) (η : ℝ) (q : ℕ)
    (st : TailCalibratedTranscript n) :
    runTailCalibratedLoopAux y C E zOrd M η q 0 st = st := by rfl

@[simp] lemma runTailCalibratedLoopAux_succ {n : ℕ} (y : Fin n → ZMod 2)
    (C : Finset (Fin n → ZMod 2)) (E : (Fin n → ZMod 2) → ℝ)
    (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) (M : ℕ) (η : ℝ) (q rem : ℕ)
    (st : TailCalibratedTranscript n) :
    runTailCalibratedLoopAux y C E zOrd M η q (rem + 1) st =
      let st' := tailCalibratedLoopStep y C E zOrd M q st
      if tailCalibratedBreak η st' then st'
      else runTailCalibratedLoopAux y C E zOrd M η (q + 1) rem st' := by rfl

/-- Full iterative execution of the tail-calibrated SOGRAND query loop for `q = 1, ..., qMax`. -/
def runTailCalibratedAlg {n : ℕ} (y : Fin n → ZMod 2) (C : Finset (Fin n → ZMod 2))
    (E : (Fin n → ZMod 2) → ℝ) (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2))
    (M : ℕ) (η : ℝ) (qMax : ℕ) : TailCalibratedTranscript n :=
  runTailCalibratedLoopAux y C E zOrd M η 1 qMax (initTailCalibratedTranscript n)

/-- Definitional unfolding of `runTailCalibratedAlg`. -/
lemma runTailCalibratedAlg_def {n : ℕ} (y : Fin n → ZMod 2) (C : Finset (Fin n → ZMod 2))
    (E : (Fin n → ZMod 2) → ℝ) (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2))
    (M : ℕ) (η : ℝ) (qMax : ℕ) : runTailCalibratedAlg y C E zOrd M η qMax =
      runTailCalibratedLoopAux y C E zOrd M η 1 qMax (initTailCalibratedTranscript n) := by rfl

private def LoopStateMatches {n : ℕ} (y : Fin n → ZMod 2) (C : Finset (Fin n → ZMod 2))
    (E : (Fin n → ZMod 2) → ℝ) (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2))
    (M q : ℕ) (st : TailCalibratedTranscript n) : Prop :=
  st.stopQuery = q ∧ st.listedMass = queriedCodebookMass y C zOrd q (gibbsPosterior E) ∧
    st.queriedAmbientMass = ∑ j ∈ Finset.univ.filter (fun j : Fin (2 ^ n) ↦ j.1 < q),
      gibbsPosterior E (zOrd j) ∧
    st.listedCodewords.Nodup ∧ st.listedCodewords.toFinset = codewordList y C zOrd q ∧
    (∀ (i : Fin n) (a : ZMod 2),
      (st.queryLog.map (fun t ↦ if t.2.1 i = a then t.2.2 else 0)).sum =
        ∑ j ∈ Finset.univ.filter (fun j : Fin (2 ^ n) ↦ j.1 < q),
          if noiseEffect y (zOrd j) i = a then gibbsPosterior E (zOrd j) else 0) ∧
    (1 ≤ q → st.estUnqueried = estUnqueriedMassAt y C zOrd M (gibbsPosterior E) q)

private lemma filter_lt_succ_eq_insert {N q : ℕ} (hq : q < N) :
    Finset.univ.filter (fun j : Fin N ↦ j.1 < q + 1) =
      insert ⟨q, hq⟩ (Finset.univ.filter (fun j : Fin N ↦ j.1 < q)) := by
  ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
  omega

private lemma hitIndices_succ_eq {n : ℕ} (y : Fin n → ZMod 2) (C : Finset (Fin n → ZMod 2))
    (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) {q : ℕ} (hq : q < 2 ^ n) :
    hitIndices y C zOrd (q + 1) =
      if noiseEffect y (zOrd ⟨q, hq⟩) ∈ C then insert ⟨q, hq⟩ (hitIndices y C zOrd q)
      else hitIndices y C zOrd q := by
  ext j; split_ifs with hc
  · simp only [mem_hitIndices_iff, Finset.mem_insert]
    exact ⟨fun ⟨hjq, hjC⟩ ↦ (Nat.lt_succ_iff_lt_or_eq.mp hjq).elim (fun h ↦ Or.inr ⟨h, hjC⟩)
        (fun heq ↦ Or.inl (Fin.ext heq)),
      fun h ↦ h.elim (fun heq ↦ heq ▸ ⟨Nat.lt_succ_self _, hc⟩)
        (fun ⟨hlt, hjC⟩ ↦ ⟨Nat.lt_succ_of_lt hlt, hjC⟩)⟩
  · simp only [mem_hitIndices_iff]
    refine ⟨fun ⟨hjq, hjC⟩ ↦ ⟨?_, hjC⟩, fun ⟨hlt, hjC⟩ ↦ ⟨Nat.lt_succ_of_lt hlt, hjC⟩⟩
    exact (Nat.lt_succ_iff_lt_or_eq.mp hjq).elim id
      (fun heq ↦ False.elim (hc ((Fin.ext heq : j = ⟨q, hq⟩) ▸ hjC)))

private lemma loopStateMatches_step {n : ℕ} (y : Fin n → ZMod 2) (C : Finset (Fin n → ZMod 2))
    (E : (Fin n → ZMod 2) → ℝ) (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) (M q : ℕ)
    {st : TailCalibratedTranscript n} (hq : q < 2 ^ n) (hst : LoopStateMatches y C E zOrd M q st) :
    LoopStateMatches y C E zOrd M (q + 1) (tailCalibratedLoopStep y C E zOrd M (q + 1) st) := by
  obtain ⟨_, hS, hB, hnodup, hLset, hQ, _⟩ := hst
  rw [tailCalibratedLoopStep_def]; split_ifs with hq'
  · simp only [Nat.add_sub_cancel]
    set cq := noiseEffect y (zOrd ⟨q, hq⟩)
    set wq := Real.exp (-E (zOrd ⟨q, hq⟩)) / energyPartition E
    have hw : wq = gibbsPosterior E (zOrd ⟨q, hq⟩) := (gibbsPosterior_def _ _).symm
    have hnf : (⟨q, hq⟩ : Fin (2 ^ n)) ∉ Finset.univ.filter (fun j : Fin (2 ^ n) ↦ j.1 < q) := by
      simp
    have hB' : st.queriedAmbientMass + wq =
        ∑ j ∈ Finset.univ.filter (fun j : Fin (2 ^ n) ↦ j.1 < q + 1),
          gibbsPosterior E (zOrd j) := by
      rw [hw, hB, filter_lt_succ_eq_insert hq, Finset.sum_insert hnf, add_comm]
    have hnh : (⟨q, hq⟩ : Fin (2 ^ n)) ∉ hitIndices y C zOrd q := by simp [mem_hitIndices_iff]
    have hnc : cq ∉ codewordList y C zOrd q := by simp [cq, mem_codewordList_iff]
    have hS' : (if cq ∈ C then st.listedMass + wq else st.listedMass) =
        queriedCodebookMass y C zOrd (q + 1) (gibbsPosterior E) := by
      rw [hw, hS, queriedCodebookMass_def, queriedCodebookMass_def, hitIndices_succ_eq y C zOrd hq]
      split_ifs with hc; · rw [Finset.sum_insert hnh, add_comm]
      · rfl
    have hnodup' : (if cq ∈ C then st.listedCodewords ++ [cq] else st.listedCodewords).Nodup := by
      split_ifs with hc
      · rw [List.nodup_append]; refine ⟨hnodup, List.nodup_singleton _, fun x hx y' hy' hxy ↦ ?_⟩
        rw [List.mem_singleton] at hy'; subst hy'; subst hxy
        exact hnc (hLset ▸ List.mem_toFinset.mpr hx)
      · exact hnodup
    have hLset' : (if cq ∈ C then st.listedCodewords ++ [cq] else st.listedCodewords).toFinset =
        codewordList y C zOrd (q + 1) := by
      rw [codewordList_def, hitIndices_succ_eq y C zOrd hq]; split_ifs with hc
      · rw [List.toFinset_append, hLset, codewordList_def, Finset.image_insert]
        ext a; simp only [Finset.mem_union, List.mem_toFinset, List.mem_singleton,
          Finset.mem_insert, cq, or_comm]
      · rw [hLset, codewordList_def]
    have hQ' : ∀ (i : Fin n) (a : ZMod 2),
        ((st.queryLog ++ [(zOrd ⟨q, hq⟩, cq, wq)]).map
          (fun t ↦ if t.2.1 i = a then t.2.2 else 0)).sum =
          ∑ j ∈ Finset.univ.filter (fun j : Fin (2 ^ n) ↦ j.1 < q + 1),
            if noiseEffect y (zOrd j) i = a then gibbsPosterior E (zOrd j) else 0 := fun i a ↦ by
      simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, hQ i a, hw, filter_lt_succ_eq_insert hq, Finset.sum_insert hnf, cq]
      ring
    have hT : 1 - (st.queriedAmbientMass + wq) =
        ambientTailMass zOrd (q + 1) (gibbsPosterior E) := by
      rw [hB', ambientTailMass_eq_one_sub zOrd (q + 1) (sum_gibbsPosterior_eq_one E)]
    have hcard : (if cq ∈ C then st.listedCodewords ++ [cq] else st.listedCodewords).length =
        (codewordList y C zOrd (q + 1)).card := by
      rw [← hLset', List.toFinset_card_of_nodup hnodup']
    refine ⟨rfl, hS', hB', hnodup', hLset', hQ', fun _ ↦ ?_⟩
    dsimp only; rw [hT, hcard, estUnqueriedMassAt_def, estUnqueriedMass_def, occupancyProb_def]
  · exact absurd (by simpa using hq : q + 1 - 1 < 2 ^ n) hq'

private lemma runTailCalibratedLoopAux_invariant {n : ℕ} (y : Fin n → ZMod 2)
    (C : Finset (Fin n → ZMod 2)) (E : (Fin n → ZMod 2) → ℝ)
    (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) (M : ℕ) (η : ℝ) :
    ∀ (rem q : ℕ) (st : TailCalibratedTranscript n), q - 1 + rem ≤ 2 ^ n →
      (∀ r < q, ¬ IsTailCalibratedStopAt y C zOrd M (gibbsPosterior E) η r) →
      LoopStateMatches y C E zOrd M (q - 1) st → 1 ≤ q →
      let out := runTailCalibratedLoopAux y C E zOrd M η q rem st
      LoopStateMatches y C E zOrd M out.stopQuery out ∧
        (1 ≤ rem → out.stopQuery = tailCalibratedStop y C zOrd M (gibbsPosterior E) η (q + rem - 1))
  | 0, _, st, _, _, hst, _ => ⟨hst.1.symm ▸ hst, fun h ↦ by omega⟩
  | rem + 1, q, st, hbound, hprev, hst, hq1 => by
      have hstep0 := loopStateMatches_step y C E zOrd M (q - 1) (by omega) hst
      rw [show q - 1 + 1 = q by omega] at hstep0
      have hqstar_step : (tailCalibratedLoopStep y C E zOrd M q st).stopQuery = q := hstep0.1
      have hbrk_iff : tailCalibratedBreak η (tailCalibratedLoopStep y C E zOrd M q st) ↔
          IsTailCalibratedStopAt y C zOrd M (gibbsPosterior E) η q := by
        obtain ⟨_, hS, _, hnodup, hLset, _, hU⟩ := hstep0
        have hlen : (tailCalibratedLoopStep y C E zOrd M q st).listedCodewords.length =
            (codewordList y C zOrd q).card := by
          rw [← hLset, List.toFinset_card_of_nodup hnodup]
        rw [tailCalibratedBreak_iff, isTailCalibratedStopAt_iff, hlen, hS, hU hq1,
          estMissingListProb_def]
      dsimp only [runTailCalibratedLoopAux]; split_ifs with hbrk
      · refine ⟨hqstar_step.symm ▸ hstep0, fun _ ↦ ?_⟩
        rw [hqstar_step]; unfold tailCalibratedStop
        refine le_antisymm ?_ (boundedStop_le_of_holds _ (by omega) (hbrk_iff.mp hbrk))
        by_contra hgt
        have hlt : boundedStop (IsTailCalibratedStopAt y C zOrd M (gibbsPosterior E) η)
            (q + (rem + 1) - 1) < q := by omega
        have hlt_max : boundedStop (IsTailCalibratedStopAt y C zOrd M (gibbsPosterior E) η)
            (q + (rem + 1) - 1) < q + (rem + 1) - 1 := by omega
        exact hprev _ hlt (boundedStop_spec_of_lt _ hlt_max)
      · have hprev' : ∀ r < q + 1, ¬ IsTailCalibratedStopAt y C zOrd M (gibbsPosterior E) η r :=
          fun r hr ↦ (Nat.lt_succ_iff_lt_or_eq.mp hr).elim (hprev r)
            (fun heq ↦ heq ▸ fun h ↦ hbrk (hbrk_iff.mpr h))
        cases rem with
        | zero =>
            dsimp only [runTailCalibratedLoopAux]; refine ⟨hqstar_step.symm ▸ hstep0, fun _ ↦ ?_⟩
            rw [show q + 1 - 1 = q by omega, hqstar_step]; unfold tailCalibratedStop
            exact (boundedStop_eq_qMax_of_forall_not _ (fun r hr ↦ hprev' r (by omega))).symm
        | succ rem' =>
            have ih := runTailCalibratedLoopAux_invariant y C E zOrd M η (rem' + 1) (q + 1)
              (tailCalibratedLoopStep y C E zOrd M q st) (by omega) hprev'
              (by simpa using hstep0) (by omega)
            refine ⟨ih.1, fun _ ↦ ?_⟩
            rw [← show (q + 1) + (rem' + 1) - 1 = q + (rem' + 1 + 1) - 1 by omega]
            exact ih.2 (by omega)

/-! ### Bitwise posterior tail masses and forward-backward smoothing -/

private lemma zmod2_eq_zero_or_one (b : ZMod 2) : b = 0 ∨ b = 1 := by revert b; decide

private lemma zmod2_ite_zero_add_one {α : Type*} [AddCommMonoid α] (b : ZMod 2) (v : α) :
    (if b = 0 then v else 0) + (if b = 1 then v else 0) = v := by
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  rcases zmod2_eq_zero_or_one b with rfl | rfl <;> simp [h01, h01.symm]

/-- Unqueried ambient tail mass `T_{q,i}(a) = ∑_{z ∉ A_q} 1{y_i ⊕ z_i = a} π_{r^n}(z)`. -/
def tailBitMass {n : ℕ} (y : Fin n → ZMod 2) (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2))
    (q : ℕ) (pi : (Fin n → ZMod 2) → ℝ) (i : Fin n) (a : ZMod 2) : ℝ :=
  ∑ z ∈ Finset.univ \ queriedSet zOrd q, if noiseEffect y z i = a then pi z else 0

/-- Definitional unfolding of `tailBitMass`. -/
lemma tailBitMass_def {n : ℕ} (y : Fin n → ZMod 2) (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2))
    (q : ℕ) (pi : (Fin n → ZMod 2) → ℝ) (i : Fin n) (a : ZMod 2) :
    tailBitMass y zOrd q pi i a =
      ∑ z ∈ Finset.univ \ queriedSet zOrd q, if noiseEffect y z i = a then pi z else 0 := by rfl

/-- Partition of the ambient tail mass across bit values `0` and `1`:
`T_{q,i}(0) + T_{q,i}(1) = T_q`. -/
theorem tailBitMass_zero_add_one {n : ℕ} (y : Fin n → ZMod 2)
    (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) (q : ℕ) (pi : (Fin n → ZMod 2) → ℝ) (i : Fin n) :
    tailBitMass y zOrd q pi i 0 + tailBitMass y zOrd q pi i 1 = ambientTailMass zOrd q pi := by
  rw [tailBitMass_def, tailBitMass_def, ambientTailMass_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun z _ ↦ zmod2_ite_zero_add_one (noiseEffect y z i) (pi z)

/-- Tail-conditioned bit marginal `μ_{q,i}(a) = T_{q,i}(a) / T_q`. -/
def tailBitMarginal {n : ℕ} (y : Fin n → ZMod 2) (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2))
    (q : ℕ) (pi : (Fin n → ZMod 2) → ℝ) (i : Fin n) (a : ZMod 2) : ℝ :=
  tailBitMass y zOrd q pi i a / ambientTailMass zOrd q pi

/-- Definitional unfolding of `tailBitMarginal`. -/
lemma tailBitMarginal_def {n : ℕ} (y : Fin n → ZMod 2) (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2))
    (q : ℕ) (pi : (Fin n → ZMod 2) → ℝ) (i : Fin n) (a : ZMod 2) :
    tailBitMarginal y zOrd q pi i a =
      tailBitMass y zOrd q pi i a / ambientTailMass zOrd q pi := by rfl

/-- Normalization `μ_{q,i}(0) + μ_{q,i}(1) = 1` whenever `T_q ≠ 0`. -/
theorem tailBitMarginal_zero_add_one {n : ℕ} (y : Fin n → ZMod 2)
    (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) (q : ℕ) {pi : (Fin n → ZMod 2) → ℝ}
    (hT : ambientTailMass zOrd q pi ≠ 0) (i : Fin n) :
    tailBitMarginal y zOrd q pi i 0 + tailBitMarginal y zOrd q pi i 1 = 1 := by
  rw [tailBitMarginal_def, tailBitMarginal_def, ← add_div, tailBitMass_zero_add_one, div_self hT]

/-- Full-space ambient bit mass `T_{0,i}(a) = ∑_{z ∈ {0,1}^n} 1{y_i ⊕ z_i = a} π_{r^n}(z)`. -/
def fullSpaceBitMass {n : ℕ} (y : Fin n → ZMod 2) (pi : (Fin n → ZMod 2) → ℝ)
    (i : Fin n) (a : ZMod 2) : ℝ :=
  ∑ z : Fin n → ZMod 2, if noiseEffect y z i = a then pi z else 0

/-- Definitional unfolding of `fullSpaceBitMass`. -/
lemma fullSpaceBitMass_def {n : ℕ} (y : Fin n → ZMod 2) (pi : (Fin n → ZMod 2) → ℝ)
    (i : Fin n) (a : ZMod 2) : fullSpaceBitMass y pi i a =
      ∑ z : Fin n → ZMod 2, if noiseEffect y z i = a then pi z else 0 := by rfl

/-- At query index `q = 0`, `tailBitMass` equals the full-space bit mass `fullSpaceBitMass`. -/
theorem fullSpaceBitMass_eq_tailBitMass_zero {n : ℕ} (y : Fin n → ZMod 2)
    (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) (pi : (Fin n → ZMod 2) → ℝ) (i : Fin n) (a : ZMod 2) :
    fullSpaceBitMass y pi i a = tailBitMass y zOrd 0 pi i a := by
  rw [fullSpaceBitMass_def, tailBitMass_def]
  have hq0 : queriedSet zOrd 0 = ∅ := by ext z; simp [mem_queriedSet_iff]
  rw [hq0, Finset.sdiff_empty]

@[simp] lemma tailBitMass_zero {n : ℕ} (y : Fin n → ZMod 2)
    (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) (pi : (Fin n → ZMod 2) → ℝ) (i : Fin n) (a : ZMod 2) :
    tailBitMass y zOrd 0 pi i a = fullSpaceBitMass y pi i a :=
  (fullSpaceBitMass_eq_tailBitMass_zero y zOrd pi i a).symm

/-- Prefix-subtraction formula computing `T_{q,i}(a)` from `T_{0,i}(a)` and the `q` queried noise
effects without summing over unqueried patterns. -/
theorem tailBitMass_eq_fullSpaceBitMass_sub {n : ℕ} (y : Fin n → ZMod 2)
    (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) (q : ℕ) (pi : (Fin n → ZMod 2) → ℝ)
    (i : Fin n) (a : ZMod 2) :
    tailBitMass y zOrd q pi i a = fullSpaceBitMass y pi i a -
      ∑ j ∈ Finset.univ.filter (fun j : Fin (2 ^ n) ↦ j.1 < q),
        if noiseEffect y (zOrd j) i = a then pi (zOrd j) else 0 := by
  rw [tailBitMass_def, fullSpaceBitMass_def]
  have hpart := Finset.sum_sdiff (Finset.subset_univ (queriedSet zOrd q))
    (f := fun z ↦ if noiseEffect y z i = a then pi z else 0)
  have hpref : ∑ z ∈ queriedSet zOrd q, (if noiseEffect y z i = a then pi z else 0) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (2 ^ n) ↦ j.1 < q),
        if noiseEffect y (zOrd j) i = a then pi (zOrd j) else 0 := by
    rw [queriedSet_def, Finset.sum_image zOrd.injective.injOn]
  linarith

/-- Correctness of the iterative tail-calibrated SOGRAND procedure (`1 ≤ qMax < 2^n`): the loop
terminates at `stopQuery = tailCalibratedStop y C zOrd M (gibbsPosterior E) η qMax` with exact
queried codebook mass `listedMass`, exact ambient tail mass `1 - queriedAmbientMass`, exact
found-codeword list `listedCodewords.toFinset`, exact plug-in unqueried mass estimate
`estUnqueried`, and exact transcript subtraction for `tailBitMass`. -/
theorem runTailCalibratedAlg_correct {n : ℕ} (y : Fin n → ZMod 2)
    (C : Finset (Fin n → ZMod 2)) (E : (Fin n → ZMod 2) → ℝ)
    (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) (M : ℕ) (η : ℝ) {qMax : ℕ}
    (hqMax1 : 1 ≤ qMax) (hqMax : qMax < 2 ^ n) :
    let out := runTailCalibratedAlg y C E zOrd M η qMax
    out.stopQuery = tailCalibratedStop y C zOrd M (gibbsPosterior E) η qMax ∧
      out.listedMass = queriedCodebookMass y C zOrd out.stopQuery (gibbsPosterior E) ∧
      1 - out.queriedAmbientMass = ambientTailMass zOrd out.stopQuery (gibbsPosterior E) ∧
      out.listedCodewords.Nodup ∧
      out.listedCodewords.toFinset = codewordList y C zOrd out.stopQuery ∧
      out.estUnqueried = estUnqueriedMass
        (occupancyProb n M (codewordList y C zOrd out.stopQuery).card out.stopQuery)
        (ambientTailMass zOrd out.stopQuery (gibbsPosterior E)) ∧
      ∀ (i : Fin n) (a : ZMod 2), fullSpaceBitMass y (gibbsPosterior E) i a -
        (out.queryLog.map (fun t ↦ if t.2.1 i = a then t.2.2 else 0)).sum =
          tailBitMass y zOrd out.stopQuery (gibbsPosterior E) i a := by
  have hinit : LoopStateMatches y C E zOrd M 0 (initTailCalibratedTranscript n) := by
    refine ⟨rfl, ?_, ?_, List.nodup_nil, ?_, fun _ _ ↦ ?_, fun h ↦ by omega⟩ <;>
      simp [initTailCalibratedTranscript_def, queriedCodebookMass_def]
  have hprev : ∀ r < 1, ¬ IsTailCalibratedStopAt y C zOrd M (gibbsPosterior E) η r := fun r hr ↦ by
    rw [show r = 0 by omega]; exact not_isTailCalibratedStopAt_zero y C zOrd M (gibbsPosterior E) η
  have hinv := runTailCalibratedLoopAux_invariant y C E zOrd M η qMax 1
    (initTailCalibratedTranscript n) (by omega) hprev hinit le_rfl
  let out := runTailCalibratedLoopAux y C E zOrd M η 1 qMax (initTailCalibratedTranscript n)
  change out.stopQuery = tailCalibratedStop y C zOrd M (gibbsPosterior E) η qMax ∧
    out.listedMass = queriedCodebookMass y C zOrd out.stopQuery (gibbsPosterior E) ∧
    1 - out.queriedAmbientMass = ambientTailMass zOrd out.stopQuery (gibbsPosterior E) ∧
    out.listedCodewords.Nodup ∧
    out.listedCodewords.toFinset = codewordList y C zOrd out.stopQuery ∧
    out.estUnqueried = estUnqueriedMass
      (occupancyProb n M (codewordList y C zOrd out.stopQuery).card out.stopQuery)
      (ambientTailMass zOrd out.stopQuery (gibbsPosterior E)) ∧
    ∀ (i : Fin n) (a : ZMod 2), fullSpaceBitMass y (gibbsPosterior E) i a -
      (out.queryLog.map (fun t ↦ if t.2.1 i = a then t.2.2 else 0)).sum =
        tailBitMass y zOrd out.stopQuery (gibbsPosterior E) i a
  have hqstar : out.stopQuery = tailCalibratedStop y C zOrd M (gibbsPosterior E) η qMax := by
    simpa using hinv.2 hqMax1
  obtain ⟨_, hS, hB, hnodup, hLset, hQ, hU⟩ := hinv.1
  have h1le : 1 ≤ out.stopQuery := hqstar ▸ one_le_tailCalibratedStop y C zOrd M _ η hqMax1
  have hTail : 1 - out.queriedAmbientMass =
      ambientTailMass zOrd out.stopQuery (gibbsPosterior E) := by
    rw [hB, ambientTailMass_eq_one_sub zOrd _ (sum_gibbsPosterior_eq_one E)]
  refine ⟨hqstar, hS, hTail, hnodup, hLset, by rw [hU h1le, estUnqueriedMassAt_def], fun i a ↦ ?_⟩
  rw [tailBitMass_eq_fullSpaceBitMass_sub, hQ i a]

/-- Finite-state backward recursion `B_i(a)` for the first-order posterior energy model,
initialized by `B_{n-1}(a) = 1` at `i.1 + 1 = n` and propagated downward via
`B_i(a) = ∑ b : ZMod 2, exp(-α_{i+1}(b) - β_i(a, b)) * B_{i+1}(b)`. -/
def backwardMass {n : ℕ} (alpha : Fin n → ZMod 2 → ℝ)
    (beta : Fin (n - 1) → ZMod 2 → ZMod 2 → ℝ) (i : Fin n) (a : ZMod 2) : ℝ :=
  if h : i.1 + 1 < n then
    ∑ b : ZMod 2, Real.exp (-alpha ⟨i.1 + 1, h⟩ b - beta ⟨i.1, by omega⟩ a b) *
      backwardMass alpha beta ⟨i.1 + 1, h⟩ b
  else 1
termination_by n - 1 - i.1

@[simp] lemma backwardMass_last {n : ℕ} (alpha : Fin n → ZMod 2 → ℝ)
    (beta : Fin (n - 1) → ZMod 2 → ZMod 2 → ℝ) (i : Fin n) (hi : i.1 + 1 = n) (a : ZMod 2) :
    backwardMass alpha beta i a = 1 := by
  rw [backwardMass]; split_ifs with h; · omega
  · rfl

@[simp] lemma backwardMass_step {n : ℕ} (alpha : Fin n → ZMod 2 → ℝ)
    (beta : Fin (n - 1) → ZMod 2 → ZMod 2 → ℝ) (i : Fin n) (hi : i.1 + 1 < n) (a : ZMod 2) :
    backwardMass alpha beta i a = ∑ b : ZMod 2,
      Real.exp (-alpha ⟨i.1 + 1, hi⟩ b - beta ⟨i.1, by omega⟩ a b) *
        backwardMass alpha beta ⟨i.1 + 1, hi⟩ b := by rw [backwardMass]; split_ifs; rfl

private lemma forwardMass_castSucc_eq {k : ℕ} (alpha : Fin (k + 2) → ZMod 2 → ℝ)
    (beta : Fin (k + 1) → ZMod 2 → ZMod 2 → ℝ) (j : Fin (k + 1)) :
    ∀ b : ZMod 2, forwardMass alpha beta j.castSucc b =
      forwardMass (fun t ↦ alpha t.castSucc) (fun t ↦ beta ⟨t.1, by omega⟩) j b := by
  rcases j with ⟨jval, hj⟩; induction jval with
  | zero =>
      intro b; change forwardMass alpha beta ⟨0, _⟩ b = forwardMass _ _ ⟨0, hj⟩ b
      rw [forwardMass_zero, forwardMass_zero]; rfl
  | succ m ih =>
      intro b; change forwardMass alpha beta ⟨m + 1, _⟩ b = forwardMass _ _ ⟨m + 1, hj⟩ b
      rw [forwardMass_succ, forwardMass_succ]; congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_
      exact congrArg (· * Real.exp (-beta ⟨m, by omega⟩ a b)) (ih (by omega) a)

private lemma firstOrderEnergy_snoc {k : ℕ} (alpha : Fin (k + 2) → ZMod 2 → ℝ)
    (beta : Fin (k + 1) → ZMod 2 → ZMod 2 → ℝ) (w : Fin (k + 1) → ZMod 2) (c : ZMod 2) :
    firstOrderEnergy alpha beta (Fin.snoc w c) =
      firstOrderEnergy (fun t ↦ alpha t.castSucc) (fun t ↦ beta ⟨t.1, by omega⟩) w +
        alpha (Fin.last (k + 1)) c + beta (Fin.last k) (w (Fin.last k)) c := by
  let z : Fin (k + 2) → ZMod 2 := Fin.snoc w c
  change firstOrderEnergy alpha beta z = _; rw [firstOrderEnergy_def, firstOrderEnergy_def]
  have ha : (∑ i : Fin (k + 2), alpha i (z i)) =
      (∑ i : Fin (k + 1), alpha i.castSucc (w i)) + alpha (Fin.last (k + 1)) c := by
    rw [Fin.sum_univ_castSucc]; simp [z]
  have hb : (∑ i : Fin (k + 2 - 1), beta i (z ⟨i.1, by omega⟩) (z ⟨i.1 + 1, by omega⟩)) =
      (∑ i : Fin (k + 1 - 1), beta ⟨i.1, by omega⟩ (w ⟨i.1, by omega⟩) (w ⟨i.1 + 1, by omega⟩)) +
        beta (Fin.last k) (w (Fin.last k)) c := by
    change (∑ i : Fin (k + 1), beta i (z ⟨i.1, by omega⟩) (z ⟨i.1 + 1, by omega⟩)) =
      (∑ i : Fin k, beta ⟨i.1, by omega⟩ (w ⟨i.1, by omega⟩) (w ⟨i.1 + 1, by omega⟩)) +
        beta (Fin.last k) (w (Fin.last k)) c
    rw [Fin.sum_univ_castSucc]; congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h1 : (⟨i.castSucc.1, by omega⟩ : Fin (k + 2)) =
        (⟨i.1, by omega⟩ : Fin (k + 1)).castSucc := Fin.ext (by simp)
      have h2 : (⟨i.castSucc.1 + 1, by omega⟩ : Fin (k + 2)) =
        (⟨i.1 + 1, by omega⟩ : Fin (k + 1)).castSucc := Fin.ext (by simp)
      dsimp only [z]; rw [h1, h2, Fin.snoc_castSucc, Fin.snoc_castSucc]; rfl
    · have hl1 : (⟨(Fin.last k).1, by omega⟩ : Fin (k + 2)) = (Fin.last k).castSucc := rfl
      have hl2 : (⟨(Fin.last k).1 + 1, by omega⟩ : Fin (k + 2)) = Fin.last (k + 1) := rfl
      dsimp only [z]; rw [hl1, hl2, Fin.snoc_castSucc, Fin.snoc_last]
  rw [ha, hb]; ring

private lemma backwardMass_castSucc_last {k : ℕ} (alpha : Fin (k + 2) → ZMod 2 → ℝ)
    (beta : Fin (k + 1) → ZMod 2 → ZMod 2 → ℝ) (x : ZMod 2) :
    backwardMass alpha beta (Fin.last k).castSucc x =
      ∑ c : ZMod 2, Real.exp (-alpha (Fin.last (k + 1)) c - beta (Fin.last k) x c) := by
  rw [backwardMass_step _ _ (Fin.last k).castSucc (by simp) x]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hl : (⟨(Fin.last k).castSucc.1 + 1, by simp⟩ : Fin (k + 2)) = Fin.last (k + 1) :=
    Fin.ext (by simp)
  have hbl : (⟨(Fin.last k).castSucc.1, by simp⟩ : Fin (k + 1)) = Fin.last k := Fin.ext (by simp)
  rw [hl, hbl, backwardMass_last _ _ (Fin.last (k + 1)) (by simp) c, mul_one]

private lemma backwardMass_fold_eq {k : ℕ} (alpha : Fin (k + 2) → ZMod 2 → ℝ)
    (beta : Fin (k + 1) → ZMod 2 → ZMod 2 → ℝ) :
    ∀ (d : ℕ) (j : Fin (k + 1)), k - j.1 = d → j.1 < k → ∀ a : ZMod 2,
      let S := fun x : ZMod 2 ↦
        ∑ c : ZMod 2, Real.exp (-alpha (Fin.last (k + 1)) c - beta (Fin.last k) x c)
      let alphaFold : Fin (k + 1) → ZMod 2 → ℝ := fun t x ↦
        alpha t.castSucc x + if t = Fin.last k then -Real.log (S x) else 0
      backwardMass alphaFold (fun t ↦ beta ⟨t.1, by omega⟩) j a =
        backwardMass alpha beta j.castSucc a
  | 0, _, _, _, _ => by omega
  | d + 1, j, _, _, a => by
      intro S alphaFold
      have hj1 : j.1 + 1 < k + 1 := by omega
      have hj2 : j.castSucc.1 + 1 < k + 2 := by simp [Fin.val_castSucc]; omega
      rw [backwardMass_step _ _ j hj1 a, backwardMass_step _ _ j.castSucc hj2 a]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj1) with hlt | heq
      · have hne : (⟨j.1 + 1, hj1⟩ : Fin (k + 1)) ≠ Fin.last k := by
          intro h; have := congrArg Fin.val h; simp at this; omega
        have ih := backwardMass_fold_eq alpha beta d ⟨j.1 + 1, hj1⟩ (by dsimp; omega) hlt x
        dsimp only at ih
        have hcs : (⟨j.castSucc.1 + 1, hj2⟩ : Fin (k + 2)) =
          (⟨j.1 + 1, hj1⟩ : Fin (k + 1)).castSucc := Fin.ext (by simp)
        rw [ih, hcs]; simp only [alphaFold, hne, ↓reduceIte, add_zero, Fin.val_castSucc]
      · have heqlast : (⟨j.1 + 1, hj1⟩ : Fin (k + 1)) = Fin.last k := Fin.ext heq
        have hcs : (⟨j.castSucc.1 + 1, hj2⟩ : Fin (k + 2)) = (Fin.last k).castSucc := Fin.ext heq
        have hSpos : 0 < S x := Finset.sum_pos (fun c _ ↦ Real.exp_pos _) Finset.univ_nonempty
        rw [heqlast, hcs, backwardMass_last _ _ (Fin.last k) rfl x, mul_one,
          backwardMass_castSucc_last]
        simp only [alphaFold, ↓reduceIte, Fin.val_castSucc]
        rw [show -(alpha (Fin.last k).castSucc x + -Real.log (S x)) - beta ⟨j.1, by omega⟩ a x =
          (-alpha (Fin.last k).castSucc x - beta ⟨j.1, by omega⟩ a x) + Real.log (S x) by ring,
          Real.exp_add, Real.exp_log hSpos]

private lemma forwardMass_fold_prefix {m : ℕ} (alphaInit : Fin (m + 1) → ZMod 2 → ℝ)
    (betaInit : Fin m → ZMod 2 → ZMod 2 → ℝ) (S : ZMod 2 → ℝ) :
    ∀ (r : ℕ) (hr : r < m) (x : ZMod 2),
      forwardMass (fun t y ↦ alphaInit t y + if t = Fin.last m then -Real.log (S y) else 0)
        betaInit ⟨r, by omega⟩ x = forwardMass alphaInit betaInit ⟨r, by omega⟩ x
  | 0, _, x => by
      have hne : (⟨0, by omega⟩ : Fin (m + 1)) ≠ Fin.last m := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      change @forwardMass (m + 1)
        (fun t y ↦ alphaInit t y + if t = Fin.last m then -Real.log (S y) else 0)
        betaInit ⟨0, by omega⟩ x = forwardMass alphaInit betaInit ⟨0, by omega⟩ x
      rw [forwardMass_zero, forwardMass_zero]; simp only [hne, ↓reduceIte, add_zero]
  | r + 1, _, x => by
      have hne : (⟨r + 1, by omega⟩ : Fin (m + 1)) ≠ Fin.last m := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      rw [forwardMass_succ, forwardMass_succ]; simp only [hne, ↓reduceIte, add_zero]
      congr 1; refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [forwardMass_fold_prefix alphaInit betaInit S r (by omega) y]

/-- Exact forward-backward smoothing identity: `F_i(b) * B_i(b)` equals the total unnormalized
Boltzmann mass of all binary configurations `z` satisfying `z_i = b`. -/
theorem forwardMass_mul_backwardMass_eq_sum {n : ℕ} (alpha : Fin n → ZMod 2 → ℝ)
    (beta : Fin (n - 1) → ZMod 2 → ZMod 2 → ℝ) (i : Fin n) (b : ZMod 2) :
    forwardMass alpha beta i b * backwardMass alpha beta i b =
      ∑ z ∈ Finset.univ.filter (fun z : Fin n → ZMod 2 ↦ z i = b),
        Real.exp (-firstOrderEnergy alpha beta z) := by
  revert b; induction n with
  | zero => exact i.elim0
  | succ m ih =>
      intro b; cases m with
      | zero =>
          obtain rfl : i = ⟨0, Nat.one_pos⟩ := Fin.ext (by omega)
          rw [forwardMass_zero, backwardMass_last _ _ _ rfl, mul_one]
          have hfilt : Finset.univ.filter (fun z : Fin 1 → ZMod 2 ↦ z ⟨0, Nat.one_pos⟩ = b) =
              {fun _ ↦ b} := by
            ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            exact ⟨fun h ↦ funext fun j ↦ by rw [Subsingleton.elim j ⟨0, Nat.one_pos⟩, h],
              fun h ↦ congrFun h _⟩
          rw [hfilt, Finset.sum_singleton, firstOrderEnergy_def]; simp
      | succ k =>
          let alphaInit : Fin (k + 1) → ZMod 2 → ℝ := fun t ↦ alpha t.castSucc
          let betaInit : Fin k → ZMod 2 → ZMod 2 → ℝ := fun t ↦ beta ⟨t.1, by omega⟩
          by_cases hilast : i.1 = k + 1
          · obtain rfl : i = Fin.last (k + 1) := Fin.ext hilast
            rw [backwardMass_last _ _ (Fin.last (k + 1)) (by simp) b, mul_one]
            have hfl : forwardMass alpha beta (Fin.last (k + 1)) b =
                Real.exp (-alpha (Fin.last (k + 1)) b) *
                  ∑ a : ZMod 2, forwardMass alphaInit betaInit (Fin.last k) a *
                    Real.exp (-beta (Fin.last k) a b) := by
              change forwardMass alpha beta ⟨k + 1, Nat.lt_succ_self _⟩ b = _
              rw [forwardMass_succ]; congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_
              exact congrArg (· * Real.exp (-beta (Fin.last k) a b))
                (forwardMass_castSucc_eq alpha beta (Fin.last k) a)
            rw [hfl, Finset.mul_sum]
            have hpart : ∀ a : ZMod 2, Real.exp (-alpha (Fin.last (k + 1)) b) *
                  (forwardMass alphaInit betaInit (Fin.last k) a *
                    Real.exp (-beta (Fin.last k) a b)) =
                ∑ w ∈ Finset.univ.filter (fun w : Fin (k + 1) → ZMod 2 ↦ w (Fin.last k) = a),
                  Real.exp (-firstOrderEnergy alpha beta (Fin.snoc w b)) := fun a ↦ by
              have iha := ih alphaInit betaInit (Fin.last k) a
              rw [backwardMass_last _ _ (Fin.last k) (by simp) a, mul_one] at iha
              rw [iha, Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun w hw ↦ ?_
              have hE0 : firstOrderEnergy (fun t ↦ alpha t.castSucc)
                  (fun t ↦ beta ⟨t.1, by omega⟩) w = firstOrderEnergy alphaInit betaInit w := rfl
              rw [firstOrderEnergy_snoc, hE0, (Finset.mem_filter.mp hw).2,
                ← Real.exp_add, ← Real.exp_add]; congr 1; ring
            simp_rw [hpart]; rw [← Finset.sum_biUnion]
            · rw [show (Finset.univ.biUnion fun a : ZMod 2 ↦
                  Finset.univ.filter (fun w : Fin (k + 1) → ZMod 2 ↦ w (Fin.last k) = a)) =
                Finset.univ by ext w; simp]
              refine Finset.sum_bij (fun w _ ↦ Fin.snoc w b) (fun _ _ ↦ by simp)
                (fun w₁ _ w₂ _ h ↦ funext fun t ↦ by simpa using congrFun h t.castSucc)
                (fun z hz ↦ ⟨Fin.init z, Finset.mem_univ _,
                  by rw [← (Finset.mem_filter.mp hz).2]; exact Fin.snoc_init_self z⟩)
                (fun _ _ ↦ rfl)
            · intro a₁ _ a₂ _ hne; exact Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦
                hne ((Finset.mem_filter.mp hw₁).2.symm.trans (Finset.mem_filter.mp hw₂).2)
          · let j : Fin (k + 1) := ⟨i.1, by omega⟩
            rw [show i = j.castSucc from Fin.ext rfl]
            let S : ZMod 2 → ℝ := fun x ↦
              ∑ c : ZMod 2, Real.exp (-alpha (Fin.last (k + 1)) c - beta (Fin.last k) x c)
            have hSpos : ∀ x, 0 < S x := fun _ ↦
              Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
            let alphaFold : Fin (k + 1) → ZMod 2 → ℝ := fun t x ↦
              alphaInit t x + if t = Fin.last k then -Real.log (S x) else 0
            have hfb_eq : forwardMass alpha beta j.castSucc b *
                backwardMass alpha beta j.castSucc b =
                forwardMass alphaFold betaInit j b * backwardMass alphaFold betaInit j b := by
              rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ j.2) with hlt | heq
              · have hf1 : forwardMass alpha beta j.castSucc b =
                    forwardMass alphaInit betaInit j b := forwardMass_castSucc_eq alpha beta j b
                have hf2 : forwardMass alphaFold betaInit j b =
                    forwardMass alphaInit betaInit j b :=
                  forwardMass_fold_prefix alphaInit betaInit S j.1 hlt b
                have hb2 : backwardMass alphaFold betaInit j b =
                    backwardMass alpha beta j.castSucc b :=
                  backwardMass_fold_eq alpha beta (k - j.1) j rfl hlt b
                rw [hf1, ← hf2, hb2]
              · have hjlast : j = Fin.last k := Fin.ext heq
                have hf1 : forwardMass alpha beta (Fin.last k).castSucc b =
                    forwardMass alphaInit betaInit (Fin.last k) b :=
                  forwardMass_castSucc_eq alpha beta (Fin.last k) b
                rw [hjlast, backwardMass_last _ _ (Fin.last k) (by simp) b, mul_one,
                  backwardMass_castSucc_last, hf1]
                cases k with
                | zero =>
                    change forwardMass alphaInit betaInit ⟨0, Nat.one_pos⟩ b * S b =
                      forwardMass alphaFold betaInit ⟨0, Nat.one_pos⟩ b
                    rw [forwardMass_zero, forwardMass_zero]
                    simp only [alphaFold, show (⟨0, Nat.one_pos⟩ : Fin 1) = Fin.last 0 from rfl,
                      ↓reduceIte]
                    rw [show -(alphaInit (Fin.last 0) b + -Real.log (S b)) =
                      -alphaInit (Fin.last 0) b + Real.log (S b) by ring,
                      Real.exp_add, Real.exp_log (hSpos b)]
                | succ r =>
                    change forwardMass alphaInit betaInit ⟨r + 1, Nat.lt_succ_self _⟩ b * S b =
                      forwardMass alphaFold betaInit ⟨r + 1, Nat.lt_succ_self _⟩ b
                    rw [forwardMass_succ, forwardMass_succ]
                    simp only [alphaFold,
                      show (⟨r + 1, Nat.lt_succ_self _⟩ : Fin (r + 2)) = Fin.last (r + 1) from rfl,
                      ↓reduceIte]
                    have hsum_eq : (∑ a : ZMod 2, forwardMass alphaFold betaInit ⟨r, by omega⟩ a *
                        Real.exp (-betaInit ⟨r, by omega⟩ a b)) =
                        ∑ a : ZMod 2, forwardMass alphaInit betaInit ⟨r, by omega⟩ a *
                          Real.exp (-betaInit ⟨r, by omega⟩ a b) :=
                      Finset.sum_congr rfl fun a _ ↦ by
                        rw [forwardMass_fold_prefix alphaInit betaInit S r (Nat.lt_succ_self _) a]
                    rw [hsum_eq, show -(alphaInit (Fin.last (r + 1)) b + -Real.log (S b)) =
                      -alphaInit (Fin.last (r + 1)) b + Real.log (S b) by ring,
                      Real.exp_add, Real.exp_log (hSpos b)]; ring
            rw [hfb_eq, ih alphaFold betaInit j b]
            have hw_sum : ∀ w : Fin (k + 1) → ZMod 2,
                Real.exp (-firstOrderEnergy alphaFold betaInit w) =
                  ∑ c : ZMod 2, Real.exp (-firstOrderEnergy alpha beta (Fin.snoc w c)) := fun w ↦ by
              have hEfold : firstOrderEnergy alphaFold betaInit w =
                  firstOrderEnergy alphaInit betaInit w - Real.log (S (w (Fin.last k))) := by
                rw [firstOrderEnergy_def, firstOrderEnergy_def]
                simp only [alphaFold, Finset.sum_add_distrib, Finset.sum_ite_eq',
                  Finset.mem_univ, ↓reduceIte]; ring
              rw [hEfold, show -(firstOrderEnergy alphaInit betaInit w -
                Real.log (S (w (Fin.last k)))) =
                -firstOrderEnergy alphaInit betaInit w + Real.log (S (w (Fin.last k))) by ring,
                Real.exp_add, Real.exp_log (hSpos _), Finset.mul_sum]
              refine Finset.sum_congr rfl fun c _ ↦ ?_
              have hE0 : firstOrderEnergy (fun t ↦ alpha t.castSucc)
                  (fun t ↦ beta ⟨t.1, by omega⟩) w = firstOrderEnergy alphaInit betaInit w := rfl
              rw [firstOrderEnergy_snoc, hE0, ← Real.exp_add]; congr 1; ring
            simp_rw [hw_sum]; rw [← Finset.sum_product']
            refine Finset.sum_bij (fun p _ ↦ Fin.snoc p.1 p.2)
              (fun p hp ↦ by simp [(Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2])
              (fun p₁ _ p₂ _ h ↦ Prod.ext (funext fun t ↦ by simpa using congrFun h t.castSucc)
                (by simpa using congrFun h (Fin.last (k + 1))))
              (fun z hz ↦ ⟨(Fin.init z, z (Fin.last (k + 1))), Finset.mem_product.mpr
                ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  by simpa [Fin.init] using (Finset.mem_filter.mp hz).2⟩, Finset.mem_univ _⟩,
                Fin.snoc_init_self z⟩) (fun _ _ ↦ rfl)

/-- Exact forward-backward evaluation of the full-space bit mass `T_{0,i}(a)` under the
first-order Gibbs posterior: `T_{0,i}(a) = (F_i(y_i ⊕ a) * B_i(y_i ⊕ a)) / Z(r^n)`. -/
theorem fullSpaceBitMass_gibbsPosterior_firstOrderEnergy {n : ℕ} (y : Fin n → ZMod 2)
    (alpha : Fin n → ZMod 2 → ℝ) (beta : Fin (n - 1) → ZMod 2 → ZMod 2 → ℝ)
    (i : Fin n) (a : ZMod 2) :
    fullSpaceBitMass y (gibbsPosterior (firstOrderEnergy alpha beta)) i a =
      (forwardMass alpha beta i (y i + a) * backwardMass alpha beta i (y i + a)) /
        energyPartition (firstOrderEnergy alpha beta) := by
  rw [fullSpaceBitMass_def, forwardMass_mul_backwardMass_eq_sum]
  have hiff : ∀ z : Fin n → ZMod 2, noiseEffect y z i = a ↔ z i = y i + a := fun z ↦ by
    rw [noiseEffect_apply]; constructor <;> intro h
    · calc z i = y i + (y i + z i) := by rw [← add_assoc, zmod2_add_self, zero_add]
        _ = y i + a := by rw [h]
    · rw [h, ← add_assoc, zmod2_add_self, zero_add]
  simp_rw [hiff, gibbsPosterior_def, ← Finset.sum_filter, ← Finset.sum_div]

/-- Listed codebook-restricted bit contribution
`S_{q,i}(a) = ∑_{j ∈ J_q : c^{(j)}_i = a} π_{r^n}(z^{(j)})`. -/
def queriedBitMass {n : ℕ} (y : Fin n → ZMod 2) (C : Finset (Fin n → ZMod 2))
    (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) (q : ℕ) (pi : (Fin n → ZMod 2) → ℝ)
    (i : Fin n) (a : ZMod 2) : ℝ :=
  ∑ j ∈ hitIndices y C zOrd q, if noiseEffect y (zOrd j) i = a then pi (zOrd j) else 0

/-- Definitional unfolding of `queriedBitMass`. -/
lemma queriedBitMass_def {n : ℕ} (y : Fin n → ZMod 2) (C : Finset (Fin n → ZMod 2))
    (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) (q : ℕ) (pi : (Fin n → ZMod 2) → ℝ)
    (i : Fin n) (a : ZMod 2) : queriedBitMass y C zOrd q pi i a =
      ∑ j ∈ hitIndices y C zOrd q, if noiseEffect y (zOrd j) i = a then pi (zOrd j) else 0 := by
  rfl

/-- Unqueried codebook-restricted bit contribution
`U_{q,i}(a) = ∑_{z ∉ A_q} 1{y_i ⊕ z_i = a} π_{r^n}(z) 1{y^n ⊕ z ∈ C_n}`. -/
def unqueriedBitMass {n : ℕ} (y : Fin n → ZMod 2) (C : Finset (Fin n → ZMod 2))
    (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) (q : ℕ) (pi : (Fin n → ZMod 2) → ℝ)
    (i : Fin n) (a : ZMod 2) : ℝ :=
  ∑ z ∈ Finset.univ \ queriedSet zOrd q,
    if noiseEffect y z i = a ∧ noiseEffect y z ∈ C then pi z else 0

/-- Definitional unfolding of `unqueriedBitMass`. -/
lemma unqueriedBitMass_def {n : ℕ} (y : Fin n → ZMod 2) (C : Finset (Fin n → ZMod 2))
    (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) (q : ℕ) (pi : (Fin n → ZMod 2) → ℝ)
    (i : Fin n) (a : ZMod 2) : unqueriedBitMass y C zOrd q pi i a =
      ∑ z ∈ Finset.univ \ queriedSet zOrd q,
        if noiseEffect y z i = a ∧ noiseEffect y z ∈ C then pi z else 0 := by rfl

/-- At every bit position `i`, `S_{q,i}(0) + S_{q,i}(1) = S_q`. -/
theorem queriedBitMass_zero_add_one {n : ℕ} (y : Fin n → ZMod 2) (C : Finset (Fin n → ZMod 2))
    (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) (q : ℕ) (pi : (Fin n → ZMod 2) → ℝ) (i : Fin n) :
    queriedBitMass y C zOrd q pi i 0 + queriedBitMass y C zOrd q pi i 1 =
      queriedCodebookMass y C zOrd q pi := by
  rw [queriedBitMass_def, queriedBitMass_def, queriedCodebookMass_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ zmod2_ite_zero_add_one (noiseEffect y (zOrd j) i) _

/-- At every bit position `i`, `U_{q,i}(0) + U_{q,i}(1) = U_q`. -/
theorem unqueriedBitMass_zero_add_one {n : ℕ} (y : Fin n → ZMod 2) (C : Finset (Fin n → ZMod 2))
    (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) (q : ℕ) (pi : (Fin n → ZMod 2) → ℝ) (i : Fin n) :
    unqueriedBitMass y C zOrd q pi i 0 + unqueriedBitMass y C zOrd q pi i 1 =
      unqueriedCodebookMass y C zOrd q pi := by
  rw [unqueriedBitMass_def, unqueriedBitMass_def, unqueriedCodebookMass_def,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  by_cases hc : noiseEffect y z ∈ C
  · simp only [hc, and_true]; exact zmod2_ite_zero_add_one (noiseEffect y z i) (pi z)
  · simp [hc]

/-- Exact codebook bit-marginal decomposition into listed and unqueried contributions:
`∑_{c ∈ C_n : c_i = a} π_{r^n}(y^n ⊕ c) = S_{q,i}(a) + U_{q,i}(a)`. -/
theorem codebookBitMass_eq_add {n : ℕ} (y : Fin n → ZMod 2) (C : Finset (Fin n → ZMod 2))
    (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) (q : ℕ) (pi : (Fin n → ZMod 2) → ℝ)
    (i : Fin n) (a : ZMod 2) :
    (∑ c ∈ C, if c i = a then pi (noiseEffect y c) else 0) =
      queriedBitMass y C zOrd q pi i a + unqueriedBitMass y C zOrd q pi i a := by
  let piBit : (Fin n → ZMod 2) → ℝ := fun z ↦ if noiseEffect y z i = a then pi z else 0
  have hdec := codebookDenominator_eq_add y C zOrd q piBit
  rw [codebookDenominator_def, queriedCodebookMass_def, unqueriedCodebookMass_def] at hdec
  have hL : (∑ c ∈ C, piBit (noiseEffect y c)) =
      ∑ c ∈ C, if c i = a then pi (noiseEffect y c) else 0 :=
    Finset.sum_congr rfl fun c _ ↦ by dsimp only [piBit]; rw [noiseEffect_involutive]
  have hU : (∑ z ∈ Finset.univ \ queriedSet zOrd q, if noiseEffect y z ∈ C then piBit z else 0) =
      unqueriedBitMass y C zOrd q pi i a := by
    rw [unqueriedBitMass_def]; refine Finset.sum_congr rfl fun z _ ↦ ?_
    by_cases hc : noiseEffect y z ∈ C <;> simp [piBit, hc]
  rw [← hL, hdec, ← hU, queriedBitMass_def]

/-- Plug-in bitwise APP estimate `(S_{q,i}(a) + p_q T_{q,i}(a)) / \widehat{D}_q`. -/
def estBitAPP {n : ℕ} (y : Fin n → ZMod 2) (C : Finset (Fin n → ZMod 2))
    (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) (q : ℕ) (pi : (Fin n → ZMod 2) → ℝ)
    (p Dhat : ℝ) (i : Fin n) (a : ZMod 2) : ℝ :=
  (queriedBitMass y C zOrd q pi i a + p * tailBitMass y zOrd q pi i a) / Dhat

/-- Definitional unfolding of `estBitAPP`. -/
lemma estBitAPP_def {n : ℕ} (y : Fin n → ZMod 2) (C : Finset (Fin n → ZMod 2))
    (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) (q : ℕ) (pi : (Fin n → ZMod 2) → ℝ)
    (p Dhat : ℝ) (i : Fin n) (a : ZMod 2) : estBitAPP y C zOrd q pi p Dhat i a =
      (queriedBitMass y C zOrd q pi i a + p * tailBitMass y zOrd q pi i a) / Dhat := by rfl

/-- Equivalent decomposition of `estBitAPP` in terms of `tailBitMarginal` when `T_q ≠ 0`. -/
theorem estBitAPP_eq_add_mul_tailBitMarginal {n : ℕ} (y : Fin n → ZMod 2)
    (C : Finset (Fin n → ZMod 2)) (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) (q : ℕ)
    {pi : (Fin n → ZMod 2) → ℝ} (hT : ambientTailMass zOrd q pi ≠ 0)
    (p Dhat : ℝ) (i : Fin n) (a : ZMod 2) :
    estBitAPP y C zOrd q pi p Dhat i a = queriedBitMass y C zOrd q pi i a / Dhat +
      (estUnqueriedMass p (ambientTailMass zOrd q pi) / Dhat) *
        tailBitMarginal y zOrd q pi i a := by
  rw [estBitAPP_def, estUnqueriedMass_def, tailBitMarginal_def, add_div]; congr 1
  by_cases hD : Dhat = 0
  · subst hD; simp
  · field_simp [hT, hD]

/-- The two plug-in bitwise APP estimates sum to `1` when `\widehat{D}_q = S_q + p_q T_q ≠ 0`. -/
theorem estBitAPP_zero_add_one {n : ℕ} (y : Fin n → ZMod 2) (C : Finset (Fin n → ZMod 2))
    (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) (q : ℕ) (pi : (Fin n → ZMod 2) → ℝ) (p : ℝ)
    (hD : estDenominator (queriedCodebookMass y C zOrd q pi)
      (estUnqueriedMass p (ambientTailMass zOrd q pi)) ≠ 0) (i : Fin n) :
    let Dhat := estDenominator (queriedCodebookMass y C zOrd q pi)
      (estUnqueriedMass p (ambientTailMass zOrd q pi))
    estBitAPP y C zOrd q pi p Dhat i 0 + estBitAPP y C zOrd q pi p Dhat i 1 = 1 := by
  dsimp only; rw [estBitAPP_def, estBitAPP_def, ← add_div]
  have hnum : (queriedBitMass y C zOrd q pi i 0 + p * tailBitMass y zOrd q pi i 0) +
      (queriedBitMass y C zOrd q pi i 1 + p * tailBitMass y zOrd q pi i 1) =
      estDenominator (queriedCodebookMass y C zOrd q pi)
        (estUnqueriedMass p (ambientTailMass zOrd q pi)) := by
    rw [estDenominator_def, estUnqueriedMass_def, ← queriedBitMass_zero_add_one y C zOrd q pi i,
      ← tailBitMass_zero_add_one y zOrd q pi i]; ring
  rw [hnum, div_self hD]

/-- Plug-in 0-over-1 APP log-likelihood ratio
`L^{\mathrm{APP}}_{q,i} = \log(\widehat{P}_q(X_i = 0) / \widehat{P}_q(X_i = 1))`. -/
def appLLR {n : ℕ} (y : Fin n → ZMod 2) (C : Finset (Fin n → ZMod 2))
    (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) (q : ℕ) (pi : (Fin n → ZMod 2) → ℝ)
    (p Dhat : ℝ) (i : Fin n) : ℝ :=
  Real.log (estBitAPP y C zOrd q pi p Dhat i 0 / estBitAPP y C zOrd q pi p Dhat i 1)

/-- Definitional unfolding of `appLLR`. -/
lemma appLLR_def {n : ℕ} (y : Fin n → ZMod 2) (C : Finset (Fin n → ZMod 2))
    (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) (q : ℕ) (pi : (Fin n → ZMod 2) → ℝ)
    (p Dhat : ℝ) (i : Fin n) : appLLR y C zOrd q pi p Dhat i =
      Real.log (estBitAPP y C zOrd q pi p Dhat i 0 / estBitAPP y C zOrd q pi p Dhat i 1) := by rfl

/-- Extended-real 0-over-1 APP log-likelihood ratio taking `⊤` when bit-`0` APP is positive and
bit-`1` APP vanishes, `⊥` when bit-`0` APP vanishes and bit-`1` APP is positive, and
`(appLLR ... : EReal)` otherwise. -/
def appLLREReal {n : ℕ} (y : Fin n → ZMod 2) (C : Finset (Fin n → ZMod 2))
    (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) (q : ℕ) (pi : (Fin n → ZMod 2) → ℝ)
    (p Dhat : ℝ) (i : Fin n) : EReal :=
  let p0 := estBitAPP y C zOrd q pi p Dhat i 0; let p1 := estBitAPP y C zOrd q pi p Dhat i 1
  if 0 < p0 ∧ p1 = 0 then ⊤ else if p0 = 0 ∧ 0 < p1 then ⊥ else (Real.log (p0 / p1) : EReal)

/-- Definitional unfolding of `appLLREReal`. -/
lemma appLLREReal_def {n : ℕ} (y : Fin n → ZMod 2) (C : Finset (Fin n → ZMod 2))
    (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) (q : ℕ) (pi : (Fin n → ZMod 2) → ℝ)
    (p Dhat : ℝ) (i : Fin n) : appLLREReal y C zOrd q pi p Dhat i =
      let p0 := estBitAPP y C zOrd q pi p Dhat i 0; let p1 := estBitAPP y C zOrd q pi p Dhat i 1
      if 0 < p0 ∧ p1 = 0 then ⊤
      else if p0 = 0 ∧ 0 < p1 then ⊥ else (Real.log (p0 / p1) : EReal) := by rfl

/-- When bit-`0` APP is positive and bit-`1` APP vanishes, `appLLREReal` evaluates to `⊤`. -/
theorem appLLREReal_eq_top {n : ℕ} {y : Fin n → ZMod 2} {C : Finset (Fin n → ZMod 2)}
    {zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)} {q : ℕ} {pi : (Fin n → ZMod 2) → ℝ}
    {p Dhat : ℝ} {i : Fin n} (hp0 : 0 < estBitAPP y C zOrd q pi p Dhat i 0)
    (hp1 : estBitAPP y C zOrd q pi p Dhat i 1 = 0) :
    appLLREReal y C zOrd q pi p Dhat i = ⊤ := by
  rw [appLLREReal_def]; dsimp only; split_ifs with h
  · rfl
  · exact False.elim (h ⟨hp0, hp1⟩)
  · exact False.elim (h ⟨hp0, hp1⟩)

/-- When bit-`0` APP vanishes and bit-`1` APP is positive, `appLLREReal` evaluates to `⊥`. -/
theorem appLLREReal_eq_bot {n : ℕ} {y : Fin n → ZMod 2} {C : Finset (Fin n → ZMod 2)}
    {zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)} {q : ℕ} {pi : (Fin n → ZMod 2) → ℝ}
    {p Dhat : ℝ} {i : Fin n} (hp0 : estBitAPP y C zOrd q pi p Dhat i 0 = 0)
    (hp1 : 0 < estBitAPP y C zOrd q pi p Dhat i 1) :
    appLLREReal y C zOrd q pi p Dhat i = ⊥ := by
  rw [appLLREReal_def]; dsimp only; split_ifs with h1 h2
  · linarith [h1.1]
  · rfl
  · exact False.elim (h2 ⟨hp0, hp1⟩)

/-- When both estimated bit probabilities are strictly positive, `appLLREReal` agrees with
`(appLLR ... : EReal)`. -/
theorem appLLREReal_eq_coe_appLLR {n : ℕ} {y : Fin n → ZMod 2} {C : Finset (Fin n → ZMod 2)}
    {zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)} {q : ℕ} {pi : (Fin n → ZMod 2) → ℝ}
    {p Dhat : ℝ} {i : Fin n} (hp0 : 0 < estBitAPP y C zOrd q pi p Dhat i 0)
    (hp1 : 0 < estBitAPP y C zOrd q pi p Dhat i 1) :
    appLLREReal y C zOrd q pi p Dhat i = (appLLR y C zOrd q pi p Dhat i : EReal) := by
  rw [appLLREReal_def, appLLR_def]; dsimp only; split_ifs with h1 h2
  · linarith [h1.2]
  · linarith [h2.1]
  · rfl

/-! ### Extrinsic information with a priori codeword LLRs -/

/-- Input 0-over-1 a priori bit log-likelihood ratio
`L^{\mathrm{A}}_i = \log(P_{\mathrm{A}}(X_i = 0) / P_{\mathrm{A}}(X_i = 1))`. -/
def priorLLR {n : ℕ} (pA : Fin n → ZMod 2 → ℝ) (i : Fin n) : ℝ := Real.log (pA i 0 / pA i 1)

/-- Definitional unfolding of `priorLLR`. -/
lemma priorLLR_def {n : ℕ} (pA : Fin n → ZMod 2 → ℝ) :
    priorLLR pA = fun i ↦ Real.log (pA i 0 / pA i 1) := by rfl

@[simp] lemma priorLLR_apply {n : ℕ} (pA : Fin n → ZMod 2 → ℝ) (i : Fin n) :
    priorLLR pA i = Real.log (pA i 0 / pA i 1) := by rfl

/-- Candidate posterior energy augmented with a priori codeword bit LLRs `L^{\mathrm{A}}`:
`E^{\mathrm{aug}}(z^n) = E(z^n) + ∑_{\ell=1}^n L^{\mathrm{A}}_\ell (y_\ell ⊕ z_\ell)`. -/
def priorAugmentedEnergy {n : ℕ} (E : (Fin n → ZMod 2) → ℝ) (y : Fin n → ZMod 2)
    (L_A : Fin n → ℝ) (z : Fin n → ZMod 2) : ℝ :=
  E z + ∑ i : Fin n, L_A i * ((noiseEffect y z i).val : ℝ)

/-- Definitional unfolding of `priorAugmentedEnergy`. -/
lemma priorAugmentedEnergy_def {n : ℕ} (E : (Fin n → ZMod 2) → ℝ) (y : Fin n → ZMod 2)
    (L_A : Fin n → ℝ) : priorAugmentedEnergy E y L_A =
      fun z ↦ E z + ∑ i : Fin n, L_A i * ((noiseEffect y z i).val : ℝ) := by rfl

@[simp] lemma priorAugmentedEnergy_apply {n : ℕ} (E : (Fin n → ZMod 2) → ℝ) (y : Fin n → ZMod 2)
    (L_A : Fin n → ℝ) (z : Fin n → ZMod 2) :
    priorAugmentedEnergy E y L_A z = E z + ∑ i : Fin n, L_A i * ((noiseEffect y z i).val : ℝ) := by
  rfl

/-- Unary potential table `α_i(b) + L^{\mathrm{A}}_i (y_i ⊕ b)` incorporating a priori bit LLRs. -/
def priorAugmentedAlpha {n : ℕ} (alpha : Fin n → ZMod 2 → ℝ) (y : Fin n → ZMod 2)
    (L_A : Fin n → ℝ) (i : Fin n) (b : ZMod 2) : ℝ :=
  alpha i b + L_A i * ((y i + b).val : ℝ)

/-- Definitional unfolding of `priorAugmentedAlpha`. -/
lemma priorAugmentedAlpha_def {n : ℕ} (alpha : Fin n → ZMod 2 → ℝ) (y : Fin n → ZMod 2)
    (L_A : Fin n → ℝ) :
    priorAugmentedAlpha alpha y L_A = fun i b ↦ alpha i b + L_A i * ((y i + b).val : ℝ) := by rfl

@[simp] lemma priorAugmentedAlpha_apply {n : ℕ} (alpha : Fin n → ZMod 2 → ℝ) (y : Fin n → ZMod 2)
    (L_A : Fin n → ℝ) (i : Fin n) (b : ZMod 2) :
    priorAugmentedAlpha alpha y L_A i b = alpha i b + L_A i * ((y i + b).val : ℝ) := by rfl

/-- Absorbing `L_A` into `priorAugmentedAlpha` produces
`priorAugmentedEnergy (firstOrderEnergy alpha beta) y L_A`. -/
theorem firstOrderEnergy_priorAugmentedAlpha {n : ℕ} (alpha : Fin n → ZMod 2 → ℝ)
    (beta : Fin (n - 1) → ZMod 2 → ZMod 2 → ℝ) (y : Fin n → ZMod 2) (L_A : Fin n → ℝ)
    (z : Fin n → ZMod 2) :
    firstOrderEnergy (priorAugmentedAlpha alpha y L_A) beta z =
      priorAugmentedEnergy (firstOrderEnergy alpha beta) y L_A z := by
  rw [firstOrderEnergy_def, priorAugmentedEnergy_apply, firstOrderEnergy_def]
  simp only [priorAugmentedAlpha_apply, noiseEffect_apply, Finset.sum_add_distrib]; ring

/-- Negative log of an independent product bit prior equals `∑_i L^{\mathrm{A}}_i c_i` up to the
candidate-independent additive constant `-∑_i \log P_{\mathrm{A}}(X_i = 0)`. -/
theorem neg_log_prod_prior_eq {n : ℕ} {pA : Fin n → ZMod 2 → ℝ}
    (hp0 : ∀ i, 0 < pA i 0) (hp1 : ∀ i, 0 < pA i 1) (c : Fin n → ZMod 2) :
    -Real.log (∏ i : Fin n, pA i (c i)) =
      (∑ i : Fin n, priorLLR pA i * ((c i).val : ℝ)) - ∑ i : Fin n, Real.log (pA i 0) := by
  have hpne : ∀ i : Fin n, pA i (c i) ≠ 0 := fun i ↦ by
    rcases zmod2_eq_zero_or_one (c i) with h0 | h1 <;> [rw [h0]; rw [h1]]
    · exact (hp0 i).ne'
    · exact (hp1 i).ne'
  rw [Real.log_prod (fun i _ ↦ hpne i), ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [priorLLR_apply, Real.log_div (hp0 i).ne' (hp1 i).ne']
  rcases zmod2_eq_zero_or_one (c i) with h0 | h1
  · rw [h0, show (0 : ZMod 2).val = 0 from rfl]; push_cast; ring
  · rw [h1, show (1 : ZMod 2).val = 1 from rfl]; push_cast; ring

/-- Multiplying Boltzmann likelihoods `exp(-E(z))` by the independent product prior
`∏_i pA_i(y_i ⊕ z_i)` yields the Gibbs posterior of `priorAugmentedEnergy E y (priorLLR pA)`. -/
theorem ambientPosterior_mul_prod_prior_eq_gibbsPosterior {n : ℕ} (E : (Fin n → ZMod 2) → ℝ)
    (y : Fin n → ZMod 2) {pA : Fin n → ZMod 2 → ℝ}
    (hp0 : ∀ i, 0 < pA i 0) (hp1 : ∀ i, 0 < pA i 1) (z : Fin n → ZMod 2) :
    ambientPosterior (fun u ↦ Real.exp (-E u) * ∏ i : Fin n, pA i (noiseEffect y u i)) z =
      gibbsPosterior (priorAugmentedEnergy E y (priorLLR pA)) z := by
  let K := Real.exp (∑ i : Fin n, Real.log (pA i 0))
  have hK : K ≠ 0 := (Real.exp_pos _).ne'
  have hterm : ∀ u : Fin n → ZMod 2,
      Real.exp (-E u) * (∏ i : Fin n, pA i (noiseEffect y u i)) =
        K * Real.exp (-priorAugmentedEnergy E y (priorLLR pA) u) := fun u ↦ by
    have hpos : 0 < ∏ i : Fin n, pA i (noiseEffect y u i) := Finset.prod_pos fun i _ ↦ by
      rcases zmod2_eq_zero_or_one (noiseEffect y u i) with h0 | h1 <;> [rw [h0]; rw [h1]]
      · exact hp0 i
      · exact hp1 i
    have hlog := neg_log_prod_prior_eq hp0 hp1 (noiseEffect y u)
    rw [← Real.exp_log hpos, show Real.log (∏ i : Fin n, pA i (noiseEffect y u i)) =
      (∑ i : Fin n, Real.log (pA i 0)) -
        ∑ i : Fin n, priorLLR pA i * ((noiseEffect y u i).val : ℝ) by linarith,
      ← Real.exp_add, priorAugmentedEnergy_apply]
    dsimp only [K]; rw [← Real.exp_add]; congr 1; ring
  rw [ambientPosterior_def, ambientPartition_def, gibbsPosterior_def, energyPartition_def]
  simp_rw [hterm]; rw [← Finset.mul_sum, mul_div_mul_left _ _ hK]

/-- Extrinsic 0-over-1 log-likelihood ratio
`L^{\mathrm{E}}_{q,i} = L^{\mathrm{APP}}_{q,i}(L^{\mathrm{A}}) - L^{\mathrm{A}}_i`. -/
def extrinsicLLR {n : ℕ} (y : Fin n → ZMod 2) (C : Finset (Fin n → ZMod 2))
    (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) (q : ℕ) (piAug : (Fin n → ZMod 2) → ℝ)
    (p Dhat : ℝ) (L_A : Fin n → ℝ) (i : Fin n) : ℝ :=
  appLLR y C zOrd q piAug p Dhat i - L_A i

/-- Definitional unfolding of `extrinsicLLR`. -/
lemma extrinsicLLR_def {n : ℕ} (y : Fin n → ZMod 2) (C : Finset (Fin n → ZMod 2))
    (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) (q : ℕ) (piAug : (Fin n → ZMod 2) → ℝ)
    (p Dhat : ℝ) (L_A : Fin n → ℝ) (i : Fin n) :
    extrinsicLLR y C zOrd q piAug p Dhat L_A i = appLLR y C zOrd q piAug p Dhat i - L_A i := by rfl

/-- Uncoded full-space memoryless benchmark (`C = Finset.univ`, `beta = 0`, `q = 2^n`):
`extrinsicLLR` cancels the input prior `L_A i` completely and equals the pure channel LLR
`alpha i (y i + 1) - alpha i (y i + 0)`. -/
theorem extrinsicLLR_uncoded_memoryless {n : ℕ} (y : Fin n → ZMod 2)
    (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) (alpha : Fin n → ZMod 2 → ℝ)
    (L_A : Fin n → ℝ) (p : ℝ) {Dhat : ℝ} (hD : 0 < Dhat) (i : Fin n) :
    let piAug := gibbsPosterior (firstOrderEnergy (priorAugmentedAlpha alpha y L_A) 0)
    extrinsicLLR y Finset.univ zOrd (2 ^ n) piAug p Dhat L_A i =
      alpha i (y i + 1) - alpha i (y i + 0) := by
  let alpha' := priorAugmentedAlpha alpha y L_A
  let piAug := gibbsPosterior (firstOrderEnergy alpha' 0)
  change extrinsicLLR y Finset.univ zOrd (2 ^ n) piAug p Dhat L_A i =
    alpha i (y i + 1) - alpha i (y i + 0)
  have hq_univ : queriedSet zOrd (2 ^ n) = Finset.univ := by
    ext z; simp [mem_queriedSet_iff, (zOrd.symm z).2]
  have htail : ∀ a : ZMod 2, tailBitMass y zOrd (2 ^ n) piAug i a = 0 := fun a ↦ by
    rw [tailBitMass_def, hq_univ, Finset.sdiff_self, Finset.sum_empty]
  have hhit_univ : hitIndices y Finset.univ zOrd (2 ^ n) = Finset.univ := by
    ext j; simp [mem_hitIndices_iff, j.2]
  have hqueried : ∀ a : ZMod 2,
      queriedBitMass y Finset.univ zOrd (2 ^ n) piAug i a = fullSpaceBitMass y piAug i a :=
    fun a ↦ by
      rw [queriedBitMass_def, hhit_univ, fullSpaceBitMass_def]
      exact Fintype.sum_equiv zOrd _ _ fun _ ↦ rfl
  have hB_eq : backwardMass alpha' 0 i (y i + 0) = backwardMass alpha' 0 i (y i + 1) := by
    by_cases hi : i.1 + 1 < n
    · rw [backwardMass_step _ _ i hi, backwardMass_step _ _ i hi]; simp
    · rw [backwardMass_last _ _ i (by omega), backwardMass_last _ _ i (by omega)]
  have hF_rel : forwardMass alpha' 0 i (y i + 0) =
      Real.exp (alpha' i (y i + 1) - alpha' i (y i + 0)) * forwardMass alpha' 0 i (y i + 1) := by
    rcases i with ⟨ival, hi⟩
    cases ival with
    | zero => rw [forwardMass_zero, forwardMass_zero, ← Real.exp_add]; congr 1; ring
    | succ k =>
        rw [forwardMass_succ, forwardMass_succ]; simp only [Pi.zero_apply, neg_zero, Real.exp_zero,
          mul_one, ← mul_assoc, ← Real.exp_add]; congr 2; ring
  have hmass_rel : fullSpaceBitMass y piAug i 0 =
      Real.exp (alpha' i (y i + 1) - alpha' i (y i + 0)) * fullSpaceBitMass y piAug i 1 := by
    dsimp only [piAug]
    rw [fullSpaceBitMass_gibbsPosterior_firstOrderEnergy,
      fullSpaceBitMass_gibbsPosterior_firstOrderEnergy, hF_rel, hB_eq, mul_assoc, mul_div_assoc]
  have hm1_pos : 0 < fullSpaceBitMass y piAug i 1 := by
    rw [fullSpaceBitMass_def, ← Finset.sum_filter]
    refine Finset.sum_pos (fun z _ ↦ gibbsPosterior_pos _ z) ⟨fun _ ↦ y i + 1, ?_⟩
    simp [noiseEffect_apply, ← add_assoc, zmod2_add_self]
  rw [extrinsicLLR_def, appLLR_def, estBitAPP_def, estBitAPP_def, hqueried 0, hqueried 1,
    htail 0, htail 1, mul_zero, add_zero, add_zero, div_div_div_cancel_right₀ hD.ne',
    hmass_rel, mul_div_cancel_right₀ _ hm1_pos.ne', Real.log_exp]
  simp only [alpha', priorAugmentedAlpha_apply, ← add_assoc, zmod2_add_self, zero_add]
  rw [show (0 : ZMod 2).val = 0 from rfl, show (1 : ZMod 2).val = 1 from rfl]; push_cast; ring

/-! ### Expected calibration error and software-work proxy -/

/-- Binned expected calibration error across nonempty bins `|\mathcal{B}_b| > 0`. -/
def expectedCalibrationError {N B : ℕ} (bins : Fin B → Finset (Fin N)) (pHat e : Fin N → ℝ) : ℝ :=
  ∑ b ∈ Finset.univ.filter (fun b : Fin B ↦ 0 < (bins b).card),
    ((bins b).card : ℝ) / (N : ℝ) * |(1 / ((bins b).card : ℝ)) * (∑ t ∈ bins b, pHat t) -
      (1 / ((bins b).card : ℝ)) * (∑ t ∈ bins b, e t)|

/-- Definitional unfolding of `expectedCalibrationError`. -/
lemma expectedCalibrationError_def {N B : ℕ} (bins : Fin B → Finset (Fin N))
    (pHat e : Fin N → ℝ) : expectedCalibrationError bins pHat e =
      ∑ b ∈ Finset.univ.filter (fun b : Fin B ↦ 0 < (bins b).card),
        ((bins b).card : ℝ) / (N : ℝ) * |(1 / ((bins b).card : ℝ)) * (∑ t ∈ bins b, pHat t) -
          (1 / ((bins b).card : ℝ)) * (∑ t ∈ bins b, e t)| := by rfl

private lemma expectedCalibrationError_eq_sum_abs_div {N B : ℕ} (bins : Fin B → Finset (Fin N))
    (pHat e : Fin N → ℝ) : expectedCalibrationError bins pHat e =
      (∑ b : Fin B, |∑ t ∈ bins b, (pHat t - e t)|) / (N : ℝ) := by
  rw [expectedCalibrationError_def, Finset.sum_div,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun b : Fin B ↦ 0 < (bins b).card)]
  have hempty : ∑ b ∈ Finset.univ.filter (fun b : Fin B ↦ ¬ 0 < (bins b).card),
      |∑ t ∈ bins b, (pHat t - e t)| / (N : ℝ) = 0 := Finset.sum_eq_zero fun b hb ↦ by
    have h0 : bins b = ∅ := Finset.card_eq_zero.mp (by have := (Finset.mem_filter.mp hb).2; omega)
    simp [h0]
  rw [hempty, add_zero]; refine Finset.sum_congr rfl fun b hb ↦ ?_
  have hpos : (0 : ℝ) < ((bins b).card : ℝ) := Nat.cast_pos.mpr (Finset.mem_filter.mp hb).2
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (one_div_pos.mpr hpos),
    div_mul_eq_mul_div, ← mul_assoc, mul_one_div_cancel hpos.ne', one_mul]

/-- Nonnegativity of the expected calibration error. -/
theorem expectedCalibrationError_nonneg {N B : ℕ} (bins : Fin B → Finset (Fin N))
    (pHat e : Fin N → ℝ) : 0 ≤ expectedCalibrationError bins pHat e := by
  rw [expectedCalibrationError_eq_sum_abs_div]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Nat.cast_nonneg N)

/-- When `bins` partitions `Finset.univ`, `0 < N`, and all estimates/outcomes lie in `[0, 1]`,
`expectedCalibrationError bins pHat e ≤ 1`. -/
theorem expectedCalibrationError_le_one {N B : ℕ} {bins : Fin B → Finset (Fin N)}
    (hdisj : (Set.univ : Set (Fin B)).PairwiseDisjoint bins)
    (hcov : Finset.univ.biUnion bins = Finset.univ) (hN : 0 < N)
    {pHat e : Fin N → ℝ} (hp : ∀ t, pHat t ∈ Set.Icc 0 1) (he : ∀ t, e t ∈ Set.Icc 0 1) :
    expectedCalibrationError bins pHat e ≤ 1 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [expectedCalibrationError_eq_sum_abs_div, div_le_one hNpos]
  have hcard : ∑ b : Fin B, (bins b).card = N := by
    have hbi := Finset.card_biUnion (s := Finset.univ) (t := bins)
      (fun b₁ _ b₂ _ hne ↦ hdisj (Set.mem_univ _) (Set.mem_univ _) hne)
    rw [hcov, Finset.card_univ, Fintype.card_fin] at hbi; exact hbi.symm
  calc ∑ b : Fin B, |∑ t ∈ bins b, (pHat t - e t)|
      ≤ ∑ b : Fin B, ∑ t ∈ bins b, |pHat t - e t| :=
        Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ b : Fin B, ∑ _t ∈ bins b, (1 : ℝ) :=
        Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun t _ ↦ abs_le.mpr
          ⟨by linarith [(hp t).1, (he t).2], by linarith [(hp t).2, (he t).1]⟩
    _ = (N : ℝ) := by simp [← Nat.cast_sum, hcard]

/-- Global mean-calibration gap bound: when `bins` partitions `Finset.univ` and `0 < N`, the
magnitude of the overall mean gap between `pHat` and `e` is at most `expectedCalibrationError`. -/
theorem abs_mean_sub_le_expectedCalibrationError {N B : ℕ} {bins : Fin B → Finset (Fin N)}
    (hdisj : (Set.univ : Set (Fin B)).PairwiseDisjoint bins)
    (hcov : Finset.univ.biUnion bins = Finset.univ) (hN : 0 < N) (pHat e : Fin N → ℝ) :
    |(1 / (N : ℝ)) * (∑ t : Fin N, pHat t) - (1 / (N : ℝ)) * (∑ t : Fin N, e t)| ≤
      expectedCalibrationError bins pHat e := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [expectedCalibrationError_eq_sum_abs_div, ← mul_sub, ← Finset.sum_sub_distrib,
    abs_mul, abs_of_pos (one_div_pos.mpr hNpos), one_div_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ hNpos.le
  have hpart : (∑ t : Fin N, (pHat t - e t)) = ∑ b : Fin B, ∑ t ∈ bins b, (pHat t - e t) := by
    rw [← Finset.sum_biUnion (fun b₁ _ b₂ _ hne ↦ hdisj (Set.mem_univ _) (Set.mem_univ _) hne),
      hcov]
  rw [hpart]; exact Finset.abs_sum_le_sum_abs _ _

/-- Unweighted software-work proxy `C_{\mathrm{sw}} = N_{\mathrm{mem}} + N_{\mathrm{met}} +
N_{\mathrm{heap}} + N_{\mathrm{prep}}`. -/
def softwareWorkProxy (nMem nMet nHeap nPrep : ℕ) : ℕ := nMem + nMet + nHeap + nPrep

/-- Definitional unfolding of `softwareWorkProxy`. -/
lemma softwareWorkProxy_def (nMem nMet nHeap nPrep : ℕ) :
    softwareWorkProxy nMem nMet nHeap nPrep = nMem + nMet + nHeap + nPrep := by rfl

end Papers.arxiv_2608_04068
