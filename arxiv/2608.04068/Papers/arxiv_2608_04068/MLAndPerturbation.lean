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

public import Mathlib.Order.Filter.Extr
public import Papers.arxiv_2608_04068.Defs
public import Papers.arxiv_2608_04068.Enumeration
public import Papers.arxiv_2608_04068.SoftOutputAndStopping

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tail-Calibrated Soft-Output GRAND: Maximum-Likelihood Enumeration and Missing-List Perturbation

Bayesian codebook a posteriori probability identities, maximum-likelihood optimality of exact
posterior-energy-ordered noise enumeration, deterministic perturbation and stopping reliability
bounds for the plug-in missing-list probability estimator, and joint intended-domain witnesses
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_04068.sum_codebookAPP_eq_one`,
  `Papers.arxiv_2608_04068.bayes_uniform_codebookAPP`,
  `Papers.arxiv_2608_04068.unqueriedCodebookMass_eq_sum_sdiff_codewordList`,
  `Papers.arxiv_2608_04068.sum_compl_codewordList_codebookAPP_eq_trueMissingListProb`,
  `Papers.arxiv_2608_04068.argmax_lam_iff_argmax_ambientPosterior`: codebook posterior
  normalization, Bayes' rule under a uniform prior, the Bayesian missing-list identity, and ML
  equivalence.
* `Papers.arxiv_2608_04068.mlHitIndex`, `Papers.arxiv_2608_04068.mlDecodedCodeword`,
  `Papers.arxiv_2608_04068.ml_property`,
  `Papers.arxiv_2608_04068.ml_property_firstOrderEnergy`,
  `Papers.arxiv_2608_04068.firstListedCodeword_firstHitStop_eq_mlDecodedCodeword`,
  `Papers.arxiv_2608_04068.firstListedCodeword_tailCalibratedStop_eq_mlDecodedCodeword`:
  earliest hit under full enumeration, ML optimality, and stopping-mode agreement.
* `Papers.arxiv_2608_04068.abs_trueMissingListProb_sub_estMissingListProb_le`,
  `Papers.arxiv_2608_04068.trueMissingListProb_le_of_estMissingListProb_le`,
  `Papers.arxiv_2608_04068.tail_calibrated_reliability`,
  `Papers.arxiv_2608_04068.tail_calibrated_stop_reliability_of_lt_qMax`: perturbation error
  bound, stopping reliability bound `(1 + ε) * η / (1 + ε * η)`, and decoder guarantees.
* `Papers.arxiv_2608_04068.exists_joint_markov_ml_and_reliability_witness`: concrete `n = 3`
  even-parity codebook and burst-favoring stationary binary Markov non-vacuity witness.

## Source correspondence

From `main.tex` (`arXiv:2608.04068v1`):
* Section 2 (`\label{eq:codebook_app}`, `main.tex:208-227`, `847`):
  `sum_codebookAPP_eq_one`, `bayes_uniform_codebookAPP`,
  `sum_compl_codewordList_codebookAPP_eq_trueMissingListProb`,
  `argmax_lam_iff_argmax_ambientPosterior`.
* Section 4, Theorem 1 (`\label{thm:ml_property}`, `main.tex:704-728`):
  `mlHitIndex`, `mlDecodedCodeword`, `ml_property`, `ml_property_firstOrderEnergy`,
  `firstListedCodeword_firstHitStop_eq_mlDecodedCodeword`,
  `firstListedCodeword_tailCalibratedStop_eq_mlDecodedCodeword`.
* Section 4, Theorem 3 (`\label{thm:tail_calibrated_reliability}`, `main.tex:842-913`):
  `abs_trueMissingListProb_sub_estMissingListProb_le`,
  `trueMissingListProb_le_of_estMissingListProb_le`, `tail_calibrated_reliability`,
  `tail_calibrated_stop_reliability_of_lt_qMax`.

## Formalization Notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2608_04068
open Finset Real

/-! ### Bayesian codebook APP, missing-list identity, and ML equivalence -/

section BayesianCodebookAPP

/-- Nonnegativity of `codebookAPP` under nonnegative noise-effect likelihood weights. -/
lemma codebookAPP_nonneg {n : ℕ} (C : Finset (Fin n → ZMod 2)) (y : Fin n → ZMod 2)
    {lam : (Fin n → ZMod 2) → ℝ} (hlam : ∀ z, 0 ≤ lam z) (c : Fin n → ZMod 2) :
    0 ≤ codebookAPP C y lam c := by
  rw [codebookAPP_def]
  exact div_nonneg (hlam (noiseEffect y c)) (Finset.sum_nonneg fun c' _ ↦ hlam (noiseEffect y c'))

/-- The codebook-conditioned a posteriori probabilities sum to `1` over `C` whenever the
codebook likelihood normalizing sum is nonzero. -/
theorem sum_codebookAPP_eq_one {n : ℕ} {C : Finset (Fin n → ZMod 2)} (y : Fin n → ZMod 2)
    {lam : (Fin n → ZMod 2) → ℝ} (hsum : ∑ c' ∈ C, lam (noiseEffect y c') ≠ 0) :
    ∑ c ∈ C, codebookAPP C y lam c = 1 := by
  simp only [codebookAPP_def, ← Finset.sum_div]; exact div_self hsum

/-- For any nonempty codebook `C` and strictly positive likelihood weights `lam`, the
codebook-conditioned a posteriori probabilities sum to `1` over `C`. -/
theorem sum_codebookAPP_eq_one_of_pos {n : ℕ} {C : Finset (Fin n → ZMod 2)} (hC : C.Nonempty)
    (y : Fin n → ZMod 2) {lam : (Fin n → ZMod 2) → ℝ} (hlam : ∀ z, 0 < lam z) :
    ∑ c ∈ C, codebookAPP C y lam c = 1 :=
  sum_codebookAPP_eq_one y (Finset.sum_pos (fun c _ ↦ hlam (noiseEffect y c)) hC).ne'

/-- Bayes' rule under a uniform prior `1 / |C|` on a nonempty codebook `C`: the uniform prior
factor cancels between numerator and denominator, yielding `codebookAPP`. -/
theorem bayes_uniform_codebookAPP {n : ℕ} {C : Finset (Fin n → ZMod 2)} (hC : C.Nonempty)
    (y : Fin n → ZMod 2) (lam : (Fin n → ZMod 2) → ℝ) (c : Fin n → ZMod 2) :
    (1 / (C.card : ℝ)) * lam (noiseEffect y c) /
        (∑ c' ∈ C, (1 / (C.card : ℝ)) * lam (noiseEffect y c')) =
      codebookAPP C y lam c := by
  have hcard : (1 / (C.card : ℝ)) ≠ 0 := one_div_ne_zero (Nat.cast_ne_zero.mpr hC.card_pos.ne')
  rw [← codebookAPP_def C y (fun z ↦ (1 / (C.card : ℝ)) * lam z) c]
  exact codebookAPP_mul_const C y lam hcard c

/-- Bayes' rule relating channel conditional likelihood `pCond r` under a uniform prior on a
nonempty codebook `C` to `codebookAPP` expressed via noise-effect weights `lam`. -/
theorem bayes_uniform_channel_codebookAPP {n : ℕ} {C : Finset (Fin n → ZMod 2)} (hC : C.Nonempty)
    (r : Fin n → ℝ) (h : ℝ → ZMod 2) (pCond : (Fin n → ℝ) → (Fin n → ZMod 2) → ℝ)
    (lam : (Fin n → ZMod 2) → ℝ)
    (hpCond : ∀ c' ∈ C, pCond r c' = lam (noiseEffect (hardDecisionVec h r) c'))
    {c : Fin n → ZMod 2} (hc : c ∈ C) :
    (1 / (C.card : ℝ)) * pCond r c / (∑ c' ∈ C, (1 / (C.card : ℝ)) * pCond r c') =
      codebookAPP C (hardDecisionVec h r) lam c := by
  have hsum : (∑ c' ∈ C, (1 / (C.card : ℝ)) * pCond r c') =
      ∑ c' ∈ C, (1 / (C.card : ℝ)) * lam (noiseEffect (hardDecisionVec h r) c') :=
    Finset.sum_congr rfl fun c' hc' ↦ by rw [hpCond c' hc']
  rw [hpCond c hc, hsum]; exact bayes_uniform_codebookAPP hC (hardDecisionVec h r) lam c

/-- The unqueried codebook-restricted denominator mass `U_q` equals the sum of ambient posterior
weights `π(y ⊕ c)` over unlisted codewords `c ∈ C \ L_q`. -/
theorem unqueriedCodebookMass_eq_sum_sdiff_codewordList {n : ℕ} (y : Fin n → ZMod 2)
    (C : Finset (Fin n → ZMod 2)) (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) (q : ℕ)
    (pi : (Fin n → ZMod 2) → ℝ) :
    unqueriedCodebookMass y C zOrd q pi =
      ∑ c ∈ C \ codewordList y C zOrd q, pi (noiseEffect y c) := by
  have hpart := Finset.sum_sdiff (codewordList_subset y C zOrd q)
    (f := fun c ↦ pi (noiseEffect y c))
  have hdecomp := codebookDenominator_eq_add y C zOrd q pi
  rw [codebookDenominator_def, queriedCodebookMass_eq_sum_codewordList] at hdecomp; linarith

/-- Exact Bayesian missing-list identity: the posterior probability mass of codewords outside the
queried list `L_q` equals `U_q / (S_q + U_q)` under `ambientPosterior lam`. -/
theorem sum_compl_codewordList_codebookAPP_eq_trueMissingListProb {n : ℕ}
    (C : Finset (Fin n → ZMod 2)) (y : Fin n → ZMod 2)
    (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) (q : ℕ)
    {lam : (Fin n → ZMod 2) → ℝ} (hZ : ambientPartition lam ≠ 0) :
    ∑ c ∈ C \ codewordList y C zOrd q, codebookAPP C y lam c =
      trueMissingListProb (queriedCodebookMass y C zOrd q (ambientPosterior lam))
        (unqueriedCodebookMass y C zOrd q (ambientPosterior lam)) := by
  have hcongr : ∀ c ∈ C \ codewordList y C zOrd q, codebookAPP C y lam c =
      ambientPosterior lam (noiseEffect y c) / codebookDenominator C y (ambientPosterior lam) :=
    fun c _ ↦ codebookAPP_eq_ambientPosterior_div C y hZ c
  rw [Finset.sum_congr rfl hcongr, ← Finset.sum_div,
    ← unqueriedCodebookMass_eq_sum_sdiff_codewordList,
    codebookDenominator_eq_add y C zOrd q (ambientPosterior lam), trueMissingListProb_def]

/-- Listed codebook posterior probabilities plus `trueMissingListProb` sum to `1` whenever the
ambient partition and codebook denominator are nonzero. -/
theorem sum_codewordList_codebookAPP_add_trueMissingListProb {n : ℕ}
    {C : Finset (Fin n → ZMod 2)} (hC : C.Nonempty) (y : Fin n → ZMod 2)
    (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) (q : ℕ)
    {lam : (Fin n → ZMod 2) → ℝ} (hlam : ∀ z, 0 < lam z) :
    (∑ c ∈ codewordList y C zOrd q, codebookAPP C y lam c) +
      trueMissingListProb (queriedCodebookMass y C zOrd q (ambientPosterior lam))
        (unqueriedCodebookMass y C zOrd q (ambientPosterior lam)) = 1 := by
  rw [← sum_compl_codewordList_codebookAPP_eq_trueMissingListProb C y zOrd q
    (ambientPartition_pos hlam).ne', add_comm,
    Finset.sum_sdiff (codewordList_subset y C zOrd q)]
  exact sum_codebookAPP_eq_one_of_pos hC y hlam

/-- Equivalence between maximizing unnormalized noise-effect likelihood `lam (y ⊕ ·)` over `C`
and maximizing normalized `ambientPosterior lam (y ⊕ ·)` over `C` when
`0 < ambientPartition lam`. -/
theorem argmax_lam_iff_argmax_ambientPosterior {n : ℕ} (C : Finset (Fin n → ZMod 2))
    (y : Fin n → ZMod 2) {lam : (Fin n → ZMod 2) → ℝ} (hZ : 0 < ambientPartition lam)
    (c : Fin n → ZMod 2) :
    (∀ c' ∈ C, lam (noiseEffect y c') ≤ lam (noiseEffect y c)) ↔
      (∀ c' ∈ C,
        ambientPosterior lam (noiseEffect y c') ≤ ambientPosterior lam (noiseEffect y c)) := by
  refine ⟨fun h c' hc' ↦ ?_, fun h c' hc' ↦ ?_⟩
  · rw [ambientPosterior_def, ambientPosterior_def]
    exact (div_le_div_iff_of_pos_right hZ).mpr (h c' hc')
  · have hle := h c' hc'
    rw [ambientPosterior_def, ambientPosterior_def] at hle
    exact (div_le_div_iff_of_pos_right hZ).mp hle

/-- Set-theoretic `IsMaxOn` form of the equivalence between likelihood maximization and ambient
posterior maximization on `C`. -/
theorem isMaxOn_lam_iff_isMaxOn_ambientPosterior {n : ℕ} (C : Finset (Fin n → ZMod 2))
    (y : Fin n → ZMod 2) {lam : (Fin n → ZMod 2) → ℝ} (hZ : 0 < ambientPartition lam)
    (c : Fin n → ZMod 2) :
    IsMaxOn (fun c' ↦ lam (noiseEffect y c')) (C : Set (Fin n → ZMod 2)) c ↔
      IsMaxOn (fun c' ↦ ambientPosterior lam (noiseEffect y c'))
        (C : Set (Fin n → ZMod 2)) c := by
  rw [isMaxOn_iff, isMaxOn_iff]; simpa using argmax_lam_iff_argmax_ambientPosterior C y hZ c

end BayesianCodebookAPP

/-! ### Maximum-likelihood property under exact posterior-energy enumeration -/

section MLProperty

/-- Full enumeration of all `2^n` binary noise effects is guaranteed to hit any nonempty binary
codebook `C`. -/
theorem hitIndices_full_nonempty {n : ℕ} (y : Fin n → ZMod 2)
    {C : Finset (Fin n → ZMod 2)} (hC : C.Nonempty) (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) :
    (hitIndices y C zOrd (2 ^ n)).Nonempty := by
  obtain ⟨c, hc⟩ := hC
  refine ⟨zOrd.symm (noiseEffect y c), (mem_hitIndices_iff y C zOrd (2 ^ n) _).mpr ?_⟩
  exact ⟨(zOrd.symm (noiseEffect y c)).2, by simpa using hc⟩

/-- First successful query index `τ = min {j : y ⊕ z^{(j)} ∈ C}` under full `2^n`-pattern
enumeration for a nonempty codebook `C`. -/
def mlHitIndex {n : ℕ} (y : Fin n → ZMod 2) (C : Finset (Fin n → ZMod 2))
    (hC : C.Nonempty) (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) : Fin (2 ^ n) :=
  (hitIndices y C zOrd (2 ^ n)).min' (hitIndices_full_nonempty y hC zOrd)

/-- Definitional unfolding of `mlHitIndex`. -/
lemma mlHitIndex_def {n : ℕ} (y : Fin n → ZMod 2) (C : Finset (Fin n → ZMod 2))
    (hC : C.Nonempty) (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) :
    mlHitIndex y C hC zOrd =
      (hitIndices y C zOrd (2 ^ n)).min' (hitIndices_full_nonempty y hC zOrd) := by rfl

/-- Agreement between `mlHitIndex` and `firstHitIndex` at the full budget `q = 2^n`. -/
lemma mlHitIndex_eq_firstHitIndex {n : ℕ} (y : Fin n → ZMod 2) (C : Finset (Fin n → ZMod 2))
    (hC : C.Nonempty) (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) :
    mlHitIndex y C hC zOrd =
      firstHitIndex y C zOrd (2 ^ n) (hitIndices_full_nonempty y hC zOrd) := by
  rw [mlHitIndex_def, firstHitIndex_def]

/-- Decoded codeword `xhat = y ⊕ z^{(τ)}` produced at the earliest codeword hit `mlHitIndex`. -/
def mlDecodedCodeword {n : ℕ} (y : Fin n → ZMod 2) (C : Finset (Fin n → ZMod 2))
    (hC : C.Nonempty) (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) : Fin n → ZMod 2 :=
  noiseEffect y (zOrd (mlHitIndex y C hC zOrd))

/-- Definitional unfolding of `mlDecodedCodeword`. -/
lemma mlDecodedCodeword_def {n : ℕ} (y : Fin n → ZMod 2) (C : Finset (Fin n → ZMod 2))
    (hC : C.Nonempty) (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) :
    mlDecodedCodeword y C hC zOrd = noiseEffect y (zOrd (mlHitIndex y C hC zOrd)) := by rfl

/-- The earliest hit index `mlHitIndex` belongs to `hitIndices y C zOrd (2 ^ n)`. -/
lemma mlHitIndex_mem_hitIndices {n : ℕ} (y : Fin n → ZMod 2) (C : Finset (Fin n → ZMod 2))
    (hC : C.Nonempty) (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) :
    mlHitIndex y C hC zOrd ∈ hitIndices y C zOrd (2 ^ n) := by
  rw [mlHitIndex_def]; exact Finset.min'_mem _ _

/-- The decoded word `mlDecodedCodeword` belongs to the codebook `C`. -/
theorem mlDecodedCodeword_mem {n : ℕ} (y : Fin n → ZMod 2) (C : Finset (Fin n → ZMod 2))
    (hC : C.Nonempty) (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) :
    mlDecodedCodeword y C hC zOrd ∈ C := by
  rw [mlDecodedCodeword_def]
  exact ((mem_hitIndices_iff y C zOrd (2 ^ n) _).mp (mlHitIndex_mem_hitIndices y C hC zOrd)).2

/-- Minimality of `mlHitIndex`: its query position precedes or equals the enumeration index of
`y ⊕ c` for every codeword `c ∈ C`. -/
theorem mlHitIndex_le_symm_noiseEffect {n : ℕ} (y : Fin n → ZMod 2)
    (C : Finset (Fin n → ZMod 2)) (hC : C.Nonempty)
    (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) {c : Fin n → ZMod 2} (hc : c ∈ C) :
    mlHitIndex y C hC zOrd ≤ zOrd.symm (noiseEffect y c) := by
  rw [mlHitIndex_def]
  refine Finset.min'_le _ _ ((mem_hitIndices_iff y C zOrd (2 ^ n) _).mpr ?_)
  exact ⟨(zOrd.symm (noiseEffect y c)).2, by simpa using hc⟩

/-- Under an energy-ordered enumeration `IsEnergyOrdered E zOrd`, `mlDecodedCodeword` minimizes
posterior energy `E (y ⊕ c)` and hence maximizes `gibbsPosterior E (y ⊕ c)` over `c ∈ C`. -/
theorem gibbsPosterior_le_mlDecodedCodeword {n : ℕ} (y : Fin n → ZMod 2)
    (C : Finset (Fin n → ZMod 2)) (hC : C.Nonempty) {E : (Fin n → ZMod 2) → ℝ}
    {zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)} (hOrd : IsEnergyOrdered E zOrd)
    {c : Fin n → ZMod 2} (hc : c ∈ C) :
    gibbsPosterior E (noiseEffect y c) ≤
      gibbsPosterior E (noiseEffect y (mlDecodedCodeword y C hC zOrd)) := by
  have hE : E (zOrd (mlHitIndex y C hC zOrd)) ≤ E (noiseEffect y c) := by
    simpa using isEnergyOrdered_iff.mp hOrd _ _ (mlHitIndex_le_symm_noiseEffect y C hC zOrd hc)
  rw [mlDecodedCodeword_def, noiseEffect_involutive, gibbsPosterior_def, gibbsPosterior_def]
  exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hE))
    (energyPartition_pos E).le

/-- Maximum-likelihood property under exact posterior-energy enumeration: when the ambient
posterior induced by strictly positive channel likelihood weights `lam` admits a Gibbs energy
representation `gibbsPosterior E` and `zOrd` enumerates noise effects in nondecreasing energy `E`,
the first encountered codeword `mlDecodedCodeword` belongs to `C` and maximizes channel likelihood
`pCond r` over `C`. -/
theorem ml_property {n : ℕ} (r : Fin n → ℝ) (h : ℝ → ZMod 2)
    (pCond : (Fin n → ℝ) → (Fin n → ZMod 2) → ℝ) (lam E : (Fin n → ZMod 2) → ℝ)
    (C : Finset (Fin n → ZMod 2)) (hC : C.Nonempty) (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2))
    (hpCond : ∀ c ∈ C, pCond r c = lam (noiseEffect (hardDecisionVec h r) c))
    (hlam : ∀ z, 0 < lam z) (hpi : ∀ z, ambientPosterior lam z = gibbsPosterior E z)
    (hOrd : IsEnergyOrdered E zOrd) :
    mlDecodedCodeword (hardDecisionVec h r) C hC zOrd ∈ C ∧
      IsMaxOn (pCond r) (C : Set (Fin n → ZMod 2))
        (mlDecodedCodeword (hardDecisionVec h r) C hC zOrd) := by
  let y := hardDecisionVec h r
  have hxmem : mlDecodedCodeword y C hC zOrd ∈ C := mlDecodedCodeword_mem y C hC zOrd
  refine ⟨hxmem, isMaxOn_iff.mpr fun c hc ↦ ?_⟩
  have hc' : c ∈ C := hc
  rw [hpCond c hc', hpCond _ hxmem]
  have hmax_amb : ∀ c' ∈ C, ambientPosterior lam (noiseEffect y c') ≤
      ambientPosterior lam (noiseEffect y (mlDecodedCodeword y C hC zOrd)) := fun c' hcC ↦ by
    rw [hpi, hpi]; exact gibbsPosterior_le_mlDecodedCodeword y C hC hOrd hcC
  exact (argmax_lam_iff_argmax_ambientPosterior C y (ambientPartition_pos hlam)
    (mlDecodedCodeword y C hC zOrd)).mpr hmax_amb c hc'

/-- Explicit pairwise inequality form of `ml_property`: `pCond r c ≤ pCond r xhat` for every
codeword `c ∈ C`. -/
theorem pCond_le_mlDecodedCodeword {n : ℕ} (r : Fin n → ℝ) (h : ℝ → ZMod 2)
    (pCond : (Fin n → ℝ) → (Fin n → ZMod 2) → ℝ) (lam E : (Fin n → ZMod 2) → ℝ)
    (C : Finset (Fin n → ZMod 2)) (hC : C.Nonempty) (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2))
    (hpCond : ∀ c ∈ C, pCond r c = lam (noiseEffect (hardDecisionVec h r) c))
    (hlam : ∀ z, 0 < lam z) (hpi : ∀ z, ambientPosterior lam z = gibbsPosterior E z)
    (hOrd : IsEnergyOrdered E zOrd) {c : Fin n → ZMod 2} (hc : c ∈ C) :
    pCond r c ≤ pCond r (mlDecodedCodeword (hardDecisionVec h r) C hC zOrd) :=
  isMaxOn_iff.mp (ml_property r h pCond lam E C hC zOrd hpCond hlam hpi hOrd).2 c hc

/-- Specialization of `ml_property` to a first-order finite-memory posterior energy
`firstOrderEnergy alpha beta`, where `lam z = exp(-firstOrderEnergy alpha beta z)` automatically
has strictly positive weights and exact Gibbs ambient posterior. -/
theorem ml_property_firstOrderEnergy {n : ℕ} (r : Fin n → ℝ) (h : ℝ → ZMod 2)
    (pCond : (Fin n → ℝ) → (Fin n → ZMod 2) → ℝ)
    (alpha : Fin n → ZMod 2 → ℝ) (beta : Fin (n - 1) → ZMod 2 → ZMod 2 → ℝ)
    (C : Finset (Fin n → ZMod 2)) (hC : C.Nonempty) (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2))
    (hpCond : ∀ c ∈ C, pCond r c =
      Real.exp (-firstOrderEnergy alpha beta (noiseEffect (hardDecisionVec h r) c)))
    (hOrd : IsEnergyOrdered (firstOrderEnergy alpha beta) zOrd) :
    mlDecodedCodeword (hardDecisionVec h r) C hC zOrd ∈ C ∧
      IsMaxOn (pCond r) (C : Set (Fin n → ZMod 2))
        (mlDecodedCodeword (hardDecisionVec h r) C hC zOrd) :=
  ml_property r h pCond (fun z ↦ Real.exp (-firstOrderEnergy alpha beta z))
    (firstOrderEnergy alpha beta) C hC zOrd hpCond (fun _ ↦ Real.exp_pos _)
    (fun z ↦ (gibbsPosterior_eq_ambientPosterior (firstOrderEnergy alpha beta) z).symm) hOrd

/-- Whenever query count `q` exceeds `(mlHitIndex y C hC zOrd).1`, `firstListedCodeword` at `q`
equals `some (mlDecodedCodeword y C hC zOrd)`. -/
theorem firstListedCodeword_eq_mlDecodedCodeword_of_gt {n : ℕ} (y : Fin n → ZMod 2)
    (C : Finset (Fin n → ZMod 2)) (hC : C.Nonempty)
    (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) {q : ℕ} (hq : (mlHitIndex y C hC zOrd).1 < q) :
    firstListedCodeword y C zOrd q = some (mlDecodedCodeword y C hC zOrd) := by
  have hmem_q : mlHitIndex y C hC zOrd ∈ hitIndices y C zOrd q :=
    (mem_hitIndices_iff y C zOrd q _).mpr ⟨hq, mlDecodedCodeword_mem y C hC zOrd⟩
  have hne : (hitIndices y C zOrd q).Nonempty := ⟨_, hmem_q⟩
  rw [firstListedCodeword_def, mlDecodedCodeword_def]; split_ifs
  apply congrArg (fun j ↦ some (noiseEffect y (zOrd j)))
  rw [firstHitIndex_def]; refine le_antisymm (Finset.min'_le _ _ hmem_q) ?_
  have hmin_C := ((mem_hitIndices_iff y C zOrd q _).mp (Finset.min'_mem _ hne)).2
  simpa using mlHitIndex_le_symm_noiseEffect y C hC zOrd hmin_C

/-- Wait-free agreement with `firstHitStop`: whenever the query cap `qMax` exceeds
`(mlHitIndex y C hC zOrd).1`, stopping at `firstHitStop y C zOrd qMax` outputs
`some (mlDecodedCodeword y C hC zOrd)`. -/
theorem firstListedCodeword_firstHitStop_eq_mlDecodedCodeword {n : ℕ} (y : Fin n → ZMod 2)
    (C : Finset (Fin n → ZMod 2)) (hC : C.Nonempty) (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2))
    {qMax : ℕ} (hqMax : (mlHitIndex y C hC zOrd).1 < qMax) :
    firstListedCodeword y C zOrd (firstHitStop y C zOrd qMax) =
      some (mlDecodedCodeword y C hC zOrd) := by
  have hmem_qMax : mlDecodedCodeword y C hC zOrd ∈ codewordList y C zOrd qMax := by
    refine (mem_codewordList_iff y C zOrd qMax _).mpr ⟨?_, mlDecodedCodeword_mem y C hC zOrd⟩
    simpa [mlDecodedCodeword_def] using hqMax
  obtain ⟨c, hc⟩ := (codewordList_nonempty_firstHitStop_iff y C zOrd qMax).mpr ⟨_, hmem_qMax⟩
  obtain ⟨hc_lt, hc_C⟩ := (mem_codewordList_iff y C zOrd _ c).mp hc
  have hle : (mlHitIndex y C hC zOrd).1 ≤ (zOrd.symm (noiseEffect y c)).1 :=
    mlHitIndex_le_symm_noiseEffect y C hC zOrd hc_C
  exact firstListedCodeword_eq_mlDecodedCodeword_of_gt y C hC zOrd (lt_of_le_of_lt hle hc_lt)

/-- Agreement with `tailCalibratedStop`: whenever `(mlHitIndex y C hC zOrd).1 < qMax`, continuing
past the first hit under `tailCalibratedStop` preserves the ML hard-decision output
`some (mlDecodedCodeword y C hC zOrd)`. -/
theorem firstListedCodeword_tailCalibratedStop_eq_mlDecodedCodeword {n : ℕ}
    (y : Fin n → ZMod 2) (C : Finset (Fin n → ZMod 2)) (hC : C.Nonempty)
    (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) (M : ℕ) (pi : (Fin n → ZMod 2) → ℝ)
    (η : ℝ) {qMax : ℕ} (hqMax : (mlHitIndex y C hC zOrd).1 < qMax) :
    firstListedCodeword y C zOrd (tailCalibratedStop y C zOrd M pi η qMax) =
      some (mlDecodedCodeword y C hC zOrd) := by
  rw [firstListedCodeword_tailCalibratedStop]
  exact firstListedCodeword_firstHitStop_eq_mlDecodedCodeword y C hC zOrd hqMax

/-- Under an unbudgeted cap `qMax = 2^n`, both `firstHitStop` and `tailCalibratedStop` output
`some (mlDecodedCodeword y C hC zOrd)`. -/
theorem firstListedCodeword_stops_full_budget_eq_mlDecodedCodeword {n : ℕ}
    (y : Fin n → ZMod 2) (C : Finset (Fin n → ZMod 2)) (hC : C.Nonempty)
    (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) (M : ℕ) (pi : (Fin n → ZMod 2) → ℝ) (η : ℝ) :
    firstListedCodeword y C zOrd (firstHitStop y C zOrd (2 ^ n)) =
        some (mlDecodedCodeword y C hC zOrd) ∧
      firstListedCodeword y C zOrd (tailCalibratedStop y C zOrd M pi η (2 ^ n)) =
        some (mlDecodedCodeword y C hC zOrd) :=
  ⟨firstListedCodeword_firstHitStop_eq_mlDecodedCodeword y C hC zOrd (mlHitIndex y C hC zOrd).2,
    firstListedCodeword_tailCalibratedStop_eq_mlDecodedCodeword y C hC zOrd M pi η
      (mlHitIndex y C hC zOrd).2⟩

end MLProperty

/-! ### Perturbation bound for the missing-list probability estimate -/

section PerturbationBound

/-- Exact difference identity `P_miss - Phat_miss = S * (U - Uhat) / ((S + U) * (S + Uhat))`
when both denominators are nonzero. -/
theorem trueMissingListProb_sub_estMissingListProb {S U Uhat : ℝ}
    (hSU : S + U ≠ 0) (hSUhat : S + Uhat ≠ 0) :
    trueMissingListProb S U - estMissingListProb S Uhat =
      S * (U - Uhat) / ((S + U) * (S + Uhat)) := by
  rw [trueMissingListProb_def, estMissingListProb_def, div_sub_div _ _ hSU hSUhat]; congr 1; ring

/-- Perturbation bound for the missing-list probability estimate: if `0 ≤ S`, `0 < Uhat`,
`0 < ε < 1`, and `|U - Uhat| / Uhat ≤ ε`, then all denominators `S + (1 - ε) * Uhat`,
`S + Uhat`, and `S + U` are strictly positive (with `(1 - ε) * Uhat ≤ U`), and
`|trueMissingListProb S U - estMissingListProb S Uhat| ≤
  ε * Uhat * S / ((S + (1 - ε) * Uhat) * (S + Uhat))`. -/
theorem abs_trueMissingListProb_sub_estMissingListProb_le {S U Uhat ε : ℝ}
    (hS : 0 ≤ S) (hUhat : 0 < Uhat) (hε0 : 0 < ε) (hε1 : ε < 1)
    (herr : |U - Uhat| / Uhat ≤ ε) :
    0 < S + (1 - ε) * Uhat ∧ 0 < S + Uhat ∧ 0 < S + U ∧
      |trueMissingListProb S U - estMissingListProb S Uhat| ≤
        ε * Uhat * S / ((S + (1 - ε) * Uhat) * (S + Uhat)) := by
  have habs : |U - Uhat| ≤ ε * Uhat := (div_le_iff₀ hUhat).mp herr
  have hU_low : (1 - ε) * Uhat ≤ U := by linarith [(abs_sub_le_iff.mp habs).2]
  have h1ε_pos : 0 < (1 - ε) * Uhat := mul_pos (sub_pos.mpr hε1) hUhat
  have hden_low : 0 < S + (1 - ε) * Uhat := add_pos_of_nonneg_of_pos hS h1ε_pos
  have hden_hat : 0 < S + Uhat := add_pos_of_nonneg_of_pos hS hUhat
  have hden_true : 0 < S + U := lt_of_lt_of_le hden_low (add_le_add_right hU_low S)
  refine ⟨hden_low, hden_hat, hden_true, ?_⟩
  rw [trueMissingListProb_sub_estMissingListProb hden_true.ne' hden_hat.ne', abs_div, abs_mul,
    abs_of_nonneg hS, abs_of_pos (mul_pos hden_true hden_hat)]
  have hnum_le : S * |U - Uhat| ≤ ε * Uhat * S := by
    calc S * |U - Uhat| ≤ S * (ε * Uhat) := mul_le_mul_of_nonneg_left habs hS
      _ = ε * Uhat * S := by ring
  have hden_le : (S + (1 - ε) * Uhat) * (S + Uhat) ≤ (S + U) * (S + Uhat) :=
    mul_le_mul_of_nonneg_right (by linarith) hden_hat.le
  exact div_le_div₀ (by positivity) hnum_le (mul_pos hden_low hden_hat) hden_le

/-- Threshold reformulation `Uhat / (S + Uhat) ≤ η ↔ ((1 - η) / η) * Uhat ≤ S` for `0 ≤ S`,
`0 < Uhat`, and `0 < η`. -/
theorem estMissingListProb_le_iff {S Uhat η : ℝ} (hS : 0 ≤ S) (hUhat : 0 < Uhat) (hη : 0 < η) :
    estMissingListProb S Uhat ≤ η ↔ (1 - η) / η * Uhat ≤ S := by
  have hden : 0 < S + Uhat := add_pos_of_nonneg_of_pos hS hUhat
  rw [estMissingListProb_def, div_le_iff₀ hden, div_mul_eq_mul_div, div_le_iff₀ hη]
  constructor <;> intro h <;> linarith

/-- Stopping reliability bound: when `0 ≤ S`, `0 < Uhat`, `0 < ε < 1`, `|U - Uhat| / Uhat ≤ ε`,
and `estMissingListProb S Uhat ≤ η`, one has `0 < η`, `0 < 1 + ε * η`, and
`trueMissingListProb S U ≤ (1 + ε) * η / (1 + ε * η)`. -/
theorem trueMissingListProb_le_of_estMissingListProb_le {S U Uhat ε η : ℝ}
    (hS : 0 ≤ S) (hUhat : 0 < Uhat) (hε0 : 0 < ε) (hε1 : ε < 1)
    (herr : |U - Uhat| / Uhat ≤ ε) (hstop : estMissingListProb S Uhat ≤ η) :
    0 < η ∧ 0 < 1 + ε * η ∧ trueMissingListProb S U ≤ (1 + ε) * η / (1 + ε * η) := by
  obtain ⟨_, hden_hat, hden_true, _⟩ :=
    abs_trueMissingListProb_sub_estMissingListProb_le hS hUhat hε0 hε1 herr
  have hest_pos : 0 < estMissingListProb S Uhat := by
    rw [estMissingListProb_def]; exact div_pos hUhat hden_hat
  have hη : 0 < η := lt_of_lt_of_le hest_pos hstop
  have h1εη : 0 < 1 + ε * η := by positivity
  refine ⟨hη, h1εη, ?_⟩
  have habs : |U - Uhat| ≤ ε * Uhat := (div_le_iff₀ hUhat).mp herr
  have hU_pos : 0 < U := by
    linarith [mul_pos (sub_pos.mpr hε1) hUhat, (abs_sub_le_iff.mp habs).2]
  have hU_high : U ≤ (1 + ε) * Uhat := by linarith [(abs_sub_le_iff.mp habs).1]
  have hS_bound : (1 - η) * Uhat ≤ η * S := by
    rw [estMissingListProb_def, div_le_iff₀ hden_hat] at hstop; linarith
  rw [trueMissingListProb_def, div_le_div_iff₀ hden_true h1εη]
  suffices hkey : (1 - η) * U ≤ (1 + ε) * η * S by linarith
  rcases le_or_gt 1 η with hη1 | hη1
  · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) hU_pos.le).trans (by positivity)
  · calc (1 - η) * U ≤ (1 - η) * ((1 + ε) * Uhat) :=
          mul_le_mul_of_nonneg_left hU_high (sub_pos.mpr hη1).le
      _ = (1 + ε) * ((1 - η) * Uhat) := by ring
      _ ≤ (1 + ε) * (η * S) := mul_le_mul_of_nonneg_left hS_bound (by positivity)
      _ = (1 + ε) * η * S := by ring

/-- Concrete decoder perturbation and stopping-reliability theorem for `queriedCodebookMass`,
`unqueriedCodebookMass`, and the occupancy-based plug-in estimator `estUnqueriedMass` at query
index `q`. -/
theorem tail_calibrated_reliability {n : ℕ} (y : Fin n → ZMod 2)
    (C : Finset (Fin n → ZMod 2)) (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) (M q : ℕ)
    {pi : (Fin n → ZMod 2) → ℝ} (hpi : ∀ z, 0 ≤ pi z) {ε : ℝ}
    (hUhat : 0 < estUnqueriedMass (occupancyProb n M (codewordList y C zOrd q).card q)
      (ambientTailMass zOrd q pi))
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (herr : |unqueriedCodebookMass y C zOrd q pi -
        estUnqueriedMass (occupancyProb n M (codewordList y C zOrd q).card q)
          (ambientTailMass zOrd q pi)| /
      estUnqueriedMass (occupancyProb n M (codewordList y C zOrd q).card q)
        (ambientTailMass zOrd q pi) ≤ ε) :
    let S := queriedCodebookMass y C zOrd q pi
    let U := unqueriedCodebookMass y C zOrd q pi
    let Uhat := estUnqueriedMass (occupancyProb n M (codewordList y C zOrd q).card q)
      (ambientTailMass zOrd q pi)
    |trueMissingListProb S U - estMissingListProb S Uhat| ≤
        ε * Uhat * S / ((S + (1 - ε) * Uhat) * (S + Uhat)) ∧
      ∀ η : ℝ, estMissingListProb S Uhat ≤ η →
        trueMissingListProb S U ≤ (1 + ε) * η / (1 + ε * η) := by
  have hS : 0 ≤ queriedCodebookMass y C zOrd q pi := queriedCodebookMass_nonneg y C zOrd q hpi
  exact ⟨(abs_trueMissingListProb_sub_estMissingListProb_le hS hUhat hε0 hε1 herr).2.2.2,
    fun η hstop ↦
      (trueMissingListProb_le_of_estMissingListProb_le hS hUhat hε0 hε1 herr hstop).2.2⟩

/-- Bayesian codebook-posterior form of `tail_calibrated_reliability`: when `pi = ambientPosterior
lam` for nonnegative likelihood weights `lam` with `ambientPartition lam ≠ 0`, the stopping rule
`estMissingListProb ≤ η` bounds the exact missing-list probability
`∑ c ∈ C \ codewordList y C zOrd q, codebookAPP C y lam c` by `(1 + ε) * η / (1 + ε * η)`. -/
theorem tail_calibrated_reliability_codebookAPP {n : ℕ} (y : Fin n → ZMod 2)
    (C : Finset (Fin n → ZMod 2)) (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) (M q : ℕ)
    {lam : (Fin n → ZMod 2) → ℝ} (hlam : ∀ z, 0 ≤ lam z) (hZ : ambientPartition lam ≠ 0)
    {ε η : ℝ}
    (hUhat : 0 < estUnqueriedMass (occupancyProb n M (codewordList y C zOrd q).card q)
      (ambientTailMass zOrd q (ambientPosterior lam)))
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (herr : |unqueriedCodebookMass y C zOrd q (ambientPosterior lam) -
        estUnqueriedMass (occupancyProb n M (codewordList y C zOrd q).card q)
          (ambientTailMass zOrd q (ambientPosterior lam))| /
      estUnqueriedMass (occupancyProb n M (codewordList y C zOrd q).card q)
        (ambientTailMass zOrd q (ambientPosterior lam)) ≤ ε)
    (hstop : estMissingListProb (queriedCodebookMass y C zOrd q (ambientPosterior lam))
      (estUnqueriedMass (occupancyProb n M (codewordList y C zOrd q).card q)
        (ambientTailMass zOrd q (ambientPosterior lam))) ≤ η) :
    ∑ c ∈ C \ codewordList y C zOrd q, codebookAPP C y lam c ≤ (1 + ε) * η / (1 + ε * η) := by
  rw [sum_compl_codewordList_codebookAPP_eq_trueMissingListProb C y zOrd q hZ]
  exact (tail_calibrated_reliability y C zOrd M q (ambientPosterior_nonneg hlam)
    hUhat hε0 hε1 herr).2 η hstop

/-- Connection to `tailCalibratedStop`: whenever `tailCalibratedStop y C zOrd M pi η qMax < qMax`
(so the decoder stops via the calibrated missing-list criterion before exhausting `qMax`) and the
unqueried-mass estimate at `qStar = tailCalibratedStop y C zOrd M pi η qMax` has relative error at
most `ε ∈ (0, 1)`, the returned list at `qStar` is nonempty and its true missing-list probability
satisfies `trueMissingListProb S_{qStar} U_{qStar} ≤ (1 + ε) * η / (1 + ε * η)`. -/
theorem tail_calibrated_stop_reliability_of_lt_qMax {n : ℕ} {y : Fin n → ZMod 2}
    {C : Finset (Fin n → ZMod 2)} {zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)}
    {M : ℕ} {pi : (Fin n → ZMod 2) → ℝ} (hpi : ∀ z, 0 ≤ pi z) {η : ℝ} {qMax : ℕ}
    (hlt : tailCalibratedStop y C zOrd M pi η qMax < qMax) {ε : ℝ}
    (hUhat : 0 < estUnqueriedMassAt y C zOrd M pi (tailCalibratedStop y C zOrd M pi η qMax))
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (herr : |unqueriedCodebookMass y C zOrd (tailCalibratedStop y C zOrd M pi η qMax) pi -
        estUnqueriedMassAt y C zOrd M pi (tailCalibratedStop y C zOrd M pi η qMax)| /
      estUnqueriedMassAt y C zOrd M pi (tailCalibratedStop y C zOrd M pi η qMax) ≤ ε) :
    let qStar := tailCalibratedStop y C zOrd M pi η qMax
    (codewordList y C zOrd qStar).Nonempty ∧
      trueMissingListProb (queriedCodebookMass y C zOrd qStar pi)
        (unqueriedCodebookMass y C zOrd qStar pi) ≤ (1 + ε) * η / (1 + ε * η) := by
  obtain ⟨hne, _, hstop⟩ := isTailCalibratedStopAt_of_lt_qMax hlt
  rw [estUnqueriedMassAt_def] at hUhat herr hstop
  exact ⟨hne, (tail_calibrated_reliability y C zOrd M _ hpi hUhat hε0 hε1 herr).2 η hstop⟩

end PerturbationBound

/-! ### Concrete intended-domain joint non-vacuity checks -/

section NonVacuity

private def vec3 (b0 b1 b2 : ZMod 2) : Fin 3 → ZMod 2 :=
  fun i ↦ if i.1 = 0 then b0 else if i.1 = 1 then b1 else b2

private def zOrd3Fun (j : Fin 8) : Fin 3 → ZMod 2 :=
  if j.1 = 0 then vec3 0 0 0 else if j.1 = 1 then vec3 1 1 1
  else if j.1 = 2 then vec3 0 0 1 else if j.1 = 3 then vec3 1 0 0
  else if j.1 = 4 then vec3 0 1 1 else if j.1 = 5 then vec3 1 1 0
  else if j.1 = 6 then vec3 0 1 0 else vec3 1 0 1

private def zOrd3Inv (z : Fin 3 → ZMod 2) : Fin 8 :=
  if z = vec3 0 0 0 then 0 else if z = vec3 1 1 1 then 1
  else if z = vec3 0 0 1 then 2 else if z = vec3 1 0 0 then 3
  else if z = vec3 0 1 1 then 4 else if z = vec3 1 1 0 then 5
  else if z = vec3 0 1 0 then 6 else 7

private def zOrd3 : Fin (2 ^ 3) ≃ (Fin 3 → ZMod 2) :=
  ⟨zOrd3Fun, zOrd3Inv, by decide, by decide⟩

private def evenParityCode3 : Finset (Fin 3 → ZMod 2) :=
  Finset.univ.filter fun c : Fin 3 → ZMod 2 ↦ c 0 + c 1 + c 2 = 0

private abbrev markovEnergy3 : (Fin 3 → ZMod 2) → ℝ :=
  firstOrderEnergy (markovAlpha (n := 3) (1 / 5) (2 / 5)) (markovBeta (n := 3) (1 / 5) (2 / 5))
private abbrev markovPi3 : (Fin 3 → ZMod 2) → ℝ := gibbsPosterior markovEnergy3

private lemma stationaryMarkovPMF_vec3 (p01 p10 : ℝ) (b0 b1 b2 : ZMod 2) :
    stationaryMarkovPMF (n := 3) p01 p10 (vec3 b0 b1 b2) =
      stationaryProb p01 p10 b0 *
        (markovTransProb p01 p10 b0 b1 * markovTransProb p01 p10 b1 b2) := by
  rw [stationaryMarkovPMF_def]; split_ifs with h0
  · rw [Fin.prod_univ_two]; rfl
  · omega

private lemma stationaryMarkovPMF_zOrd3 :
    stationaryMarkovPMF (n := 3) (1 / 5) (2 / 5) (zOrd3 0) = 32 / 75 ∧
      stationaryMarkovPMF (n := 3) (1 / 5) (2 / 5) (zOrd3 1) = 9 / 75 ∧
      stationaryMarkovPMF (n := 3) (1 / 5) (2 / 5) (zOrd3 2) = 8 / 75 ∧
      stationaryMarkovPMF (n := 3) (1 / 5) (2 / 5) (zOrd3 3) = 8 / 75 ∧
      stationaryMarkovPMF (n := 3) (1 / 5) (2 / 5) (zOrd3 4) = 6 / 75 ∧
      stationaryMarkovPMF (n := 3) (1 / 5) (2 / 5) (zOrd3 5) = 6 / 75 ∧
      stationaryMarkovPMF (n := 3) (1 / 5) (2 / 5) (zOrd3 6) = 4 / 75 ∧
      stationaryMarkovPMF (n := 3) (1 / 5) (2 / 5) (zOrd3 7) = 2 / 75 := by
  have hv (b0 b1 b2 : ZMod 2) := stationaryMarkovPMF_vec3 (1 / 5) (2 / 5) b0 b1 b2
  refine ⟨by rw [show zOrd3 0 = vec3 0 0 0 from rfl, hv]; simp; norm_num,
    by rw [show zOrd3 1 = vec3 1 1 1 from rfl, hv]; simp; norm_num,
    by rw [show zOrd3 2 = vec3 0 0 1 from rfl, hv]; simp; norm_num,
    by rw [show zOrd3 3 = vec3 1 0 0 from rfl, hv]; simp; norm_num,
    by rw [show zOrd3 4 = vec3 0 1 1 from rfl, hv]; simp; norm_num,
    by rw [show zOrd3 5 = vec3 1 1 0 from rfl, hv]; simp; norm_num,
    by rw [show zOrd3 6 = vec3 0 1 0 from rfl, hv]; simp; norm_num,
    by rw [show zOrd3 7 = vec3 1 0 1 from rfl, hv]; simp; norm_num⟩

private lemma isEnergyOrdered_markovEnergy3 : IsEnergyOrdered markovEnergy3 zOrd3 := by
  rw [isEnergyOrdered_iff]; intro i j hij
  have hexp (u : Fin 3 → ZMod 2) := exp_neg_firstOrderEnergy_markov_eq_stationaryMarkovPMF
    (n := 3) (p01 := 1 / 5) (p10 := 2 / 5) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) u
  suffices hpmf : stationaryMarkovPMF (1 / 5) (2 / 5) (zOrd3 j) ≤
      stationaryMarkovPMF (1 / 5) (2 / 5) (zOrd3 i) by
    have hle : Real.exp (-markovEnergy3 (zOrd3 j)) ≤ Real.exp (-markovEnergy3 (zOrd3 i)) := by
      rw [hexp (zOrd3 j), hexp (zOrd3 i)]; exact hpmf
    exact neg_le_neg_iff.mp (Real.exp_le_exp.mp hle)
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := stationaryMarkovPMF_zOrd3
  fin_cases i <;> fin_cases j <;> simp only [Fin.mk_le_mk] at hij <;> try omega
  all_goals
    first
    | exact le_rfl
    | (simp only [Fin.zero_eta, Fin.mk_one, show (⟨2, by decide⟩ : Fin 8) = 2 from rfl,
          show (⟨3, by decide⟩ : Fin 8) = 3 from rfl, show (⟨4, by decide⟩ : Fin 8) = 4 from rfl,
          show (⟨5, by decide⟩ : Fin 8) = 5 from rfl, show (⟨6, by decide⟩ : Fin 8) = 6 from rfl,
          show (⟨7, by decide⟩ : Fin 8) = 7 from rfl, h0, h1, h2, h3, h4, h5, h6, h7]; norm_num)

/-- Concrete `n = 3` non-vacuity theorem jointly instantiating a rate-`2/3` even-parity codebook
(`1 < C.card < 8`), a burst-favoring stationary binary Markov posterior energy (`p01 = 1/5`,
`p10 = 2/5`), exact energy ordering `zOrd`, nontrivial ML decoding (`mlHitIndex > 0` where a
length-`3` burst beats single-bit flips), and tail-calibrated perturbation/reliability bounds at
`q = 4` with strictly positive `S_4, U_4, Uhat_4`, relative error `1 / 9 ≤ ε < 1`, and
`estMissingListProb ≤ η < 1`. -/
theorem exists_joint_markov_ml_and_reliability_witness :
    ∃ (C : Finset (Fin 3 → ZMod 2)) (hC : C.Nonempty)
      (alpha : Fin 3 → ZMod 2 → ℝ) (beta : Fin 2 → ZMod 2 → ZMod 2 → ℝ)
      (zOrd : Fin (2 ^ 3) ≃ (Fin 3 → ZMod 2)) (r : Fin 3 → ℝ),
      let E := firstOrderEnergy alpha beta
      let y := hardDecisionVec thresholdHardDecision r
      let pi := gibbsPosterior E
      let pCond : (Fin 3 → ℝ) → (Fin 3 → ZMod 2) → ℝ :=
        fun r' c ↦ Real.exp (-E (noiseEffect (hardDecisionVec thresholdHardDecision r') c))
      let S := queriedCodebookMass y C zOrd 4 pi
      let U := unqueriedCodebookMass y C zOrd 4 pi
      let Uhat := estUnqueriedMass (occupancyProb 3 C.card (codewordList y C zOrd 4).card 4)
        (ambientTailMass zOrd 4 pi)
      1 < C.card ∧ C.card < 8 ∧ IsBurstFavoring E 0 2 ∧ IsEnergyOrdered E zOrd ∧
        0 < (mlHitIndex y C hC zOrd).1 ∧
        IsMaxOn (pCond r) (C : Set (Fin 3 → ZMod 2)) (mlDecodedCodeword y C hC zOrd) ∧
        firstListedCodeword y C zOrd (tailCalibratedStop y C zOrd C.card pi (1 / 5) 7) =
          some (mlDecodedCodeword y C hC zOrd) ∧
        0 < S ∧ 0 < U ∧ 0 < Uhat ∧ |U - Uhat| / Uhat ≤ (1 / 8 : ℝ) ∧
        estMissingListProb S Uhat ≤ (1 / 5 : ℝ) ∧
        trueMissingListProb S U ≤
          (1 + (1 / 8 : ℝ)) * (1 / 5 : ℝ) / (1 + (1 / 8 : ℝ) * (1 / 5)) := by
  have hCcard : evenParityCode3.card = 4 := by decide
  have hC : evenParityCode3.Nonempty := Finset.card_pos.mp (by omega)
  let r0 : Fin 3 → ℝ := fun _ ↦ -1
  let y3 := vec3 1 1 1
  refine ⟨evenParityCode3, hC, markovAlpha (n := 3) (1 / 5) (2 / 5),
    markovBeta (n := 3) (1 / 5) (2 / 5), zOrd3, r0, ?_⟩
  dsimp only
  have hml := ml_property_firstOrderEnergy r0 thresholdHardDecision
    (fun r' c ↦ Real.exp
      (-markovEnergy3 (noiseEffect (hardDecisionVec thresholdHardDecision r') c)))
    (markovAlpha (n := 3) (1 / 5) (2 / 5)) (markovBeta (n := 3) (1 / 5) (2 / 5))
    evenParityCode3 hC zOrd3 (fun _ _ ↦ rfl) isEnergyOrdered_markovEnergy3
  have hy : hardDecisionVec thresholdHardDecision r0 = y3 := by
    ext i; fin_cases i <;> simp [hardDecisionVec_apply, thresholdHardDecision_def, r0, y3, vec3]
  have hpi_eq : gibbsPosterior markovEnergy3 = stationaryMarkovPMF (n := 3) (1 / 5) (2 / 5) :=
    gibbsPosterior_markov_eq_stationaryMarkovPMF (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  obtain ⟨h0, h1, h2, h3, _, _, h6, _⟩ := stationaryMarkovPMF_zOrd3
  have hhits4 : hitIndices y3 evenParityCode3 zOrd3 4 = ({1, 2, 3} : Finset (Fin (2 ^ 3))) := by
    ext j; rw [mem_hitIndices_iff]
    simp only [evenParityCode3, Finset.mem_filter, Finset.mem_univ, true_and, noiseEffect_apply]
    fin_cases j <;> decide
  have hhits8 : hitIndices y3 evenParityCode3 zOrd3 (2 ^ 3) =
      ({1, 2, 3, 6} : Finset (Fin (2 ^ 3))) := by
    ext j; rw [mem_hitIndices_iff]
    simp only [evenParityCode3, Finset.mem_filter, Finset.mem_univ, true_and, noiseEffect_apply]
    fin_cases j <;> decide
  have hmlIdx : mlHitIndex y3 evenParityCode3 hC zOrd3 = 1 := by
    rw [mlHitIndex_def]
    have hmin : ({1, 2, 3, 6} : Finset (Fin (2 ^ 3))).min' (by simp) = 1 := by decide
    simpa only [hhits8] using hmin
  have hS : queriedCodebookMass y3 evenParityCode3 zOrd3 4 markovPi3 = 1 / 3 := by
    dsimp only [markovPi3]; rw [queriedCodebookMass_def, hhits4, hpi_eq,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      h1, h2, h3]; norm_num
  have hT : ambientTailMass zOrd3 4 markovPi3 = 6 / 25 := by
    dsimp only [markovPi3]
    rw [ambientTailMass_eq_one_sub zOrd3 4 (sum_gibbsPosterior_eq_one markovEnergy3), hpi_eq]
    have hflt : (∑ j ∈ Finset.univ.filter (fun j : Fin (2 ^ 3) ↦ j.1 < 4),
        stationaryMarkovPMF (1 / 5) (2 / 5) (zOrd3 j)) =
        ∑ j ∈ ({0, 1, 2, 3} : Finset (Fin (2 ^ 3))),
          stationaryMarkovPMF (1 / 5) (2 / 5) (zOrd3 j) :=
      Finset.sum_congr (by ext j; fin_cases j <;> simp) (fun _ _ ↦ rfl)
    rw [hflt, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton, h0, h1, h2, h3]; norm_num
  have hU : unqueriedCodebookMass y3 evenParityCode3 zOrd3 4 markovPi3 = 4 / 75 := by
    have h8 := codebookDenominator_eq_add y3 evenParityCode3 zOrd3 (2 ^ 3) markovPi3
    have huniv8 : Finset.univ \ queriedSet zOrd3 (2 ^ 3) = ∅ := by
      ext z; simp [mem_queriedSet_iff]
    have hU8 : unqueriedCodebookMass y3 evenParityCode3 zOrd3 (2 ^ 3) markovPi3 = 0 := by
      rw [unqueriedCodebookMass_def, huniv8, sum_empty]
    have hS8 : queriedCodebookMass y3 evenParityCode3 zOrd3 (2 ^ 3) markovPi3 = 29 / 75 := by
      dsimp only [markovPi3]; rw [queriedCodebookMass_def, hhits8, hpi_eq,
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton, h1, h2, h3, h6]; norm_num
    have h4 := codebookDenominator_eq_add y3 evenParityCode3 zOrd3 4 markovPi3
    rw [hS8, hU8] at h8; rw [h8, hS] at h4; linarith
  have hLcard : (codewordList y3 evenParityCode3 zOrd3 4).card = 3 := by
    rw [card_codewordList_eq_card_hitIndices, hhits4]; decide
  have hUhat : estUnqueriedMass
      (occupancyProb 3 evenParityCode3.card (codewordList y3 evenParityCode3 zOrd3 4).card 4)
      (ambientTailMass zOrd3 4 markovPi3) = 3 / 50 := by
    rw [estUnqueriedMass_def, occupancyProb_def, hCcard, hLcard, hT]; norm_num
  have herr : |unqueriedCodebookMass y3 evenParityCode3 zOrd3 4 markovPi3 -
      estUnqueriedMass (occupancyProb 3 evenParityCode3.card
        (codewordList y3 evenParityCode3 zOrd3 4).card 4)
        (ambientTailMass zOrd3 4 markovPi3)| /
      estUnqueriedMass (occupancyProb 3 evenParityCode3.card
        (codewordList y3 evenParityCode3 zOrd3 4).card 4)
        (ambientTailMass zOrd3 4 markovPi3) ≤ 1 / 8 := by rw [hU, hUhat]; norm_num
  have hstop : estMissingListProb (queriedCodebookMass y3 evenParityCode3 zOrd3 4 markovPi3)
      (estUnqueriedMass (occupancyProb 3 evenParityCode3.card
        (codewordList y3 evenParityCode3 zOrd3 4).card 4)
        (ambientTailMass zOrd3 4 markovPi3)) ≤ 1 / 5 := by
    rw [estMissingListProb_def, hS, hUhat]; norm_num
  have hrel := tail_calibrated_reliability y3 evenParityCode3 zOrd3 evenParityCode3.card 4
    (gibbsPosterior_nonneg markovEnergy3) (by rw [hUhat]; norm_num) (by norm_num)
    (by norm_num) herr
  have hmax : IsMaxOn (fun c ↦ Real.exp (-markovEnergy3 (noiseEffect y3 c)))
      (evenParityCode3 : Set (Fin 3 → ZMod 2))
      (mlDecodedCodeword y3 evenParityCode3 hC zOrd3) := by
    have hmax0 := hml.2; rw [hy] at hmax0; exact hmax0
  dsimp only [markovPi3] at hS hU hUhat herr hstop hrel
  rw [hy]
  exact ⟨by omega, by omega,
    isBurstFavoring_markov_of_add_lt_one (by norm_num) (by norm_num) (by norm_num)
      (by decide) (by decide),
    isEnergyOrdered_markovEnergy3, by rw [hmlIdx]; decide, hmax,
    firstListedCodeword_tailCalibratedStop_eq_mlDecodedCodeword y3 evenParityCode3 hC zOrd3
      evenParityCode3.card markovPi3 (1 / 5) (qMax := 7) (by rw [hmlIdx]; decide),
    by rw [hS]; norm_num, by rw [hU]; norm_num, by rw [hUhat]; norm_num,
    herr, hstop, hrel.2 (1 / 5) hstop⟩

end NonVacuity

end Papers.arxiv_2608_04068
