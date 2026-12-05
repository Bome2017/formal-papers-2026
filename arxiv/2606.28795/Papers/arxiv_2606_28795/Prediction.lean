module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li-Chun Zhang, Siu-Ming Tam, Luis
   Sanguiao-Sande, Wesley Yung, Anders Holmberg, "On design-unbiased algorithmic Machine
   Learning", arXiv:2606.28795 (v1), https://arxiv.org/abs/2606.28795v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_28795.Defs
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Design-Unbiased Prediction and Representative Training

This module formalizes Section 2 and Appendix A.1–A.5 of Zhang, Tam, Sanguiao-Sande, Yung, and
Holmberg (`arXiv:2606.28795v1`), establishing:
- the `pq`-design factorization `\eqref{pq}` and inclusion probability decompositions;
- necessary and sufficient conditions for representative training across all predictors
  `\eqref{RT:all}` and for a fixed predictor via conditional zero covariance `\eqref{RT:given}`
  (Lemma 1);
- explicit `PQDesign` constructions and representative training proofs for the SRS-SRS design
  (Corollary 1), the four-unit example (Example 1), and the
  Poisson-Bernoulli design (Corollary 2);
- out-of-sample `pq`-unbiasedness under `q`-benchmarking (Proposition 1, and
  Corollary 3) and exact `p`-unbiasedness of the OOB-tuned SRB predictor
  (Proposition 2, and Corollary 4).

## Main declarations

- `Papers.arxiv_2606_28795.PQDesign.jointProb_eq_marginalF_mul_condF`: Factorization `\eqref{pq}`.
- `Papers.arxiv_2606_28795.isRepresentativeTraining_forall_iff`: Universal representative
  training criterion `\eqref{RT:all}` (Lemma 1, first part).
- `Papers.arxiv_2606_28795.isRepresentativeTraining_iff_cov_zero`: Zero-covariance criterion
  `\eqref{RT:given}` (Lemma 1, second part).
- `Papers.arxiv_2606_28795.srsSrsDesign`: SRS-SRS two-stage `pq`-design and Corollary 1
  (`srsSrsDesign_satisfiesRTAll`).
- `Papers.arxiv_2606_28795.poissonBernoulliDesign`: Poisson-Bernoulli two-stage `pq`-design and
  Corollary 2 (`poissonBernoulliDesign_satisfiesRTAll`).
- `Papers.arxiv_2606_28795.isPQUnbiased_of_qBenchmarking`: Proposition 1.
- `Papers.arxiv_2606_28795.oobTunedPredictor_isPUnbiased`: Proposition 2.
- `Papers.arxiv_2606_28795.srsSrsDesign_oobTunedShift_eq`: Corollary 4.

## Source correspondence

- `designUnbiasML.tex` (`arXiv:2606.28795v1`), Section 2
  (lines 79–220) and Appendix A.1–A.5 (lines 524–594).

## Formalization Notes

In Propositions 1 and 2 (`\label{OOB}` and `\label{prop:OOB-tuned}`), the paper writes
`q_{2i} := \Pr(i \in s_2 \mid i \in s)` for the conditional OOB probability given sample `s`,
implicitly assuming homogeneity across samples `s \ni i` with `p(s) > 0`, i.e.,
`\Pr(i \in s_2 \mid s) = \Pr(i \in s_2 \mid i \in s)`. We include this exact homogeneity
hypothesis explicitly in `isPQUnbiased_of_qBenchmarking` and `oobTunedPredictor_isPUnbiased`.
-/

public section

open Finset

namespace Papers.arxiv_2606_28795

/-! ### Private Finset Summation Helpers -/

private lemma sum_powerset_eq_sum_univ_of_not_subset {U : Type*} [Fintype U]
    (s : Finset U) (g : Finset U → ℝ) (hg : ∀ s₁, ¬ s₁ ⊆ s → g s₁ = 0) :
    ∑ s₁ ∈ s.powerset, g s₁ = ∑ s₁ : Finset U, g s₁ := by
  classical
  refine Finset.sum_subset (Finset.subset_univ _) fun s₁ _ hs₁ ↦ ?_
  rw [Finset.mem_powerset] at hs₁; exact hg s₁ hs₁

private lemma sum_mem_add_sum_sdiff_univ {U : Type*} [Fintype U] [DecidableEq U]
    (s : Finset U) (f : U → ℝ) :
    ∑ i ∈ s, f i + ∑ i ∈ Finset.univ \ s, f i = ∑ i : U, f i := by
  have h := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset U) (fun i ↦ i ∈ s) f
  have h1 : Finset.univ.filter (fun i ↦ i ∈ s) = s := by ext i; simp
  have h2 : Finset.univ.filter (fun i ↦ i ∉ s) = Finset.univ \ s := by ext i; simp
  rwa [h1, h2] at h

private lemma sum_sdiff_eq_sum_ite {U : Type*} [DecidableEq U]
    (s s₁ : Finset U) (g : U → ℝ) :
    ∑ i ∈ s \ s₁, g i = ∑ i ∈ s, if i ∈ s \ s₁ then g i else 0 := by
  rw [← Finset.sum_filter]; congr 1; ext i; simp only [Finset.mem_sdiff, Finset.mem_filter]; tauto

private lemma univ_sdiff_union_eq_sdiff_sdiff {U : Type*} [Fintype U] [DecidableEq U]
    (A t : Finset U) :
    Finset.univ \ (A ∪ t) = (Finset.univ \ A) \ t := by
  ext j; simp

/-! ### 1. Factorization `\eqref{pq}` and inclusion identities -/

namespace PQDesign

variable {U : Type*} [Fintype U] [DecidableEq U] (d : PQDesign U)

private lemma sum_powerset_ite_jointProb (s : Finset U) (P : Finset U → Prop) [DecidablePred P]
    (f : Finset U → Finset U → ℝ) :
    (∑ s₁ ∈ s.powerset, if P s₁ then d.jointProb s₁ s * f s₁ s else 0) =
      ∑ s₁ : Finset U, if P s₁ then d.jointProb s₁ s * f s₁ s else 0 :=
  sum_powerset_eq_sum_univ_of_not_subset s _ fun s₁ hs₁ ↦ by
    simp [d.jointProb_eq_zero_of_not_subset hs₁]

/-- Factorization `\eqref{pq}` of the joint `pq`-design probability into marginal `f(s₁)` and
conditional `f(s | s₁)`. -/
theorem jointProb_eq_marginalF_mul_condF (s₁ s : Finset U) :
    d.jointProb s₁ s = d.marginalF s₁ * d.condF s s₁ := by
  rw [condF_def]; split_ifs with hf
  · rw [mul_zero]
    have hsum : ∑ s' : Finset U, d.jointProb s₁ s' = 0 := by simpa [marginalF_def] using hf
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun s' _ ↦ d.jointProb_nonneg s₁ s')).mp hsum s
      (Finset.mem_univ s)
  · exact (mul_div_cancel₀ _ hf).symm

/-- Total marginal probability mass `∑ s₁, f(s₁)` equals `1`. -/
theorem sum_marginalF_eq_one : ∑ s₁ : Finset U, d.marginalF s₁ = 1 := by
  simp only [marginalF_def, jointProb_def]; rw [Finset.sum_comm]
  have hinner : ∀ s : Finset U, (∑ s₁ : Finset U, d.q s s₁ * d.p s) = d.p s := fun s ↦ by
    rw [← Finset.sum_mul]
    rcases eq_or_lt_of_le (d.p_nonneg s) with hp0 | hppos
    · simp [← hp0]
    · rw [← sum_powerset_eq_sum_univ_of_not_subset s (d.q s) (d.q_eq_zero_of_not_subset s),
        d.sum_q_eq_one s hppos, one_mul]
  simp_rw [hinner]; exact d.sum_p_eq_one

/-- First-order inclusion probability decomposes as `π_i = Pr(i ∈ s₁) + Pr(i ∈ s₂)`. -/
theorem inclusionProbP_eq_inclusionProbS1_add_probOOB (i : U) :
    d.inclusionProbP i = d.inclusionProbS1 i + d.probOOB i := by
  have hs1 : d.inclusionProbS1 i =
      ∑ s : Finset U, ∑ s₁ ∈ s.powerset, if i ∈ s₁ then d.jointProb s₁ s else 0 := by
    rw [inclusionProbS1_def, Finset.sum_filter]
    have hpush : (∑ s₁ : Finset U, if i ∈ s₁ then d.marginalF s₁ else 0) =
        ∑ s₁ : Finset U, ∑ s : Finset U, if i ∈ s₁ then d.jointProb s₁ s else 0 :=
      Finset.sum_congr rfl fun s₁ _ ↦ by rw [marginalF_def]; split_ifs <;> simp
    rw [hpush, Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simpa only [mul_one] using
      (d.sum_powerset_ite_jointProb s (fun s₁ ↦ i ∈ s₁) (fun _ _ ↦ 1)).symm
  rw [hs1, probOOB_def, ← Finset.sum_add_distrib]
  have hterm : ∀ s : Finset U,
      ((∑ s₁ ∈ s.powerset, if i ∈ s₁ then d.jointProb s₁ s else 0) +
        ∑ s₁ ∈ s.powerset, if i ∈ s \ s₁ then d.jointProb s₁ s else 0) =
      if i ∈ s then d.p s else 0 := fun s ↦ by
    rw [← Finset.sum_add_distrib]
    have hsplit : ∀ s₁ ∈ s.powerset,
        ((if i ∈ s₁ then d.jointProb s₁ s else 0) +
          if i ∈ s \ s₁ then d.jointProb s₁ s else 0) =
        if i ∈ s then d.jointProb s₁ s else 0 := fun s₁ hs₁ ↦ by
      rw [Finset.mem_powerset] at hs₁
      by_cases his : i ∈ s
      · by_cases his₁ : i ∈ s₁
        · simp [his, his₁]
        · have hin : i ∈ s \ s₁ := Finset.mem_sdiff.mpr ⟨his, his₁⟩; simp [his, his₁, hin]
      · have his₁ : i ∉ s₁ := fun h ↦ his (hs₁ h)
        have hnot : i ∉ s \ s₁ := fun h ↦ his (Finset.mem_sdiff.mp h).1
        simp [his, his₁, hnot]
    rw [Finset.sum_congr rfl hsplit]
    by_cases his : i ∈ s
    · simp only [his, ↓reduceIte, jointProb_def, ← Finset.sum_mul]
      rcases eq_or_lt_of_le (d.p_nonneg s) with hp0 | hppos
      · simp [← hp0]
      · rw [d.sum_q_eq_one s hppos, one_mul]
    · simp [his]
  simp_rw [hterm, ← Finset.sum_filter, inclusionProbP_def]

/-- Probability `Pr(i ∉ s₁)` equals `1 - Pr(i ∈ s₁)`. -/
theorem probNotS1_eq_one_sub (i : U) : d.probNotS1 i = 1 - d.inclusionProbS1 i := by
  have hsum := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Finset U))
    (fun s₁ ↦ i ∈ s₁) d.marginalF
  rw [d.sum_marginalF_eq_one, ← inclusionProbS1_def, ← probNotS1_def] at hsum; linarith

/-- Training-set inclusion probability `Pr(i ∈ s₁)` is strictly less than `π_i`. -/
theorem inclusionProbS1_lt_inclusionProbP (i : U) :
    d.inclusionProbS1 i < d.inclusionProbP i := by
  linarith [d.inclusionProbP_eq_inclusionProbS1_add_probOOB i, d.probOOB_pos' i]

/-- Training-set inclusion probability `Pr(i ∈ s₁)` is strictly less than `1`. -/
theorem inclusionProbS1_lt_one (i : U) : d.inclusionProbS1 i < 1 :=
  lt_trans (d.inclusionProbS1_lt_inclusionProbP i) (d.inclusionProbP_lt_one i)

/-- Probability `Pr(i ∉ s₁)` that unit `i` is outside the training set is strictly positive. -/
theorem probNotS1_pos (i : U) : 0 < d.probNotS1 i := by
  rw [probNotS1_eq_one_sub]; linarith [d.inclusionProbS1_lt_one i]

/-- Conditional OOB inclusion probability `π_{2i}(s₁)` vanishes whenever `i ∈ s₁`. -/
theorem condInclusionOOB_eq_zero_of_mem {i : U} {s₁ : Finset U} (hi : i ∈ s₁) :
    d.condInclusionOOB i s₁ = 0 := by
  rw [condInclusionOOB_def]; split_ifs with hf
  · rfl
  · simp [hi]

/-- Conditional OOB inclusion probability `π_{2i}(s₁)` is nonnegative. -/
theorem condInclusionOOB_nonneg (i : U) (s₁ : Finset U) : 0 ≤ d.condInclusionOOB i s₁ := by
  rw [condInclusionOOB_def]; split_ifs with hf
  · exact le_rfl
  · refine div_nonneg (Finset.sum_nonneg fun s _ ↦ ?_) (d.marginalF_nonneg s₁)
    split_ifs
    · exact d.jointProb_nonneg s₁ s
    · exact le_rfl

/-- `f(s₁) * π_{2i}(s₁)` equals the joint probability `∑ s, 1_{i ∈ s \ s₁} q(s₁ | s) p(s)`. -/
theorem marginalF_mul_condInclusionOOB (i : U) (s₁ : Finset U) :
    d.marginalF s₁ * d.condInclusionOOB i s₁ =
      ∑ s : Finset U, if i ∈ s \ s₁ then d.jointProb s₁ s else 0 := by
  rw [condInclusionOOB_def]; split_ifs with hf
  · rw [mul_zero]; symm; refine Finset.sum_eq_zero fun s _ ↦ ?_; split_ifs
    · have hsum : ∑ s' : Finset U, d.jointProb s₁ s' = 0 := by simpa [marginalF_def] using hf
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun s' _ ↦ d.jointProb_nonneg s₁ s')).mp hsum s
        (Finset.mem_univ s)
    · rfl
  · exact mul_div_cancel₀ _ hf

/-- Law of total probability for OOB inclusion:
`Pr(i ∈ s₂) = ∑_{s₁ ∌ i} f(s₁) π_{2i}(s₁)`. -/
theorem probOOB_eq_sum_condInclusionOOB (i : U) :
    d.probOOB i =
      ∑ s₁ ∈ Finset.univ.filter (fun s₁ ↦ i ∉ s₁),
        d.marginalF s₁ * d.condInclusionOOB i s₁ := by
  rw [probOOB_def]
  simp_rw [fun s ↦ by simpa only [mul_one] using
    d.sum_powerset_ite_jointProb s (fun s₁ ↦ i ∈ s \ s₁) (fun _ _ ↦ 1)]
  rw [Finset.sum_comm, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
  by_cases his₁ : i ∈ s₁
  · simp [his₁]
  · simp [his₁, d.marginalF_mul_condInclusionOOB i s₁]

/-- Conditional expectation `E_{pq}[h(s₁) | i ∈ s₂]` expanded over training sets `s₁ ∌ i`. -/
theorem condExpectPQGivenOOB_eq_sum (i : U) (h : Finset U → ℝ) :
    d.condExpectPQGivenOOB i (fun s₁ _ ↦ h s₁) =
      (∑ s₁ ∈ Finset.univ.filter (fun s₁ ↦ i ∉ s₁),
          h s₁ * d.marginalF s₁ * d.condInclusionOOB i s₁) /
        (d.inclusionProbP i - d.inclusionProbS1 i) := by
  rw [condExpectPQGivenOOB_def]
  have hden : d.probOOB i = d.inclusionProbP i - d.inclusionProbS1 i := by
    linarith [d.inclusionProbP_eq_inclusionProbS1_add_probOOB i]
  rw [hden]; congr 1
  simp_rw [d.sum_powerset_ite_jointProb _ (fun s₁ ↦ i ∈ _ \ s₁) (fun s₁ _ ↦ h s₁)]
  rw [Finset.sum_comm, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
  by_cases his₁ : i ∈ s₁
  · simp [his₁]
  · simp only [his₁, not_false_eq_true, ↓reduceIte]
    have hfactor : (∑ s : Finset U, if i ∈ s \ s₁ then d.jointProb s₁ s * h s₁ else 0) =
        h s₁ * ∑ s : Finset U, if i ∈ s \ s₁ then d.jointProb s₁ s else 0 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ ↦ by split_ifs <;> ring
    rw [hfactor, ← d.marginalF_mul_condInclusionOOB i s₁]; ring

/-- Conditional expectation `E_{pq}[h(s₁) | i ∉ s]` expanded over training sets `s₁ ∌ i`. -/
theorem condExpectPQGivenOut_eq_sum (i : U) (h : Finset U → ℝ) :
    d.condExpectPQGivenOut i (fun s₁ _ ↦ h s₁) =
      (∑ s₁ ∈ Finset.univ.filter (fun s₁ ↦ i ∉ s₁),
          h s₁ * d.marginalF s₁ * (1 - d.condInclusionOOB i s₁)) /
        (1 - d.inclusionProbP i) := by
  rw [condExpectPQGivenOut_def, d.probNotS_eq_one_sub i]; congr 1
  simp_rw [d.sum_powerset_ite_jointProb _ (fun _ ↦ i ∉ _) (fun s₁ _ ↦ h s₁)]
  rw [Finset.sum_comm, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
  by_cases his₁ : i ∈ s₁
  · simp only [his₁, not_true_eq_false, ↓reduceIte]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    by_cases hs₁ : s₁ ⊆ s
    · simp [hs₁ his₁]
    · simp [d.jointProb_eq_zero_of_not_subset hs₁]
  · simp only [his₁, not_false_eq_true, ↓reduceIte]
    have hfactor : (∑ s : Finset U, if i ∉ s then d.jointProb s₁ s * h s₁ else 0) =
        h s₁ * ∑ s : Finset U, if i ∉ s then d.jointProb s₁ s else 0 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ ↦ by split_ifs <;> ring
    have hpart : (∑ s : Finset U, if i ∈ s \ s₁ then d.jointProb s₁ s else 0) +
        (∑ s : Finset U, if i ∉ s then d.jointProb s₁ s else 0) = d.marginalF s₁ := by
      rw [← Finset.sum_add_distrib, marginalF_def]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      by_cases his : i ∈ s
      · have hin : i ∈ s \ s₁ := Finset.mem_sdiff.mpr ⟨his, his₁⟩; simp [his, hin]
      · have hnot : i ∉ s \ s₁ := fun hmem ↦ his (Finset.mem_sdiff.mp hmem).1; simp [his, hnot]
    have hout : (∑ s : Finset U, if i ∉ s then d.jointProb s₁ s else 0) =
        d.marginalF s₁ * (1 - d.condInclusionOOB i s₁) := by
      have hm := d.marginalF_mul_condInclusionOOB i s₁; linarith
    rw [hfactor, hout]; ring

/-- Conditional expectation `E_{s₁}[π_{2i}(s₁) | i ∉ s₁]` equals
`(π_i - Pr(i ∈ s₁)) / (1 - Pr(i ∈ s₁))`. -/
theorem condExpectS1GivenNotS1_condInclusionOOB (i : U) :
    d.condExpectS1GivenNotS1 i (fun s₁ ↦ d.condInclusionOOB i s₁) =
      (d.inclusionProbP i - d.inclusionProbS1 i) / (1 - d.inclusionProbS1 i) := by
  rw [condExpectS1GivenNotS1_def, ← Finset.sum_filter, ← d.probOOB_eq_sum_condInclusionOOB i,
    d.probNotS1_eq_one_sub i]
  have hnum : d.probOOB i = d.inclusionProbP i - d.inclusionProbS1 i := by
    linarith [d.inclusionProbP_eq_inclusionProbS1_add_probOOB i]
  rw [hnum]

end PQDesign

/-! ### 2. Representative training criteria (Lemma 1) -/

section RepresentativeTraining

variable {U X : Type*} [Fintype U] [DecidableEq U]

/-- Intermediate identity `\eqref{eq:tmp}` in the proof of Lemma 1:
representative training holds for `μ` iff for every `i ∈ U`,
`∑_{s₁ ∌ i} μ(x_i, s₁) f(s₁) π_{2i}(s₁) (1 - Pr(i ∈ s₁)) / (π_i - Pr(i ∈ s₁))` equals
`∑_{s₁ ∌ i} μ(x_i, s₁) f(s₁)`. -/
theorem isRepresentativeTraining_iff_sum_eq (d : PQDesign U) (x : U → X) (μ : X → Finset U → ℝ) :
    IsRepresentativeTraining d x μ ↔
      ∀ i : U,
        (∑ s₁ ∈ Finset.univ.filter (fun s₁ ↦ i ∉ s₁),
            μ (x i) s₁ * d.marginalF s₁ * d.condInclusionOOB i s₁ *
              ((1 - d.inclusionProbS1 i) / (d.inclusionProbP i - d.inclusionProbS1 i))) =
          ∑ s₁ ∈ Finset.univ.filter (fun s₁ ↦ i ∉ s₁), μ (x i) s₁ * d.marginalF s₁ := by
  rw [isRepresentativeTraining_def]
  refine forall_congr' fun i ↦ ?_
  rw [d.condExpectPQGivenOOB_eq_sum, d.condExpectPQGivenOut_eq_sum]
  set A := ∑ s₁ ∈ Finset.univ.filter (fun s₁ ↦ i ∉ s₁),
    μ (x i) s₁ * d.marginalF s₁ * d.condInclusionOOB i s₁
  set B := ∑ s₁ ∈ Finset.univ.filter (fun s₁ ↦ i ∉ s₁), μ (x i) s₁ * d.marginalF s₁
  have hsub : (∑ s₁ ∈ Finset.univ.filter (fun s₁ ↦ i ∉ s₁),
      μ (x i) s₁ * d.marginalF s₁ * (1 - d.condInclusionOOB i s₁)) = B - A := by
    simp only [A, B, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun s₁ _ ↦ by ring
  rw [hsub, ← Finset.sum_mul, ← mul_div_assoc]
  have hne1 : d.inclusionProbP i - d.inclusionProbS1 i ≠ 0 :=
    ne_of_gt (sub_pos.mpr (d.inclusionProbS1_lt_inclusionProbP i))
  have hne2 : 1 - d.inclusionProbP i ≠ 0 := ne_of_gt (sub_pos.mpr (d.inclusionProbP_lt_one i))
  rw [div_eq_div_iff hne1 hne2, div_eq_iff hne1]
  constructor <;> intro h <;> linarith

/-- **Lemma 1 (`\label{RT:lemma}`, part 1)**: A well-defined `pq`-design yields representative
training for all possible predictors `μ` if and only if `\eqref{RT:all}` (`SatisfiesRTAll d`)
holds. -/
theorem isRepresentativeTraining_forall_iff (d : PQDesign U) (x : U → X) :
    (∀ μ : X → Finset U → ℝ, IsRepresentativeTraining d x μ) ↔ SatisfiesRTAll d := by
  rw [satisfiesRTAll_def]
  constructor
  · intro hall i s₀ hf
    by_cases his₀ : i ∈ s₀
    · simp [his₀, d.condInclusionOOB_eq_zero_of_mem his₀]
    · simp only [his₀, not_false_eq_true, ↓reduceIte]
      let μ₀ : X → Finset U → ℝ := fun _ s₁ ↦ if s₁ = s₀ then 1 else 0
      have hrt := (isRepresentativeTraining_iff_sum_eq d x μ₀).mp (hall μ₀) i
      have hs₀mem : s₀ ∈ Finset.univ.filter (fun s₁ ↦ i ∉ s₁) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ s₀, his₀⟩
      have hlhs : (∑ s₁ ∈ Finset.univ.filter (fun s₁ ↦ i ∉ s₁),
          μ₀ (x i) s₁ * d.marginalF s₁ * d.condInclusionOOB i s₁ *
            ((1 - d.inclusionProbS1 i) / (d.inclusionProbP i - d.inclusionProbS1 i))) =
          d.marginalF s₀ * d.condInclusionOOB i s₀ *
            ((1 - d.inclusionProbS1 i) / (d.inclusionProbP i - d.inclusionProbS1 i)) := by
        rw [Finset.sum_eq_single s₀]
        · simp [μ₀]
        · intro s₁ _ hne; simp [μ₀, hne]
        · intro hnot; exact (hnot hs₀mem).elim
      have hrhs : (∑ s₁ ∈ Finset.univ.filter (fun s₁ ↦ i ∉ s₁),
          μ₀ (x i) s₁ * d.marginalF s₁) = d.marginalF s₀ := by
        rw [Finset.sum_eq_single s₀]
        · simp [μ₀]
        · intro s₁ _ hne; simp [μ₀, hne]
        · intro hnot; exact (hnot hs₀mem).elim
      rw [hlhs, hrhs] at hrt
      have hne1 : d.inclusionProbP i - d.inclusionProbS1 i ≠ 0 :=
        ne_of_gt (sub_pos.mpr (d.inclusionProbS1_lt_inclusionProbP i))
      have hne2 : 1 - d.inclusionProbS1 i ≠ 0 := ne_of_gt (sub_pos.mpr (d.inclusionProbS1_lt_one i))
      have hcancel : d.condInclusionOOB i s₀ *
          ((1 - d.inclusionProbS1 i) / (d.inclusionProbP i - d.inclusionProbS1 i)) = 1 :=
        mul_left_cancel₀ hf (by simpa [mul_assoc] using hrt)
      rw [← mul_div_assoc, div_eq_iff hne1] at hcancel; rw [eq_div_iff hne2]; linarith
  · intro hrtall μ; rw [isRepresentativeTraining_iff_sum_eq]; intro i
    refine Finset.sum_congr rfl fun s₁ hs₁ ↦ ?_
    have his₁ : i ∉ s₁ := (Finset.mem_filter.mp hs₁).2
    rcases eq_or_ne (d.marginalF s₁) 0 with hf0 | hfne
    · simp [hf0]
    · have hpi2 := hrtall i s₁ hfne
      simp only [his₁, not_false_eq_true, ↓reduceIte] at hpi2; rw [hpi2]
      have hne1 : d.inclusionProbP i - d.inclusionProbS1 i ≠ 0 :=
        ne_of_gt (sub_pos.mpr (d.inclusionProbS1_lt_inclusionProbP i))
      have hne2 : 1 - d.inclusionProbS1 i ≠ 0 := ne_of_gt (sub_pos.mpr (d.inclusionProbS1_lt_one i))
      field_simp [hne1, hne2]

/-- Specialization of `isRepresentativeTraining_forall_iff` to predictors indexed directly by
training sets `Finset U → ℝ`. -/
theorem isRepresentativeTraining_forall_id_iff (d : PQDesign U) :
    (∀ μ : Finset U → ℝ, IsRepresentativeTraining d id (fun _ s₁ ↦ μ s₁)) ↔
      SatisfiesRTAll d := by
  constructor
  · intro hall
    refine (isRepresentativeTraining_forall_iff d id).mp fun μ ↦ ?_
    rw [isRepresentativeTraining_def]; exact fun i ↦ hall (fun s₁ ↦ μ i s₁) i
  · intro hrtall μ; exact (isRepresentativeTraining_forall_iff d id).mpr hrtall (fun _ s₁ ↦ μ s₁)

/-- **Lemma 1 (`\label{RT:lemma}`, part 2)**: A well-defined `pq`-design yields representative
training for a given predictor `μ` if and only if `\eqref{RT:given}` holds:
`Cov_{s₁}(μ(x_i, s₁), π_{2i}(s₁) | i ∉ s₁) = 0` for all `i ∈ U`. -/
theorem isRepresentativeTraining_iff_cov_zero (d : PQDesign U) (x : U → X) (μ : X → Finset U → ℝ) :
    IsRepresentativeTraining d x μ ↔
      ∀ i : U,
        d.condExpectS1GivenNotS1 i (fun s₁ ↦ μ (x i) s₁ * d.condInclusionOOB i s₁) =
          d.condExpectS1GivenNotS1 i (fun s₁ ↦ μ (x i) s₁) *
            d.condExpectS1GivenNotS1 i (fun s₁ ↦ d.condInclusionOOB i s₁) := by
  rw [isRepresentativeTraining_iff_sum_eq]
  refine forall_congr' fun i ↦ ?_
  rw [d.condExpectS1GivenNotS1_condInclusionOOB i, PQDesign.condExpectS1GivenNotS1_def,
    PQDesign.condExpectS1GivenNotS1_def, d.probNotS1_eq_one_sub i, ← Finset.sum_filter,
    ← Finset.sum_filter]
  set A := ∑ s₁ ∈ Finset.univ.filter (fun s₁ ↦ i ∉ s₁),
    μ (x i) s₁ * d.marginalF s₁ * d.condInclusionOOB i s₁
  set B := ∑ s₁ ∈ Finset.univ.filter (fun s₁ ↦ i ∉ s₁), μ (x i) s₁ * d.marginalF s₁
  have hA : (∑ s₁ ∈ Finset.univ.filter (fun s₁ ↦ i ∉ s₁),
      d.marginalF s₁ * (μ (x i) s₁ * d.condInclusionOOB i s₁)) = A :=
    Finset.sum_congr rfl fun s₁ _ ↦ by ring
  have hB : (∑ s₁ ∈ Finset.univ.filter (fun s₁ ↦ i ∉ s₁),
      d.marginalF s₁ * μ (x i) s₁) = B :=
    Finset.sum_congr rfl fun s₁ _ ↦ by ring
  rw [hA, hB, ← Finset.sum_mul, ← mul_div_assoc]
  have hne1 : d.inclusionProbP i - d.inclusionProbS1 i ≠ 0 :=
    ne_of_gt (sub_pos.mpr (d.inclusionProbS1_lt_inclusionProbP i))
  have hne2 : 1 - d.inclusionProbS1 i ≠ 0 := ne_of_gt (sub_pos.mpr (d.inclusionProbS1_lt_one i))
  rw [div_eq_iff hne1]
  constructor
  · intro h; field_simp [hne2]; linarith
  · intro h; field_simp [hne2] at h; linarith

/-- Universal inclusion `\eqref{RT:all}` implies representative training for every predictor. -/
theorem SatisfiesRTAll.isRepresentativeTraining {d : PQDesign U} (h : SatisfiesRTAll d)
    (x : U → X) (μ : X → Finset U → ℝ) :
    IsRepresentativeTraining d x μ :=
  (isRepresentativeTraining_forall_iff d x).mpr h μ

end RepresentativeTraining

/-! ### 3. SRS-SRS `pq`-design and Corollary 1 -/

section SRSSRS

/-- Number of subsets of `A` of cardinality `n` containing a fixed subset `s₁ ⊆ A` equals
`(#A - #s₁).choose (n - #s₁)`. -/
private theorem card_filter_powersetCard_subset {U : Type*} [DecidableEq U]
    {A s₁ : Finset U} (hs₁ : s₁ ⊆ A) {n : ℕ} (hn : #s₁ ≤ n) :
    #{s ∈ A.powersetCard n | s₁ ⊆ s} = (#A - #s₁).choose (n - #s₁) := by
  have hcard : #{s ∈ A.powersetCard n | s₁ ⊆ s} = #((A \ s₁).powersetCard (n - #s₁)) := by
    refine Finset.card_bij (fun s _ ↦ s \ s₁) ?_ ?_ ?_
    · intro s hs
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hs; rw [Finset.mem_powersetCard]
      exact ⟨Finset.sdiff_subset_sdiff hs.1.1 (Finset.Subset.refl s₁),
        by rw [Finset.card_sdiff_of_subset hs.2, hs.1.2]⟩
    · intro s hs t ht heq
      rw [Finset.mem_filter] at hs ht
      rw [← Finset.union_sdiff_of_subset hs.2, ← Finset.union_sdiff_of_subset ht.2, heq]
    · intro t ht
      rw [Finset.mem_powersetCard] at ht
      have hdisj : Disjoint s₁ t := Finset.disjoint_left.mpr fun a ha hat ↦
        (Finset.mem_sdiff.mp (ht.1 hat)).2 ha
      refine ⟨s₁ ∪ t, ?_, Finset.union_sdiff_cancel_left hdisj⟩
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      exact ⟨⟨Finset.union_subset hs₁ (ht.1.trans Finset.sdiff_subset),
        by rw [Finset.card_union_of_disjoint hdisj, ht.2, Nat.add_sub_of_le hn]⟩,
        Finset.subset_union_left⟩
  rw [hcard, Finset.card_powersetCard, Finset.card_sdiff_of_subset hs₁]

/-- Number of subsets of `A` of cardinality `n` avoiding a fixed element `i ∈ A` equals
`(#A - 1).choose n`. -/
private theorem card_filter_powersetCard_not_mem {U : Type*} [DecidableEq U]
    {A : Finset U} {i : U} (hi : i ∈ A) (n : ℕ) :
    #{s ∈ A.powersetCard n | i ∉ s} = (#A - 1).choose n := by
  have heq : {s ∈ A.powersetCard n | i ∉ s} = (A.erase i).powersetCard n := by
    ext s; simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_erase]; tauto
  rw [heq, Finset.card_powersetCard, Finset.card_erase_of_mem hi]

/-- Ratio of binomial coefficients `(M - 1).choose (k - 1) / M.choose k = k / M` in `ℝ` for
`1 ≤ k ≤ M`. -/
private theorem cast_choose_pred_div_choose {M k : ℕ} (hk1 : 1 ≤ k) (hkM : k ≤ M) :
    (((M - 1).choose (k - 1) : ℕ) : ℝ) / ((M.choose k : ℕ) : ℝ) = (k : ℝ) / (M : ℝ) := by
  have hnat : M.choose k * k = (M - 1).choose (k - 1) * M := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : M ≠ 0)
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    simp only [Nat.succ_sub_one]
    calc
      (m + 1).choose (j + 1) * (j + 1) =
          (m.choose j + m.choose (j + 1)) * (j + 1) := by rw [Nat.choose_succ_succ]
      _ = m.choose j * (j + 1) + m.choose (j + 1) * (j + 1) := Nat.add_mul _ _ _
      _ = m.choose j * (j + 1) + m.choose j * (m - j) := by rw [Nat.choose_succ_right_eq]
      _ = m.choose j * ((j + 1) + (m - j)) := (Nat.mul_add _ _ _).symm
      _ = m.choose j * (m + 1) := by congr 1; omega
  have hreal : ((M.choose k : ℕ) : ℝ) * (k : ℝ) = (((M - 1).choose (k - 1) : ℕ) : ℝ) * (M : ℝ) := by
    exact_mod_cast hnat
  rw [div_eq_div_iff (Nat.cast_ne_zero.mpr (ne_of_gt (Nat.choose_pos hkM)))
    (Nat.cast_ne_zero.mpr (by omega))]
  linarith

/-- Ratio of binomial coefficients `(M - 1).choose k / M.choose k = (M - k) / M` in `ℝ` for
`k ≤ M` and `1 ≤ M`. -/
private theorem cast_choose_pred_right_div_choose {M k : ℕ} (hM1 : 1 ≤ M) (hkM : k ≤ M) :
    (((M - 1).choose k : ℕ) : ℝ) / ((M.choose k : ℕ) : ℝ) = ((M - k : ℕ) : ℝ) / (M : ℝ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · simp only [Nat.choose_zero_right, Nat.cast_one, div_one, Nat.sub_zero]
    exact (div_self (Nat.cast_ne_zero.mpr (by omega : M ≠ 0))).symm
  · have hnat : M.choose k * (M - k) = (M - 1).choose k * M := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : M ≠ 0)
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      simp only [Nat.succ_sub_succ_eq_sub]
      calc
        (m + 1).choose (j + 1) * (m - j) =
            (m.choose j + m.choose (j + 1)) * (m - j) := by rw [Nat.choose_succ_succ]
        _ = m.choose j * (m - j) + m.choose (j + 1) * (m - j) := Nat.add_mul _ _ _
        _ = m.choose (j + 1) * (j + 1) + m.choose (j + 1) * (m - j) := by
            rw [← Nat.choose_succ_right_eq]
        _ = m.choose (j + 1) * ((j + 1) + (m - j)) := (Nat.mul_add _ _ _).symm
        _ = m.choose (j + 1) * (m + 1) := by congr 1; omega
    have hreal : ((M.choose k : ℕ) : ℝ) * ((M - k : ℕ) : ℝ) =
        (((M - 1).choose k : ℕ) : ℝ) * (M : ℝ) := by exact_mod_cast hnat
    rw [div_eq_div_iff (Nat.cast_ne_zero.mpr (ne_of_gt (Nat.choose_pos hkM)))
      (Nat.cast_ne_zero.mpr (by omega))]
    linarith

private lemma sum_filter_mem_uniform_powersetCard {U : Type*} [Fintype U] [DecidableEq U]
    (i : U) (m : ℕ) :
    (∑ s ∈ Finset.univ.filter (fun s : Finset U ↦ i ∈ s),
      if #s = m then 1 / ((Fintype.card U).choose m : ℝ) else 0) =
    (#{s ∈ (Finset.univ : Finset U).powersetCard m | ({i} : Finset U) ⊆ s} : ℝ) /
      ((Fintype.card U).choose m : ℝ) := by
  have hfilt : (Finset.univ.filter (fun s : Finset U ↦ i ∈ s)).filter (fun s ↦ #s = m) =
      {s ∈ (Finset.univ : Finset U).powersetCard m | ({i} : Finset U) ⊆ s} := by
    ext s; simp [and_comm]
  have h1 : (∑ s ∈ Finset.univ.filter (fun s : Finset U ↦ i ∈ s),
      if #s = m then (1 : ℝ) else 0) =
      (#{s ∈ (Finset.univ : Finset U).powersetCard m | ({i} : Finset U) ⊆ s} : ℝ) := by
    rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul, mul_one]
  have h2 : (∑ s ∈ Finset.univ.filter (fun s : Finset U ↦ i ∈ s),
      if #s = m then 1 / ((Fintype.card U).choose m : ℝ) else 0) =
      (∑ s ∈ Finset.univ.filter (fun s : Finset U ↦ i ∈ s),
        if #s = m then (1 : ℝ) else 0) * (1 / ((Fintype.card U).choose m : ℝ)) := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun s _ ↦ by split_ifs <;> ring
  rw [h2, h1, mul_one_div]

/-- Two-stage SRS-SRS `pq`-design where `s` is drawn by SRS of size `n` from `U` and `s₁` is drawn
by SRS of size `n₁` from `s` (`0 < n₁ < n < #U`). -/
noncomputable def srsSrsDesign (U : Type*) [Fintype U] [DecidableEq U] (n n₁ : ℕ)
    (hn₁ : 0 < n₁) (hn₁n : n₁ < n) (hnN : n < Fintype.card U) : PQDesign U where
  p s := if #s = n then 1 / ((Fintype.card U).choose n : ℝ) else 0
  q s s₁ := if s₁ ⊆ s ∧ #s₁ = n₁ then 1 / ((#s).choose n₁ : ℝ) else 0
  p_nonneg s := by split_ifs <;> positivity
  sum_p_eq_one := by
    have hfilt : (Finset.univ : Finset U).powersetCard n = Finset.univ.filter (fun s ↦ #s = n) := by
      ext s; simp
    rw [← Finset.sum_filter, ← hfilt, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, nsmul_eq_mul]
    exact mul_one_div_cancel (Nat.cast_ne_zero.mpr (ne_of_gt (Nat.choose_pos (le_of_lt hnN))))
  q_nonneg s s₁ := by split_ifs <;> positivity
  q_eq_zero_of_not_subset s s₁ h := by
    have hnot : ¬ (s₁ ⊆ s ∧ #s₁ = n₁) := fun h' ↦ h h'.1; simp [hnot]
  sum_q_eq_one s hp := by
    have hcard : #s = n := by by_contra hne; simp [hne] at hp
    have hrew : (∑ s₁ ∈ s.powerset,
        if s₁ ⊆ s ∧ #s₁ = n₁ then 1 / ((#s).choose n₁ : ℝ) else 0) =
        ∑ s₁ ∈ s.powersetCard n₁, (1 / ((#s).choose n₁ : ℝ)) := by
      rw [Finset.powersetCard_eq_filter, Finset.sum_filter]
      exact Finset.sum_congr rfl fun s₁ hs₁ ↦ by simp [Finset.mem_powerset.mp hs₁]
    rw [hrew, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, hcard]
    exact mul_one_div_cancel (Nat.cast_ne_zero.mpr (ne_of_gt (Nat.choose_pos (le_of_lt hn₁n))))
  pi_pos i := by
    rw [sum_filter_mem_uniform_powersetCard i n,
      card_filter_powersetCard_subset (Finset.subset_univ _) (by simp; omega),
      Finset.card_univ, Finset.card_singleton]
    have h1 := Nat.choose_pos (by omega : n - 1 ≤ Fintype.card U - 1)
    have h2 := Nat.choose_pos (le_of_lt hnN)
    positivity
  pi_lt_one i := by
    rw [sum_filter_mem_uniform_powersetCard i n,
      card_filter_powersetCard_subset (Finset.subset_univ _) (by simp; omega),
      Finset.card_univ, Finset.card_singleton,
      cast_choose_pred_div_choose (by omega) (le_of_lt hnN),
      div_lt_one (Nat.cast_pos.mpr (by omega))]
    exact Nat.cast_lt.mpr hnN
  probOOB_pos i := by
    have hne : n₁ ≤ #(Finset.univ.erase i) := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]; omega
    obtain ⟨s₀, hs₀⟩ := Finset.exists_subset_card_eq hne
    have his₀ : i ∉ s₀ := fun hmem ↦ (Finset.mem_erase.mp (hs₀.1 hmem)).1 rfl
    have hcard_ins : #(insert i s₀) = n₁ + 1 := by
      rw [Finset.card_insert_of_notMem his₀, hs₀.2]
    have hnonempty : {s ∈ (Finset.univ : Finset U).powersetCard n | insert i s₀ ⊆ s}.Nonempty := by
      rw [← Finset.card_pos, card_filter_powersetCard_subset (Finset.subset_univ _) (by omega),
        Finset.card_univ, hcard_ins]
      exact Nat.choose_pos (by omega)
    obtain ⟨s₂, hs₂⟩ := hnonempty
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hs₂
    have hs₀_sub : s₀ ⊆ s₂ := (Finset.subset_insert i s₀).trans hs₂.2
    have hnonneg : ∀ s ∈ (Finset.univ : Finset (Finset U)),
        0 ≤ ∑ s₁ ∈ s.powerset,
          if i ∈ s \ s₁ then
            (if s₁ ⊆ s ∧ #s₁ = n₁ then 1 / ((#s).choose n₁ : ℝ) else 0) *
              (if #s = n then 1 / ((Fintype.card U).choose n : ℝ) else 0)
          else 0 := fun s _ ↦ Finset.sum_nonneg fun s₁ _ ↦ by split_ifs <;> positivity
    refine Finset.sum_pos' hnonneg ⟨s₂, Finset.mem_univ s₂, ?_⟩
    refine Finset.sum_pos' (fun s₁ _ ↦ by split_ifs <;> positivity)
      ⟨s₀, Finset.mem_powerset.mpr hs₀_sub, ?_⟩
    have hi_diff : i ∈ s₂ \ s₀ :=
      Finset.mem_sdiff.mpr ⟨hs₂.2 (Finset.mem_insert_self i s₀), his₀⟩
    simp only [hi_diff, ↓reduceIte, hs₀_sub, hs₀.2, and_self, hs₂.1.2]
    have h1 := Nat.choose_pos (le_of_lt hn₁n)
    have h2 := Nat.choose_pos (le_of_lt hnN)
    positivity

section SRSProperties

variable {U : Type*} [Fintype U] [DecidableEq U] {n n₁ : ℕ}
  (hn₁ : 0 < n₁) (hn₁n : n₁ < n) (hnN : n < Fintype.card U)

private lemma srsSrsDesign_card_eq_of_p_pos {s : Finset U}
    (hp : 0 < (srsSrsDesign U n n₁ hn₁ hn₁n hnN).p s) : #s = n := by
  by_contra hne; simp [srsSrsDesign, hne] at hp

omit [DecidableEq U] in
private lemma srsSrsDesign_choose_div_eq (hn₁n : n₁ < n) (hnN : n < Fintype.card U) (k : ℕ) :
    (k : ℝ) * ((1 / (n.choose n₁ : ℝ)) * (1 / ((Fintype.card U).choose n : ℝ))) /
      (1 / ((Fintype.card U).choose n₁ : ℝ)) =
    (k : ℝ) / (((Fintype.card U - n₁).choose (n - n₁) : ℕ) : ℝ) := by
  have hreal : (((Fintype.card U).choose n : ℕ) : ℝ) * ((n.choose n₁ : ℕ) : ℝ) =
      (((Fintype.card U).choose n₁ : ℕ) : ℝ) *
        (((Fintype.card U - n₁).choose (n - n₁) : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_mul (le_of_lt hn₁n)
  have hp1 : (((Fintype.card U).choose n : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ne_of_gt (Nat.choose_pos (le_of_lt hnN)))
  have hp2 : ((n.choose n₁ : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ne_of_gt (Nat.choose_pos (le_of_lt hn₁n)))
  have hp3 : (((Fintype.card U).choose n₁ : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ne_of_gt (Nat.choose_pos (by omega)))
  have hp4 : (((Fintype.card U - n₁).choose (n - n₁) : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ne_of_gt (Nat.choose_pos (by omega)))
  field_simp [hp1, hp2, hp3, hp4]
  calc
    (k : ℝ) * (((Fintype.card U).choose n₁ : ℕ) : ℝ) *
        (((Fintype.card U - n₁).choose (n - n₁) : ℕ) : ℝ)
      = (k : ℝ) * ((((Fintype.card U).choose n₁ : ℕ) : ℝ) *
          (((Fintype.card U - n₁).choose (n - n₁) : ℕ) : ℝ)) := by ring
    _ = (k : ℝ) * ((n.choose n₁ : ℕ) : ℝ) * (((Fintype.card U).choose n : ℕ) : ℝ) := by
        rw [← hreal]; ring

/-- First-order inclusion probability `π_i = n / N` under `srsSrsDesign`. -/
theorem srsSrsDesign_inclusionProbP (i : U) :
    (srsSrsDesign U n n₁ hn₁ hn₁n hnN).inclusionProbP i =
      (n : ℝ) / (Fintype.card U : ℝ) := by
  rw [PQDesign.inclusionProbP_def]
  change (∑ s ∈ Finset.univ.filter (fun s ↦ i ∈ s),
    if #s = n then 1 / ((Fintype.card U).choose n : ℝ) else 0) = _
  rw [sum_filter_mem_uniform_powersetCard i n,
    card_filter_powersetCard_subset (Finset.subset_univ _) (by simp; omega),
    Finset.card_univ, Finset.card_singleton,
    cast_choose_pred_div_choose (by omega) (le_of_lt hnN)]

private lemma sum_ite_mem_const {α : Type*} [Fintype α] [DecidableEq α] (S : Finset α) (c : ℝ) :
    (∑ s : α, if s ∈ S then c else 0) = (#S : ℝ) * c := by
  rw [← Finset.sum_filter, Finset.filter_univ_mem, Finset.sum_const, nsmul_eq_mul]

/-- Marginal training-set probability `f(s₁)` under `srsSrsDesign` equals `1 / (N.choose n₁)` when
`#s₁ = n₁` and `0` otherwise. -/
theorem srsSrsDesign_marginalF (s₁ : Finset U) :
    (srsSrsDesign U n n₁ hn₁ hn₁n hnN).marginalF s₁ =
      if #s₁ = n₁ then 1 / ((Fintype.card U).choose n₁ : ℝ) else 0 := by
  rw [PQDesign.marginalF_def]; simp only [PQDesign.jointProb_def, srsSrsDesign]
  by_cases hcard : #s₁ = n₁
  · simp only [hcard, ↓reduceIte]
    have hterm : ∀ s : Finset U,
        (if s₁ ⊆ s ∧ True then 1 / ((#s).choose n₁ : ℝ) else 0) *
          (if #s = n then 1 / ((Fintype.card U).choose n : ℝ) else 0) =
        if s ∈ {s ∈ (Finset.univ : Finset U).powersetCard n | s₁ ⊆ s} then
          (1 / (n.choose n₁ : ℝ)) * (1 / ((Fintype.card U).choose n : ℝ))
        else 0 := fun s ↦ by
      simp only [Finset.mem_filter, Finset.mem_powersetCard]
      by_cases hsn : #s = n
      · by_cases hsub : s₁ ⊆ s <;> simp [hsn, hsub]
      · simp [hsn]
    rw [Finset.sum_congr rfl fun s _ ↦ hterm s, sum_ite_mem_const,
      card_filter_powersetCard_subset (Finset.subset_univ _) (by omega),
      Finset.card_univ, hcard]
    have hdiv := srsSrsDesign_choose_div_eq hn₁n hnN ((Fintype.card U - n₁).choose (n - n₁))
    have hp3_ne : (((Fintype.card U).choose n₁ : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (ne_of_gt (Nat.choose_pos (by omega)))
    have hp4_ne : (((Fintype.card U - n₁).choose (n - n₁) : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (ne_of_gt (Nat.choose_pos (by omega)))
    rw [div_self hp4_ne, div_eq_iff (one_div_ne_zero hp3_ne), one_mul] at hdiv
    exact hdiv
  · simp [hcard]

/-- Training-set inclusion probability `Pr(i ∈ s₁) = n₁ / N` under `srsSrsDesign`. -/
theorem srsSrsDesign_inclusionProbS1 (i : U) :
    (srsSrsDesign U n n₁ hn₁ hn₁n hnN).inclusionProbS1 i =
      (n₁ : ℝ) / (Fintype.card U : ℝ) := by
  rw [PQDesign.inclusionProbS1_def]; simp_rw [srsSrsDesign_marginalF hn₁ hn₁n hnN]
  rw [sum_filter_mem_uniform_powersetCard i n₁,
    card_filter_powersetCard_subset (Finset.subset_univ _) (by simp; omega),
    Finset.card_univ, Finset.card_singleton,
    cast_choose_pred_div_choose (by omega) (by omega)]

/-- Conditional OOB inclusion probability `π_{2i}(s₁) = (n - n₁) / (N - n₁)` for `i ∉ s₁` and
`#s₁ = n₁` under `srsSrsDesign`. -/
theorem srsSrsDesign_condInclusionOOB {i : U} {s₁ : Finset U} (his₁ : i ∉ s₁)
    (hcard : #s₁ = n₁) :
    (srsSrsDesign U n n₁ hn₁ hn₁n hnN).condInclusionOOB i s₁ =
      ((n - n₁ : ℕ) : ℝ) / ((Fintype.card U - n₁ : ℕ) : ℝ) := by
  rw [PQDesign.condInclusionOOB_def, srsSrsDesign_marginalF hn₁ hn₁n hnN]
  have hfne : (if #s₁ = n₁ then 1 / ((Fintype.card U).choose n₁ : ℝ) else 0) ≠ 0 := by
    simp only [hcard, ↓reduceIte, ne_eq, one_div, inv_eq_zero, Nat.cast_eq_zero]
    exact ne_of_gt (Nat.choose_pos (by omega))
  rw [ite_eq_right_iff.mpr (fun h' ↦ (hfne h').elim)]
  simp only [hcard, ↓reduceIte, PQDesign.jointProb_def, srsSrsDesign]
  have hterm : ∀ s : Finset U,
      (if i ∈ s \ s₁ then
        (if s₁ ⊆ s ∧ True then 1 / ((#s).choose n₁ : ℝ) else 0) *
          (if #s = n then 1 / ((Fintype.card U).choose n : ℝ) else 0)
      else 0) =
      if s ∈ {s ∈ (Finset.univ : Finset U).powersetCard n | insert i s₁ ⊆ s} then
        (1 / (n.choose n₁ : ℝ)) * (1 / ((Fintype.card U).choose n : ℝ))
      else 0 := fun s ↦ by
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.insert_subset_iff,
      Finset.mem_sdiff]
    by_cases hsn : #s = n
    · by_cases his : i ∈ s <;> by_cases hsub : s₁ ⊆ s <;> simp [hsn, his, his₁, hsub]
    · simp [hsn]
  have hcard_ins : #(insert i s₁) = n₁ + 1 := by
    rw [Finset.card_insert_of_notMem his₁, hcard]
  rw [Finset.sum_congr rfl fun s _ ↦ hterm s, sum_ite_mem_const,
    card_filter_powersetCard_subset (Finset.subset_univ _) (by omega),
    Finset.card_univ, hcard_ins, srsSrsDesign_choose_div_eq hn₁n hnN]
  have hsub1 : Fintype.card U - (n₁ + 1) = Fintype.card U - n₁ - 1 := by omega
  have hsub2 : n - (n₁ + 1) = n - n₁ - 1 := by omega
  rw [hsub1, hsub2, cast_choose_pred_div_choose (by omega) (by omega)]

/-- Conditional OOB probability given sample `s` under `srsSrsDesign` equals `(n - n₁) / n` for
every `s` with `#s = n` and `i ∈ s`. -/
theorem srsSrsDesign_condInclusionOOBGivenS {s : Finset U} (hs : #s = n) {i : U} (hi : i ∈ s) :
    (srsSrsDesign U n n₁ hn₁ hn₁n hnN).condInclusionOOBGivenS i s =
      ((n - n₁ : ℕ) : ℝ) / (n : ℝ) := by
  rw [PQDesign.condInclusionOOBGivenS_def]; simp only [srsSrsDesign]
  have hterm : ∀ s₁ ∈ s.powerset,
      (if i ∈ s \ s₁ then
        if s₁ ⊆ s ∧ #s₁ = n₁ then 1 / ((#s).choose n₁ : ℝ) else 0
      else 0) =
      if s₁ ∈ {s₁ ∈ s.powersetCard n₁ | i ∉ s₁} then 1 / (n.choose n₁ : ℝ) else 0 :=
    fun s₁ hs₁ ↦ by
      rw [Finset.mem_powerset] at hs₁
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_sdiff, hi, true_and]
      by_cases his₁ : i ∈ s₁ <;> by_cases hcard : #s₁ = n₁ <;> simp [hs₁, his₁, hcard, hs]
  have hsub : s.powerset.filter (fun s₁ ↦ s₁ ∈ {s₁ ∈ s.powersetCard n₁ | i ∉ s₁}) =
      {s₁ ∈ s.powersetCard n₁ | i ∉ s₁} := by
    ext s₁; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard,
      and_iff_right_iff_imp]; tauto
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, hsub, Finset.sum_const, nsmul_eq_mul,
    mul_one_div, card_filter_powersetCard_not_mem hi n₁, hs,
    cast_choose_pred_right_div_choose (by omega) (le_of_lt hn₁n)]

private lemma srsSrsDesign_condInclusionOOBGivenS_eq_div
    {s : Finset U} (hp : 0 < (srsSrsDesign U n n₁ hn₁ hn₁n hnN).p s) {i : U} (hi : i ∈ s) :
    (srsSrsDesign U n n₁ hn₁ hn₁n hnN).condInclusionOOBGivenS i s =
      (srsSrsDesign U n n₁ hn₁ hn₁n hnN).probOOB i /
        (srsSrsDesign U n n₁ hn₁ hn₁n hnN).inclusionProbP i := by
  let d := srsSrsDesign U n n₁ hn₁ hn₁n hnN
  have hcard : #s = n := srsSrsDesign_card_eq_of_p_pos hn₁ hn₁n hnN hp
  have hoob : d.probOOB i = d.inclusionProbP i - d.inclusionProbS1 i := by
    linarith [d.inclusionProbP_eq_inclusionProbS1_add_probOOB i]
  change d.condInclusionOOBGivenS i s = d.probOOB i / d.inclusionProbP i
  rw [srsSrsDesign_condInclusionOOBGivenS hn₁ hn₁n hnN hcard hi, hoob,
    srsSrsDesign_inclusionProbP hn₁ hn₁n hnN, srsSrsDesign_inclusionProbS1 hn₁ hn₁n hnN]
  have hN_pos : (0 : ℝ) < (Fintype.card U : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [Nat.cast_sub (le_of_lt hn₁n)]
  field_simp [ne_of_gt hN_pos, ne_of_gt hn_pos]

/-- **Corollary 1**: The SRS-SRS `pq`-design satisfies `\eqref{RT:all}`. -/
theorem srsSrsDesign_satisfiesRTAll :
    SatisfiesRTAll (srsSrsDesign U n n₁ hn₁ hn₁n hnN) := by
  rw [satisfiesRTAll_def]; intro i s₁ hf
  rw [srsSrsDesign_marginalF hn₁ hn₁n hnN] at hf
  have hcard : #s₁ = n₁ := by by_contra hne; simp [hne] at hf
  by_cases his₁ : i ∈ s₁
  · simp [his₁, PQDesign.condInclusionOOB_eq_zero_of_mem _ his₁]
  · simp only [his₁, not_false_eq_true, ↓reduceIte]
    rw [srsSrsDesign_condInclusionOOB hn₁ hn₁n hnN his₁ hcard,
      srsSrsDesign_inclusionProbP hn₁ hn₁n hnN, srsSrsDesign_inclusionProbS1 hn₁ hn₁n hnN]
    have hN_pos : (0 : ℝ) < (Fintype.card U : ℝ) := Nat.cast_pos.mpr (by omega)
    have hNn₁_pos : (0 : ℝ) < ((Fintype.card U - n₁ : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [Nat.cast_sub (le_of_lt hn₁n), Nat.cast_sub (by omega)]
    field_simp [ne_of_gt hN_pos, ne_of_gt hNn₁_pos]

/-- Under the SRS-SRS `pq`-design, representative training holds for every predictor `μ`. -/
theorem srsSrsDesign_isRepresentativeTraining {X : Type*} (x : U → X) (μ : X → Finset U → ℝ) :
    IsRepresentativeTraining (srsSrsDesign U n n₁ hn₁ hn₁n hnN) x μ :=
  (srsSrsDesign_satisfiesRTAll hn₁ hn₁n hnN).isRepresentativeTraining x μ

end SRSProperties

end SRSSRS

/-! ### 4. Four-unit SRS-SRS illustration (Example 1, `designUnbiasML.tex:150-157`) -/

section Example1

/-- The four-unit SRS-SRS `pq`-design of Example 1 with `U = Fin 4` and `(n, n₁) = (2, 1)`. -/
noncomputable def example1Design : PQDesign (Fin 4) :=
  srsSrsDesign (Fin 4) 2 1 (by decide) (by decide) (by decide)

/-- In Example 1, `π_i = 1/2` for every unit `i ∈ Fin 4`. -/
theorem example1_inclusionProbP (i : Fin 4) : example1Design.inclusionProbP i = 1 / 2 := by
  rw [example1Design, srsSrsDesign_inclusionProbP]; norm_num

/-- In Example 1, `Pr(i ∈ s₁) = 1/4` for every unit `i ∈ Fin 4`. -/
theorem example1_inclusionProbS1 (i : Fin 4) : example1Design.inclusionProbS1 i = 1 / 4 := by
  rw [example1Design, srsSrsDesign_inclusionProbS1]; norm_num

/-- In Example 1, `π_{2i}(s₁) = 1/3` whenever `i ∉ s₁` and `#s₁ = 1`. -/
theorem example1_condInclusionOOB {i : Fin 4} {s₁ : Finset (Fin 4)}
    (his₁ : i ∉ s₁) (hcard : #s₁ = 1) : example1Design.condInclusionOOB i s₁ = 1 / 3 := by
  rw [example1Design, srsSrsDesign_condInclusionOOB _ _ _ his₁ hcard]; norm_num

/-- In Example 1, the conditional probability `f({1} | 0 ∈ s₂)` equals `1/3`. -/
theorem example1_condProb_given_OOB :
    (∑ s : Finset (Fin 4),
        if (0 : Fin 4) ∈ s \ ({1} : Finset (Fin 4)) then
          example1Design.jointProb {1} s
        else 0) /
      example1Design.probOOB 0 = 1 / 3 := by
  have hden : example1Design.probOOB 0 =
      example1Design.inclusionProbP 0 - example1Design.inclusionProbS1 0 := by
    linarith [example1Design.inclusionProbP_eq_inclusionProbS1_add_probOOB 0]
  have hf : example1Design.marginalF {1} = 1 / 4 := by
    rw [example1Design, srsSrsDesign_marginalF]; norm_num
  rw [← example1Design.marginalF_mul_condInclusionOOB 0 {1}, hden, hf,
    example1_condInclusionOOB (by decide) (by decide),
    example1_inclusionProbP, example1_inclusionProbS1]
  norm_num

/-- In Example 1, the conditional probability `f({1} | 0 ∉ s)` equals `1/3` (`2/6`). -/
theorem example1_condProb_given_out :
    (∑ s : Finset (Fin 4),
        if (0 : Fin 4) ∉ s then example1Design.jointProb {1} s else 0) /
      example1Design.probNotS 0 = 1 / 3 := by
  have hf : example1Design.marginalF {1} = 1 / 4 := by
    rw [example1Design, srsSrsDesign_marginalF]; norm_num
  have hpart : (∑ s : Finset (Fin 4),
      if (0 : Fin 4) ∈ s \ ({1} : Finset (Fin 4)) then
        example1Design.jointProb {1} s
      else 0) +
      (∑ s : Finset (Fin 4),
        if (0 : Fin 4) ∉ s then example1Design.jointProb {1} s else 0) = 1 / 4 := by
    rw [← Finset.sum_add_distrib, ← hf, PQDesign.marginalF_def]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases h0 : (0 : Fin 4) ∈ s
    · have h0diff : (0 : Fin 4) ∈ s \ ({1} : Finset (Fin 4)) := by simp [h0]
      simp [h0, h0diff]
    · have h0not : (0 : Fin 4) ∉ s \ ({1} : Finset (Fin 4)) := by simp [h0]
      simp [h0, h0not]
  have h1 : (∑ s : Finset (Fin 4),
      if (0 : Fin 4) ∈ s \ ({1} : Finset (Fin 4)) then
        example1Design.jointProb {1} s
      else 0) = 1 / 12 := by
    rw [← example1Design.marginalF_mul_condInclusionOOB 0 {1},
      example1_condInclusionOOB (by decide) (by decide), hf]
    norm_num
  have h2 : (∑ s : Finset (Fin 4),
      if (0 : Fin 4) ∉ s then example1Design.jointProb {1} s else 0) = 1 / 6 := by linarith
  rw [h2, example1Design.probNotS_eq_one_sub 0, example1_inclusionProbP]; norm_num

end Example1

/-! ### 5. Poisson-Bernoulli `pq`-design and Corollary 2 -/

section PoissonBernoulli

private lemma sum_filter_subset_eq_sum_powerset {U : Type*} [Fintype U] [DecidableEq U]
    (A : Finset U) (g : Finset U → ℝ) :
    ∑ s ∈ Finset.univ.filter (fun s : Finset U ↦ A ⊆ s), g s =
      ∑ t ∈ (Finset.univ \ A).powerset, g (A ∪ t) := by
  have himg : ((Finset.univ \ A).powerset).image (fun t ↦ A ∪ t) =
      Finset.univ.filter (fun s : Finset U ↦ A ⊆ s) := by
    ext s
    simp only [Finset.mem_image, Finset.mem_powerset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨t, _, ht⟩ ↦ ht ▸ Finset.subset_union_left,
      fun hAs ↦ ⟨s \ A, Finset.sdiff_subset_sdiff (Finset.subset_univ s) (Finset.Subset.refl A),
        Finset.union_sdiff_of_subset hAs⟩⟩
  have hinj : Set.InjOn (fun t ↦ A ∪ t) ↑((Finset.univ \ A).powerset) := by
    intro t₁ ht₁ t₂ ht₂ heq
    rw [Finset.mem_coe, Finset.mem_powerset] at ht₁ ht₂
    have hd1 : Disjoint A t₁ := Finset.disjoint_left.mpr fun a ha hat ↦
      (Finset.mem_sdiff.mp (ht₁ hat)).2 ha
    have hd2 : Disjoint A t₂ := Finset.disjoint_left.mpr fun a ha hat ↦
      (Finset.mem_sdiff.mp (ht₂ hat)).2 ha
    simpa [Finset.union_sdiff_cancel_left hd1, Finset.union_sdiff_cancel_left hd2] using
      congrArg (fun s ↦ s \ A) heq
  rw [← himg, Finset.sum_image hinj]

/-- Total mass of a product-Bernoulli distribution `∏_{i ∈ s} w_i ∏_{i ∈ U \ s} (1 - w_i)` equals
`1`. -/
private theorem sum_prod_mul_prod_sdiff_eq_one {U : Type*} [Fintype U] [DecidableEq U]
    (w : U → ℝ) :
    ∑ s : Finset U, (∏ i ∈ s, w i) * (∏ i ∈ Finset.univ \ s, (1 - w i)) = 1 := by
  have h := Finset.prod_add w (fun i ↦ 1 - w i) (Finset.univ : Finset U)
  simp only [add_sub_cancel, Finset.prod_const_one, Finset.powerset_univ] at h; exact h.symm

/-- First-order inclusion probability `∑_{s ∋ i₀} ∏_{i ∈ s} w_i ∏_{i ∈ U \ s} (1 - w_i)` equals
`w i₀`. -/
private theorem sum_filter_mem_prod_mul_prod_sdiff {U : Type*} [Fintype U] [DecidableEq U]
    (w : U → ℝ) (i₀ : U) :
    ∑ s ∈ Finset.univ.filter (fun s ↦ i₀ ∈ s),
      (∏ i ∈ s, w i) * (∏ i ∈ Finset.univ \ s, (1 - w i)) = w i₀ := by
  have hrew : (∑ s ∈ Finset.univ.filter (fun s : Finset U ↦ i₀ ∈ s),
      (∏ i ∈ s, w i) * (∏ i ∈ Finset.univ \ s, (1 - w i))) =
      ∑ s ∈ Finset.univ.filter (fun s : Finset U ↦ ({i₀} : Finset U) ⊆ s),
        (∏ i ∈ s, w i) * (∏ i ∈ Finset.univ \ s, (1 - w i)) := by
    congr 1; ext s; simp
  rw [hrew, sum_filter_subset_eq_sum_powerset]
  let U' := Finset.univ \ ({i₀} : Finset U)
  have hterm : ∀ t ∈ U'.powerset,
      (∏ i ∈ {i₀} ∪ t, w i) * (∏ i ∈ Finset.univ \ ({i₀} ∪ t), (1 - w i)) =
      w i₀ * ((∏ i ∈ t, w i) * (∏ i ∈ U' \ t, (1 - w i))) := fun t ht ↦ by
    rw [Finset.mem_powerset] at ht
    have hnot : i₀ ∉ t := fun h ↦ (Finset.mem_sdiff.mp (ht h)).2 (Finset.mem_singleton_self i₀)
    have hunion : ({i₀} : Finset U) ∪ t = insert i₀ t := by ext; simp
    rw [univ_sdiff_union_eq_sdiff_sdiff, hunion, Finset.prod_insert hnot]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hprod := Finset.prod_add w (fun i ↦ 1 - w i) U'
  simp only [add_sub_cancel, Finset.prod_const_one] at hprod; rw [← hprod, mul_one]

/-- Two-stage Poisson-Bernoulli `pq`-design where `s` is selected by Poisson sampling with
inclusion probabilities `π i ∈ (0, 1)` and `s₁ ⊆ s` is selected by independent Bernoulli
subsampling with probability `lam ∈ (0, 1)`. -/
def poissonBernoulliDesign (U : Type*) [Fintype U] [DecidableEq U] (π : U → ℝ)
    (hπ₀ : ∀ i, 0 < π i) (hπ₁ : ∀ i, π i < 1) (lam : ℝ) (hlam₀ : 0 < lam) (hlam₁ : lam < 1) :
    PQDesign U where
  p s := (∏ i ∈ s, π i) * (∏ i ∈ Finset.univ \ s, (1 - π i))
  q s s₁ := if s₁ ⊆ s then (∏ _ ∈ s₁, lam) * (∏ _ ∈ s \ s₁, (1 - lam)) else 0
  p_nonneg s :=
    mul_nonneg (Finset.prod_nonneg fun i _ ↦ le_of_lt (hπ₀ i))
      (Finset.prod_nonneg fun i _ ↦ le_of_lt (sub_pos.mpr (hπ₁ i)))
  sum_p_eq_one := sum_prod_mul_prod_sdiff_eq_one π
  q_nonneg s s₁ := by
    split_ifs
    · exact mul_nonneg (Finset.prod_nonneg fun _ _ ↦ le_of_lt hlam₀)
        (Finset.prod_nonneg fun _ _ ↦ le_of_lt (sub_pos.mpr hlam₁))
    · exact le_rfl
  q_eq_zero_of_not_subset s s₁ h := ite_eq_right_iff.mpr fun h' ↦ (h h').elim
  sum_q_eq_one s _ := by
    have hrew : (∑ s₁ ∈ s.powerset,
        if s₁ ⊆ s then (∏ _ ∈ s₁, lam) * (∏ _ ∈ s \ s₁, (1 - lam)) else 0) =
        ∑ s₁ ∈ s.powerset, (∏ _ ∈ s₁, lam) * (∏ _ ∈ s \ s₁, (1 - lam)) :=
      Finset.sum_congr rfl fun s₁ hs₁ ↦ by simp [Finset.mem_powerset.mp hs₁]
    rw [hrew]
    have hprod := Finset.prod_add (fun _ : U ↦ lam) (fun _ : U ↦ 1 - lam) s
    simp only [add_sub_cancel, Finset.prod_const_one] at hprod; exact hprod.symm
  pi_pos i := by
    change 0 < ∑ s ∈ Finset.univ.filter (fun s ↦ i ∈ s),
      (∏ j ∈ s, π j) * (∏ j ∈ Finset.univ \ s, (1 - π j))
    rw [sum_filter_mem_prod_mul_prod_sdiff π i]; exact hπ₀ i
  pi_lt_one i := by
    change (∑ s ∈ Finset.univ.filter (fun s ↦ i ∈ s),
      (∏ j ∈ s, π j) * (∏ j ∈ Finset.univ \ s, (1 - π j))) < 1
    rw [sum_filter_mem_prod_mul_prod_sdiff π i]; exact hπ₁ i
  probOOB_pos i := by
    have hterm_nonneg : ∀ s s₁ : Finset U,
        0 ≤ if i ∈ s \ s₁ then
          (if s₁ ⊆ s then (∏ _ ∈ s₁, lam) * (∏ _ ∈ s \ s₁, (1 - lam)) else 0) *
            ((∏ j ∈ s, π j) * (∏ j ∈ Finset.univ \ s, (1 - π j)))
        else 0 := fun s s₁ ↦ by
      split_ifs
      · exact mul_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ le_of_lt hlam₀)
            (Finset.prod_nonneg fun _ _ ↦ le_of_lt (sub_pos.mpr hlam₁)))
          (mul_nonneg (Finset.prod_nonneg fun j _ ↦ le_of_lt (hπ₀ j))
            (Finset.prod_nonneg fun j _ ↦ le_of_lt (sub_pos.mpr (hπ₁ j))))
      · exact mul_nonneg le_rfl (mul_nonneg (Finset.prod_nonneg fun j _ ↦ le_of_lt (hπ₀ j))
          (Finset.prod_nonneg fun j _ ↦ le_of_lt (sub_pos.mpr (hπ₁ j))))
      · exact le_rfl
    refine Finset.sum_pos' (fun s _ ↦ Finset.sum_nonneg fun s₁ _ ↦ hterm_nonneg s s₁)
      ⟨{i}, Finset.mem_univ {i}, ?_⟩
    refine Finset.sum_pos' (fun s₁ _ ↦ hterm_nonneg {i} s₁)
      ⟨∅, Finset.empty_mem_powerset {i}, ?_⟩
    simp only [Finset.sdiff_empty, Finset.mem_singleton_self, ↓reduceIte, Finset.empty_subset,
      Finset.prod_empty, Finset.prod_singleton, one_mul]
    exact mul_pos (sub_pos.mpr hlam₁)
      (mul_pos (hπ₀ i) (Finset.prod_pos fun j _ ↦ sub_pos.mpr (hπ₁ j)))

private lemma prod_const_mul_prod {U : Type*} (A : Finset U) (c : ℝ) (w : U → ℝ) :
    (∏ _ ∈ A, c) * (∏ j ∈ A, w j) = ∏ j ∈ A, c * w j :=
  Finset.prod_mul_distrib.symm

section PoissonBernoulliProperties

variable {U : Type*} [Fintype U] [DecidableEq U] {π : U → ℝ}
  (hπ₀ : ∀ i, 0 < π i) (hπ₁ : ∀ i, π i < 1) {lam : ℝ} (hlam₀ : 0 < lam) (hlam₁ : lam < 1)

omit [Fintype U] in
private lemma prod_bernoulli_sdiff_sum (R : Finset U) :
    ∑ t ∈ R.powerset, (∏ j ∈ t, (1 - lam) * π j) * (∏ l ∈ R \ t, (1 - π l)) =
      ∏ l ∈ R, (1 - lam * π l) := by
  have hprod := Finset.prod_add (fun j ↦ (1 - lam) * π j) (fun l ↦ 1 - π l) R
  have hsimpl : (∏ j ∈ R, ((1 - lam) * π j + (1 - π j))) = ∏ l ∈ R, (1 - lam * π l) :=
    Finset.prod_congr rfl fun j _ ↦ by ring
  rw [← hprod, hsimpl]

/-- First-order inclusion probability under `poissonBernoulliDesign` equals `π i`. -/
theorem poissonBernoulliDesign_inclusionProbP (i : U) :
    (poissonBernoulliDesign U π hπ₀ hπ₁ lam hlam₀ hlam₁).inclusionProbP i = π i := by
  rw [PQDesign.inclusionProbP_def]; exact sum_filter_mem_prod_mul_prod_sdiff π i

/-- Marginal distribution `f(s₁)` under `poissonBernoulliDesign` equals
`∏_{j ∈ s₁} (lam * π_j) ∏_{l ∉ s₁} (1 - lam * π_l)`. -/
theorem poissonBernoulliDesign_marginalF (s₁ : Finset U) :
    (poissonBernoulliDesign U π hπ₀ hπ₁ lam hlam₀ hlam₁).marginalF s₁ =
      (∏ j ∈ s₁, lam * π j) * (∏ l ∈ Finset.univ \ s₁, (1 - lam * π l)) := by
  rw [PQDesign.marginalF_def]; simp only [PQDesign.jointProb_def, poissonBernoulliDesign]
  let R₁ := Finset.univ \ s₁
  have hfilter : (∑ s : Finset U,
      (if s₁ ⊆ s then (∏ _ ∈ s₁, lam) * (∏ _ ∈ s \ s₁, (1 - lam)) else 0) *
        ((∏ i ∈ s, π i) * (∏ i ∈ Finset.univ \ s, (1 - π i)))) =
      ∑ s ∈ Finset.univ.filter (fun s : Finset U ↦ s₁ ⊆ s),
        ((∏ _ ∈ s₁, lam) * (∏ _ ∈ s \ s₁, (1 - lam))) *
          ((∏ i ∈ s, π i) * (∏ i ∈ Finset.univ \ s, (1 - π i))) := by
    rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun s _ ↦ by split_ifs <;> ring
  rw [hfilter, sum_filter_subset_eq_sum_powerset]
  have hterm : ∀ t ∈ R₁.powerset,
      ((∏ _ ∈ s₁, lam) * (∏ _ ∈ (s₁ ∪ t) \ s₁, (1 - lam))) *
        ((∏ i ∈ s₁ ∪ t, π i) * (∏ i ∈ Finset.univ \ (s₁ ∪ t), (1 - π i))) =
      (∏ j ∈ s₁, lam * π j) *
        ((∏ j ∈ t, (1 - lam) * π j) * (∏ l ∈ R₁ \ t, (1 - π l))) := fun t ht ↦ by
    rw [Finset.mem_powerset] at ht
    have hdisj : Disjoint s₁ t := Finset.disjoint_left.mpr fun a ha hat ↦
      (Finset.mem_sdiff.mp (ht hat)).2 ha
    rw [Finset.union_sdiff_cancel_left hdisj, univ_sdiff_union_eq_sdiff_sdiff,
      Finset.prod_union hdisj, ← prod_const_mul_prod s₁ lam π,
      ← prod_const_mul_prod t (1 - lam) π]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, prod_bernoulli_sdiff_sum]

/-- Training-set inclusion probability `Pr(i ∈ s₁)` under `poissonBernoulliDesign` equals
`lam * π i`. -/
theorem poissonBernoulliDesign_inclusionProbS1 (i : U) :
    (poissonBernoulliDesign U π hπ₀ hπ₁ lam hlam₀ hlam₁).inclusionProbS1 i = lam * π i := by
  rw [PQDesign.inclusionProbS1_def]; simp_rw [poissonBernoulliDesign_marginalF hπ₀ hπ₁ hlam₀ hlam₁]
  exact sum_filter_mem_prod_mul_prod_sdiff (fun j ↦ lam * π j) i

/-- Conditional OOB inclusion probability `π_{2i}(s₁)` under `poissonBernoulliDesign` equals
`(π i - lam * π i) / (1 - lam * π i)` whenever `i ∉ s₁`. -/
theorem poissonBernoulliDesign_condInclusionOOB {i : U} {s₁ : Finset U} (his₁ : i ∉ s₁) :
    (poissonBernoulliDesign U π hπ₀ hπ₁ lam hlam₀ hlam₁).condInclusionOOB i s₁ =
      (π i - lam * π i) / (1 - lam * π i) := by
  rw [PQDesign.condInclusionOOB_def, poissonBernoulliDesign_marginalF hπ₀ hπ₁ hlam₀ hlam₁]
  have hfpos : 0 < (∏ j ∈ s₁, lam * π j) * (∏ l ∈ Finset.univ \ s₁, (1 - lam * π l)) :=
    mul_pos (Finset.prod_pos fun j _ ↦ mul_pos hlam₀ (hπ₀ j))
      (Finset.prod_pos fun l _ ↦ by nlinarith [hπ₀ l, hπ₁ l])
  rw [ite_eq_right_iff.mpr (fun h' ↦ (ne_of_gt hfpos h').elim)]
  let R₁' := Finset.univ \ insert i s₁
  have hnum_filter : (∑ s : Finset U,
      if i ∈ s \ s₁ then (poissonBernoulliDesign U π hπ₀ hπ₁ lam hlam₀ hlam₁).jointProb s₁ s
      else 0) =
      ∑ s ∈ Finset.univ.filter (fun s : Finset U ↦ insert i s₁ ⊆ s),
        ((∏ _ ∈ s₁, lam) * (∏ _ ∈ s \ s₁, (1 - lam))) *
          ((∏ j ∈ s, π j) * (∏ j ∈ Finset.univ \ s, (1 - π j))) := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [PQDesign.jointProb_def, poissonBernoulliDesign, Finset.insert_subset_iff,
      Finset.mem_sdiff]
    by_cases his : i ∈ s <;> by_cases hsub : s₁ ⊆ s <;> simp [his, his₁, hsub]
  rw [hnum_filter, sum_filter_subset_eq_sum_powerset]
  have hterm : ∀ t ∈ R₁'.powerset,
      ((∏ _ ∈ s₁, lam) * (∏ _ ∈ (insert i s₁ ∪ t) \ s₁, (1 - lam))) *
        ((∏ j ∈ insert i s₁ ∪ t, π j) *
          (∏ j ∈ Finset.univ \ (insert i s₁ ∪ t), (1 - π j))) =
      ((∏ j ∈ s₁, lam * π j) * ((1 - lam) * π i)) *
        ((∏ j ∈ t, (1 - lam) * π j) * (∏ l ∈ R₁' \ t, (1 - π l))) := fun t ht ↦ by
    rw [Finset.mem_powerset] at ht
    have hdisj_ins : Disjoint (insert i s₁) t := Finset.disjoint_left.mpr fun a ha hat ↦
      (Finset.mem_sdiff.mp (ht hat)).2 ha
    have hdisj : Disjoint s₁ t := (Finset.disjoint_insert_left.mp hdisj_ins).2
    have hinot_t : i ∉ t := (Finset.disjoint_insert_left.mp hdisj_ins).1
    have hunion_eq : insert i s₁ ∪ t = insert i (s₁ ∪ t) := by ext; simp
    have hinot : i ∉ s₁ ∪ t := by simp [his₁, hinot_t]
    have hsdiff1 : (insert i s₁ ∪ t) \ s₁ = insert i t := by
      rw [hunion_eq, Finset.insert_sdiff_of_notMem _ his₁, Finset.union_sdiff_cancel_left hdisj]
    rw [hsdiff1, univ_sdiff_union_eq_sdiff_sdiff, hunion_eq, Finset.prod_insert hinot_t,
      Finset.prod_insert hinot, Finset.prod_union hdisj, ← prod_const_mul_prod s₁ lam π,
      ← prod_const_mul_prod t (1 - lam) π]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, prod_bernoulli_sdiff_sum]
  have himem : i ∈ Finset.univ \ s₁ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, his₁⟩
  have herase_eq : (Finset.univ \ s₁).erase i = R₁' := by ext j; simp [R₁']
  have hden_split : (∏ l ∈ Finset.univ \ s₁, (1 - lam * π l)) =
      (1 - lam * π i) * ∏ l ∈ R₁', (1 - lam * π l) := by
    rw [← herase_eq]
    exact (Finset.mul_prod_erase (Finset.univ \ s₁) (fun l ↦ 1 - lam * π l) himem).symm
  rw [hden_split]
  have hp1 : (∏ j ∈ s₁, lam * π j) ≠ 0 :=
    ne_of_gt (Finset.prod_pos fun j _ ↦ mul_pos hlam₀ (hπ₀ j))
  have hp2 : (∏ l ∈ R₁', (1 - lam * π l)) ≠ 0 :=
    ne_of_gt (Finset.prod_pos fun l _ ↦ by nlinarith [hπ₀ l, hπ₁ l])
  have hp3 : 1 - lam * π i ≠ 0 := by nlinarith [hπ₀ i, hπ₁ i]
  field_simp [hp1, hp2, hp3]

/-- Conditional OOB probability given sample `s` under `poissonBernoulliDesign` equals `1 - lam`
for every `s` and `i ∈ s`. -/
theorem poissonBernoulliDesign_condInclusionOOBGivenS {s : Finset U} {i : U} (hi : i ∈ s) :
    (poissonBernoulliDesign U π hπ₀ hπ₁ lam hlam₀ hlam₁).condInclusionOOBGivenS i s =
      1 - lam := by
  rw [PQDesign.condInclusionOOBGivenS_def]; simp only [poissonBernoulliDesign]
  let S' := s.erase i
  have himg : S'.powerset.image (fun t ↦ t) =
      s.powerset.filter (fun s₁ : Finset U ↦ i ∈ s \ s₁) := by
    ext s₁
    simp only [Finset.mem_image, Finset.mem_powerset, Finset.mem_filter, Finset.mem_sdiff,
      exists_eq_right]
    exact ⟨fun h ↦ ⟨h.trans (Finset.erase_subset i s), hi, fun hm ↦
      (Finset.mem_erase.mp (h hm)).1 rfl⟩,
      fun ⟨h1, _, h2⟩ ↦ Finset.subset_erase.mpr ⟨h1, h2⟩⟩
  have hfilter : (∑ s₁ ∈ s.powerset,
      if i ∈ s \ s₁ then
        if s₁ ⊆ s then (∏ _ ∈ s₁, lam) * (∏ _ ∈ s \ s₁, (1 - lam)) else 0
      else 0) =
      ∑ s₁ ∈ s.powerset.filter (fun s₁ : Finset U ↦ i ∈ s \ s₁),
        (∏ _ ∈ s₁, lam) * (∏ _ ∈ s \ s₁, (1 - lam)) := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun s₁ hs₁ ↦ by simp [Finset.mem_powerset.mp hs₁]
  rw [hfilter, ← himg, Finset.sum_image (fun _ _ _ _ h ↦ h)]
  have hterm : ∀ t ∈ S'.powerset,
      (∏ _ ∈ t, lam) * (∏ _ ∈ s \ t, (1 - lam)) =
      (1 - lam) * ((∏ _ ∈ t, lam) * (∏ _ ∈ S' \ t, (1 - lam))) := fun t ht ↦ by
    rw [Finset.mem_powerset] at ht
    have himem : i ∈ s \ t := Finset.mem_sdiff.mpr ⟨hi, fun h ↦ (Finset.mem_erase.mp (ht h)).1 rfl⟩
    have herase : (s \ t).erase i = S' \ t := by
      ext j; simp only [S', Finset.mem_erase, Finset.mem_sdiff]; tauto
    rw [← Finset.mul_prod_erase (s \ t) (fun _ : U ↦ 1 - lam) himem, herase]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hprod := Finset.prod_add (fun _ : U ↦ lam) (fun _ : U ↦ 1 - lam) S'
  simp only [add_sub_cancel, Finset.prod_const_one] at hprod; rw [← hprod, mul_one]

/-- **Corollary 2**: The Poisson-Bernoulli `pq`-design satisfies
`\eqref{RT:all}`. -/
theorem poissonBernoulliDesign_satisfiesRTAll :
    SatisfiesRTAll (poissonBernoulliDesign U π hπ₀ hπ₁ lam hlam₀ hlam₁) := by
  rw [satisfiesRTAll_def]; intro i s₁ _
  by_cases his₁ : i ∈ s₁
  · simp [his₁, PQDesign.condInclusionOOB_eq_zero_of_mem _ his₁]
  · simp only [his₁, not_false_eq_true, ↓reduceIte]
    rw [poissonBernoulliDesign_condInclusionOOB hπ₀ hπ₁ hlam₀ hlam₁ his₁,
      poissonBernoulliDesign_inclusionProbP hπ₀ hπ₁ hlam₀ hlam₁,
      poissonBernoulliDesign_inclusionProbS1 hπ₀ hπ₁ hlam₀ hlam₁]

/-- Under the Poisson-Bernoulli `pq`-design, representative training holds for every predictor
`μ`. -/
theorem poissonBernoulliDesign_isRepresentativeTraining {X : Type*} (x : U → X)
    (μ : X → Finset U → ℝ) :
    IsRepresentativeTraining (poissonBernoulliDesign U π hπ₀ hπ₁ lam hlam₀ hlam₁) x μ :=
  (poissonBernoulliDesign_satisfiesRTAll hπ₀ hπ₁ hlam₀ hlam₁).isRepresentativeTraining x μ

end PoissonBernoulliProperties

end PoissonBernoulli

/-! ### 6. Prediction unbiasedness and tuning (Section 2.2, Propositions 1–2, Corollaries 3–4) -/

section PredictionUnbiasedness

variable {U X : Type*} [Fintype U] [DecidableEq U]

/-- Equivalence (`designUnbiasML.tex:111`): `E_p[Ŷ] = Y ↔ E_p[Ŷ_R - Y_R] = 0`. -/
theorem expectP_predTotal_eq_iff (d : PQDesign U) (y : U → ℝ) (yHat : U → Finset U → ℝ) :
    d.expectP (fun s ↦ ∑ i ∈ s, y i + ∑ i ∈ Finset.univ \ s, yHat i s) = ∑ i : U, y i ↔
      d.expectP (fun s ↦ ∑ i ∈ Finset.univ \ s, (yHat i s - y i)) = 0 := by
  have hdiff : d.expectP (fun s ↦ ∑ i ∈ s, y i + ∑ i ∈ Finset.univ \ s, yHat i s) -
      ∑ i : U, y i =
      d.expectP (fun s ↦ ∑ i ∈ Finset.univ \ s, (yHat i s - y i)) := by
    have hconst : ∑ i : U, y i = d.expectP (fun _ ↦ ∑ i : U, y i) := by
      rw [PQDesign.expectP_def, ← Finset.sum_mul, d.sum_p_eq_one, one_mul]
    rw [hconst, PQDesign.expectP_def, PQDesign.expectP_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← sum_mem_add_sum_sdiff_univ s y, ← mul_sub]; congr 1
    dsimp only; rw [Finset.sum_sub_distrib]; ring
  rw [← sub_eq_zero, hdiff]

/-- Horvitz-Thompson identity (`designUnbiasML.tex:571`):
`E_p[∑_{i ∈ s} (1 / π_i - 1) y_i] = E_p[∑_{i ∈ U \ s} y_i]`. -/
theorem expectP_ht_inSample_eq_outOfSample (d : PQDesign U) (y : U → ℝ) :
    d.expectP (fun s ↦ ∑ i ∈ s, (1 / d.inclusionProbP i - 1) * y i) =
      d.expectP (fun s ↦ ∑ i ∈ Finset.univ \ s, y i) := by
  have hht : d.expectP (fun s ↦ ∑ i ∈ s, (1 / d.inclusionProbP i) * y i) = ∑ i : U, y i := by
    rw [PQDesign.expectP_def]
    have hpush : (∑ s : Finset U, d.p s * ∑ i ∈ s, (1 / d.inclusionProbP i) * y i) =
        ∑ s : Finset U, ∑ i : U, if i ∈ s then d.p s * ((1 / d.inclusionProbP i) * y i) else 0 :=
      Finset.sum_congr rfl fun s _ ↦ by
        rw [Finset.mul_sum, ← Finset.sum_filter]; congr 1; ext i; simp
    rw [hpush, Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hinner : (∑ s : Finset U,
        if i ∈ s then d.p s * ((1 / d.inclusionProbP i) * y i) else 0) =
        (∑ s : Finset U, if i ∈ s then d.p s else 0) * ((1 / d.inclusionProbP i) * y i) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun s _ ↦ by split_ifs <;> ring
    rw [hinner, ← Finset.sum_filter, ← PQDesign.inclusionProbP_def]
    field_simp [ne_of_gt (d.inclusionProbP_pos i)]
  have htot : d.expectP (fun s ↦ ∑ i ∈ s, y i + ∑ i ∈ Finset.univ \ s, y i) = ∑ i : U, y i := by
    simp_rw [sum_mem_add_sum_sdiff_univ _ y]
    rw [PQDesign.expectP_def, ← Finset.sum_mul, d.sum_p_eq_one, one_mul]
  dsimp only [PQDesign.expectP_def] at hht htot ⊢
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  have hcomb : (∑ s : Finset U,
      (d.p s * ∑ i ∈ s, (1 / d.inclusionProbP i - 1) * y i -
        d.p s * ∑ i ∈ Finset.univ \ s, y i)) =
      (∑ s : Finset U, d.p s * ∑ i ∈ s, (1 / d.inclusionProbP i) * y i) -
        ∑ s : Finset U, d.p s * (∑ i ∈ s, y i + ∑ i ∈ Finset.univ \ s, y i) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hsub : (∑ i ∈ s, (1 / d.inclusionProbP i - 1) * y i) =
        (∑ i ∈ s, (1 / d.inclusionProbP i) * y i) - ∑ i ∈ s, y i := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsub]; ring
  rw [hcomb, hht, htot, sub_self]

/-- Key identity connecting OOB conditional expectations under representative training
(`designUnbiasML.tex:575-582`): when `q_{2i}(s) = Pr(i ∈ s₂ | i ∈ s)` for all `s ∋ i` with
`p(s) > 0`,
`E_p[∑_{i ∈ s} (1 / π_i - 1) E_q[μ(x_i, s₁) | i ∈ s₂, s]] = E_{pq}[∑_{i ∈ U \ s} μ(x_i, s₁)]`. -/
theorem expectP_oobWeighted_eq_expectPQ_outOfSample (d : PQDesign U) (x : U → X)
    (μ : X → Finset U → ℝ) (hRT : IsRepresentativeTraining d x μ)
    (hq2 : ∀ s, 0 < d.p s →
      ∀ i ∈ s, d.condInclusionOOBGivenS i s = d.probOOB i / d.inclusionProbP i) :
    d.expectP (fun s ↦
        ∑ i ∈ s, (1 / d.inclusionProbP i - 1) *
          d.condExpectQGivenOOB s i (fun s₁ ↦ μ (x i) s₁)) =
      d.expectPQ (fun s₁ s ↦ ∑ i ∈ Finset.univ \ s, μ (x i) s₁) := by
  rw [PQDesign.expectP_def]
  have hterm : ∀ s : Finset U,
      d.p s * ∑ i ∈ s, (1 / d.inclusionProbP i - 1) *
        d.condExpectQGivenOOB s i (fun s₁ ↦ μ (x i) s₁) =
      ∑ i : U, ((1 - d.inclusionProbP i) / d.probOOB i) *
        (∑ s₁ ∈ s.powerset, if i ∈ s \ s₁ then d.jointProb s₁ s * μ (x i) s₁ else 0) := fun s ↦ by
    rcases eq_or_lt_of_le (d.p_nonneg s) with hp0 | hppos
    · simp [← hp0, PQDesign.jointProb_def]
    · rw [Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ s)]
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [PQDesign.condExpectQGivenOOB_def, hq2 s hppos i hi]
        have hq2_pos := div_pos (d.probOOB_pos' i) (d.inclusionProbP_pos i)
        rw [ite_eq_right_iff.mpr (fun h' ↦ (ne_of_gt hq2_pos h').elim)]
        have hpi_ne : d.inclusionProbP i ≠ 0 := ne_of_gt (d.inclusionProbP_pos i)
        have hoob_ne : d.probOOB i ≠ 0 := ne_of_gt (d.probOOB_pos' i)
        have hsum_push : d.p s * (∑ s₁ ∈ s.powerset,
            if i ∈ s \ s₁ then d.q s s₁ * μ (x i) s₁ else 0) =
            ∑ s₁ ∈ s.powerset, if i ∈ s \ s₁ then d.jointProb s₁ s * μ (x i) s₁ else 0 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
          split_ifs
          · rw [PQDesign.jointProb_def]; ring
          · ring
        calc
          d.p s * ((1 / d.inclusionProbP i - 1) *
              ((∑ s₁ ∈ s.powerset, if i ∈ s \ s₁ then d.q s s₁ * μ (x i) s₁ else 0) /
                (d.probOOB i / d.inclusionProbP i)))
            = ((1 - d.inclusionProbP i) / d.probOOB i) *
                (d.p s * ∑ s₁ ∈ s.powerset, if i ∈ s \ s₁ then d.q s s₁ * μ (x i) s₁ else 0) := by
                field_simp [hpi_ne, hoob_ne]
          _ = ((1 - d.inclusionProbP i) / d.probOOB i) *
                (∑ s₁ ∈ s.powerset,
                  if i ∈ s \ s₁ then d.jointProb s₁ s * μ (x i) s₁ else 0) := by rw [hsum_push]
      · intro i _ hi
        simp only [Finset.mem_sdiff, hi, false_and, ↓reduceIte, Finset.sum_const_zero, mul_zero]
  simp_rw [hterm]; rw [Finset.sum_comm]
  have hi_eq : ∀ i : U,
      (∑ s : Finset U, ((1 - d.inclusionProbP i) / d.probOOB i) *
        (∑ s₁ ∈ s.powerset, if i ∈ s \ s₁ then d.jointProb s₁ s * μ (x i) s₁ else 0)) =
      ∑ s : Finset U, ∑ s₁ ∈ s.powerset,
        if i ∉ s then d.jointProb s₁ s * μ (x i) s₁ else 0 := fun i ↦ by
    rw [← Finset.mul_sum]
    have hlhs : ((1 - d.inclusionProbP i) / d.probOOB i) *
        (∑ s : Finset U, ∑ s₁ ∈ s.powerset,
          if i ∈ s \ s₁ then d.jointProb s₁ s * μ (x i) s₁ else 0) =
        (1 - d.inclusionProbP i) * d.condExpectPQGivenOOB i (fun s₁ _ ↦ μ (x i) s₁) := by
      rw [PQDesign.condExpectPQGivenOOB_def]; ring
    rw [hlhs, hRT i, PQDesign.condExpectPQGivenOut_def, d.probNotS_eq_one_sub i]
    exact mul_div_cancel₀ _ (ne_of_gt (sub_pos.mpr (d.inclusionProbP_lt_one i)))
  simp_rw [hi_eq, PQDesign.expectPQ_def]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
  rw [Finset.mul_sum, ← Finset.sum_filter]; congr 1; ext i; simp

/-- **Proposition 1**: Under representative training and sample-homogeneous OOB
probabilities `q_{2i}(s) = Pr(i ∈ s₂ | i ∈ s)`, if `q`-benchmarking `\eqref{OOB-q}` holds for
every sample `s` with `p(s) > 0`, then `μ` is `pq`-unbiased for out-of-sample prediction
`\eqref{unbias-pq}`. -/
theorem isPQUnbiased_of_qBenchmarking (d : PQDesign U) (x : U → X) (y : U → ℝ)
    (μ : X → Finset U → ℝ) (hRT : IsRepresentativeTraining d x μ)
    (hq2 : ∀ s, 0 < d.p s →
      ∀ i ∈ s, d.condInclusionOOBGivenS i s = d.probOOB i / d.inclusionProbP i)
    (hBench : ∀ s, 0 < d.p s →
      ∑ i ∈ s, (1 / d.inclusionProbP i - 1) * d.condExpectQGivenOOB s i (fun s₁ ↦ μ (x i) s₁) =
        ∑ i ∈ s, (1 / d.inclusionProbP i - 1) * y i) :
    IsPQUnbiased d x y μ := by
  rw [isPQUnbiased_def, ← expectP_oobWeighted_eq_expectPQ_outOfSample d x μ hRT hq2,
    ← expectP_ht_inSample_eq_outOfSample d y, PQDesign.expectP_def, PQDesign.expectP_def]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rcases eq_or_lt_of_le (d.p_nonneg s) with hp0 | hppos
  · simp [← hp0]
  · rw [hBench s hppos]

/-- **Corollary 3**: Under the SRS-SRS `pq`-design, `μ` is `pq`-unbiased for
out-of-sample prediction if `∑_{i ∈ s} E_q[μ(x_i, s₁) | i ∈ s₂, s] = ∑_{i ∈ s} y_i` for every
sample `s` of size `n`. -/
theorem srsSrsDesign_isPQUnbiased_of_sum_eq {n n₁ : ℕ}
    (hn₁ : 0 < n₁) (hn₁n : n₁ < n) (hnN : n < Fintype.card U)
    (x : U → X) (y : U → ℝ) (μ : X → Finset U → ℝ)
    (hBench : ∀ s : Finset U, #s = n →
      ∑ i ∈ s, (srsSrsDesign U n n₁ hn₁ hn₁n hnN).condExpectQGivenOOB s i
        (fun s₁ ↦ μ (x i) s₁) = ∑ i ∈ s, y i) :
    IsPQUnbiased (srsSrsDesign U n n₁ hn₁ hn₁n hnN) x y μ := by
  let d := srsSrsDesign U n n₁ hn₁ hn₁n hnN
  refine isPQUnbiased_of_qBenchmarking d x y μ
    (srsSrsDesign_isRepresentativeTraining hn₁ hn₁n hnN x μ)
    (fun _ hp _ hi ↦ srsSrsDesign_condInclusionOOBGivenS_eq_div hn₁ hn₁n hnN hp hi) ?_
  intro s hp
  have hcard := srsSrsDesign_card_eq_of_p_pos hn₁ hn₁n hnN hp
  have hN_pos : (0 : ℝ) < (Fintype.card U : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hw : ∀ i : U, 1 / d.inclusionProbP i - 1 = ((Fintype.card U : ℝ) / (n : ℝ)) - 1 := fun i ↦ by
    rw [srsSrsDesign_inclusionProbP hn₁ hn₁n hnN]; field_simp [ne_of_gt hN_pos, ne_of_gt hn_pos]
  simp_rw [hw, ← Finset.mul_sum]; rw [hBench s hcard]

/-- Rewrite of the `q`-expectation inside `oobTunedShift` (`designUnbiasML.tex:590`):
`E_q[∑_{i ∈ s₂} (1 / π_i - 1) (1 / q_{2i}(s)) μ(x_i, s₁) | s] =
∑_{i ∈ s} (1 / π_i - 1) E_q[μ(x_i, s₁) | i ∈ s₂, s]`. -/
theorem condExpectQGivenS_oobWeighted_eq (d : PQDesign U) (x : U → X)
    (μ : X → Finset U → ℝ) (s : Finset U) :
    d.condExpectQGivenS s (fun s₁ ↦
        ∑ i ∈ s \ s₁, (1 / d.inclusionProbP i - 1) * (1 / d.condInclusionOOBGivenS i s) *
          μ (x i) s₁) =
      ∑ i ∈ s, (1 / d.inclusionProbP i - 1) *
        d.condExpectQGivenOOB s i (fun s₁ ↦ μ (x i) s₁) := by
  rw [PQDesign.condExpectQGivenS_def]
  have hinner : ∀ s₁ ∈ s.powerset,
      d.q s s₁ * (∑ i ∈ s \ s₁,
        (1 / d.inclusionProbP i - 1) * (1 / d.condInclusionOOBGivenS i s) * μ (x i) s₁) =
      ∑ i ∈ s,
        if i ∈ s \ s₁ then
          (1 / d.inclusionProbP i - 1) * (1 / d.condInclusionOOBGivenS i s) *
            (d.q s s₁ * μ (x i) s₁)
        else 0 := fun s₁ _ ↦ by
    rw [Finset.mul_sum, sum_sdiff_eq_sum_ite]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs <;> ring
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [PQDesign.condExpectQGivenOOB_def]
  split_ifs with hq0
  · simp [hq0]
  · have hrew : (∑ s₁ ∈ s.powerset,
        if i ∈ s \ s₁ then
          (1 / d.inclusionProbP i - 1) * (1 / d.condInclusionOOBGivenS i s) *
            (d.q s s₁ * μ (x i) s₁)
        else 0) =
        (∑ s₁ ∈ s.powerset,
          (1 / d.inclusionProbP i - 1) * (if i ∈ s \ s₁ then d.q s s₁ * μ (x i) s₁ else 0)) /
          d.condInclusionOOBGivenS i s := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun s₁ _ ↦ ?_; split_ifs <;> ring
    rw [hrew, ← Finset.mul_sum, mul_div_assoc]

/-- **Proposition 2**: Under representative training, non-census samples
`s ≠ univ` (`n_R > 0`), and sample-homogeneous OOB probabilities `q_{2i}(s) = Pr(i ∈ s₂ | i ∈ s)`,
the OOB-tuned SRB predictor `\tilde{μ}(x, s) = \bar{μ}(x, s) - τ_μ(s)` (`\eqref{OOB-tuned}`) is
`p`-unbiased for out-of-sample prediction. -/
theorem oobTunedPredictor_isPUnbiased (d : PQDesign U) (x : U → X) (y : U → ℝ)
    (μ : X → Finset U → ℝ) (hRT : IsRepresentativeTraining d x μ)
    (hnoncensus : ∀ s, 0 < d.p s → s ≠ Finset.univ)
    (hq2 : ∀ s, 0 < d.p s →
      ∀ i ∈ s, d.condInclusionOOBGivenS i s = d.probOOB i / d.inclusionProbP i) :
    IsPUnbiased d x y (oobTunedPredictor d x y μ) := by
  rw [isPUnbiased_def, PQDesign.expectP_def]
  have hterm : ∀ s : Finset U,
      d.p s * ∑ i ∈ Finset.univ \ s, oobTunedPredictor d x y μ (x i) s =
      (d.p s * ∑ i ∈ Finset.univ \ s, srbPredictor d μ (x i) s) -
        (d.p s * ∑ i ∈ s, (1 / d.inclusionProbP i - 1) *
          d.condExpectQGivenOOB s i (fun s₁ ↦ μ (x i) s₁)) +
        (d.p s * ∑ i ∈ s, (1 / d.inclusionProbP i - 1) * y i) := fun s ↦ by
    rcases eq_or_lt_of_le (d.p_nonneg s) with hp0 | hppos
    · simp [← hp0]
    · have hnR_nonempty : (Finset.univ \ s).Nonempty := Finset.sdiff_nonempty.mpr fun hsub ↦
        hnoncensus s hppos (Finset.eq_univ_of_forall fun a ↦ hsub (Finset.mem_univ a))
      have hnR_ne : (#(Finset.univ \ s) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (ne_of_gt (Finset.card_pos.mpr hnR_nonempty))
      have hsum : (∑ i ∈ Finset.univ \ s, oobTunedPredictor d x y μ (x i) s) =
          (∑ i ∈ Finset.univ \ s, srbPredictor d μ (x i) s) -
            (#(Finset.univ \ s) : ℝ) * oobTunedShift d x y μ s := by
        simp only [oobTunedPredictor_def, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      rw [hsum, oobTunedShift_def, condExpectQGivenS_oobWeighted_eq, ← mul_assoc,
        mul_one_div_cancel hnR_ne, one_mul]; ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hsrb : (∑ s : Finset U, d.p s * ∑ i ∈ Finset.univ \ s, srbPredictor d μ (x i) s) =
      d.expectPQ (fun s₁ s ↦ ∑ i ∈ Finset.univ \ s, μ (x i) s₁) := by
    rw [PQDesign.expectPQ_def]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [srbPredictor_def, PQDesign.condExpectQGivenS_def, PQDesign.jointProb_def]
    rw [Finset.mul_sum]
    have hinner : (∑ i ∈ Finset.univ \ s, d.p s * ∑ s₁ ∈ s.powerset, d.q s s₁ * μ (x i) s₁) =
        ∑ i ∈ Finset.univ \ s, ∑ s₁ ∈ s.powerset, d.q s s₁ * d.p s * μ (x i) s₁ :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s₁ _ ↦ by ring
    rw [hinner, Finset.sum_comm]; refine Finset.sum_congr rfl fun s₁ _ ↦ ?_; rw [Finset.mul_sum]
  have hoob := expectP_oobWeighted_eq_expectPQ_outOfSample d x μ hRT hq2
  have hht := expectP_ht_inSample_eq_outOfSample d y
  rw [PQDesign.expectP_def] at hoob hht
  rw [hsrb, hoob, sub_self, zero_add, hht, PQDesign.expectP_def]

/-- **Corollary 4 (`\label{OOB-SRS}`, shift identity)**: Under the SRS-SRS `pq`-design, for every
sample `s` of size `n`, the OOB-tuning shift `τ_μ(s)` simplifies to
`E_q[(n - n₁)⁻¹ ∑_{i ∈ s₂} (μ(x_i, s₁) - y_i) | s] =
n⁻¹ ∑_{i ∈ s} E_q[μ(x_i, s₁) | i ∈ s₂, s] - n⁻¹ ∑_{i ∈ s} y_i`. -/
theorem srsSrsDesign_oobTunedShift_eq {n n₁ : ℕ}
    (hn₁ : 0 < n₁) (hn₁n : n₁ < n) (hnN : n < Fintype.card U)
    (x : U → X) (y : U → ℝ) (μ : X → Finset U → ℝ) {s : Finset U} (hs : #s = n) :
    oobTunedShift (srsSrsDesign U n n₁ hn₁ hn₁n hnN) x y μ s =
      (srsSrsDesign U n n₁ hn₁ hn₁n hnN).condExpectQGivenS s
        (fun s₁ ↦ (1 / ((n - n₁ : ℕ) : ℝ)) * ∑ i ∈ s \ s₁, (μ (x i) s₁ - y i)) ∧
    (srsSrsDesign U n n₁ hn₁ hn₁n hnN).condExpectQGivenS s
        (fun s₁ ↦ (1 / ((n - n₁ : ℕ) : ℝ)) * ∑ i ∈ s \ s₁, (μ (x i) s₁ - y i)) =
      (1 / (n : ℝ)) * ∑ i ∈ s,
        (srsSrsDesign U n n₁ hn₁ hn₁n hnN).condExpectQGivenOOB s i (fun s₁ ↦ μ (x i) s₁) -
      (1 / (n : ℝ)) * ∑ i ∈ s, y i := by
  let d := srsSrsDesign U n n₁ hn₁ hn₁n hnN
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnn₁_pos : (0 : ℝ) < ((n - n₁ : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNn_pos : (0 : ℝ) < ((Fintype.card U - n : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_pos : (0 : ℝ) < (Fintype.card U : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnR : #(Finset.univ \ s) = Fintype.card U - n := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ s), Finset.card_univ, hs]
  have hw1 : ∀ i : U, 1 / d.inclusionProbP i - 1 = ((Fintype.card U - n : ℕ) : ℝ) / (n : ℝ) :=
    fun i ↦ by
      rw [srsSrsDesign_inclusionProbP hn₁ hn₁n hnN, Nat.cast_sub (le_of_lt hnN)]
      field_simp [ne_of_gt hN_pos, ne_of_gt hn_pos]
  have hw2 : ∀ i ∈ s, d.condInclusionOOBGivenS i s = ((n - n₁ : ℕ) : ℝ) / (n : ℝ) :=
    fun i hi ↦ srsSrsDesign_condInclusionOOBGivenS hn₁ hn₁n hnN hs hi
  have hshift_mid : oobTunedShift d x y μ s =
      (1 / (n : ℝ)) * ∑ i ∈ s, d.condExpectQGivenOOB s i (fun s₁ ↦ μ (x i) s₁) -
        (1 / (n : ℝ)) * ∑ i ∈ s, y i := by
    rw [oobTunedShift_def, condExpectQGivenS_oobWeighted_eq, hnR]
    simp_rw [hw1, ← Finset.mul_sum]; field_simp [ne_of_gt hNn_pos, ne_of_gt hn_pos]
  let c := 1 / ((n - n₁ : ℕ) : ℝ)
  have hq_helper : ∀ g : U → Finset U → ℝ,
      d.condExpectQGivenS s (fun s₁ ↦ c * ∑ i ∈ s \ s₁, g i s₁) =
      ∑ i ∈ s, c * ∑ s₁ ∈ s.powerset, if i ∈ s \ s₁ then d.q s s₁ * g i s₁ else 0 := fun g ↦ by
    rw [PQDesign.condExpectQGivenS_def]
    have hinner : ∀ s₁ ∈ s.powerset, d.q s s₁ * (c * ∑ i ∈ s \ s₁, g i s₁) =
        ∑ i ∈ s, if i ∈ s \ s₁ then c * (d.q s s₁ * g i s₁) else 0 := fun s₁ _ ↦ by
      rw [Finset.mul_sum, Finset.mul_sum, sum_sdiff_eq_sum_ite]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs <;> ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s₁ _ ↦ ?_; split_ifs <;> ring
  have hq_y : d.condExpectQGivenS s (fun s₁ ↦ c * ∑ i ∈ s \ s₁, y i) =
      (1 / (n : ℝ)) * ∑ i ∈ s, y i := by
    rw [hq_helper (fun i _ ↦ y i), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hsum_i : (∑ s₁ ∈ s.powerset, if i ∈ s \ s₁ then d.q s s₁ * y i else 0) =
        d.condInclusionOOBGivenS i s * y i := by
      rw [PQDesign.condInclusionOOBGivenS_def, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s₁ _ ↦ ?_; split_ifs <;> ring
    rw [hsum_i, hw2 i hi]; dsimp [c]; field_simp [ne_of_gt hnn₁_pos, ne_of_gt hn_pos]
  have hq_mu : d.condExpectQGivenS s (fun s₁ ↦ c * ∑ i ∈ s \ s₁, μ (x i) s₁) =
      (1 / (n : ℝ)) * ∑ i ∈ s, d.condExpectQGivenOOB s i (fun s₁ ↦ μ (x i) s₁) := by
    rw [hq_helper (fun i s₁ ↦ μ (x i) s₁), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [PQDesign.condExpectQGivenOOB_def, hw2 i hi]
    rw [ite_eq_right_iff.mpr (fun h' ↦ (ne_of_gt (div_pos hnn₁_pos hn_pos) h').elim)]
    dsimp [c]; field_simp [ne_of_gt hnn₁_pos, ne_of_gt hn_pos]
  have hq_diff : d.condExpectQGivenS s (fun s₁ ↦ c * ∑ i ∈ s \ s₁, (μ (x i) s₁ - y i)) =
      (1 / (n : ℝ)) * ∑ i ∈ s, d.condExpectQGivenOOB s i (fun s₁ ↦ μ (x i) s₁) -
        (1 / (n : ℝ)) * ∑ i ∈ s, y i := by
    rw [← hq_mu, ← hq_y, PQDesign.condExpectQGivenS_def, PQDesign.condExpectQGivenS_def,
      PQDesign.condExpectQGivenS_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s₁ _ ↦ ?_; rw [Finset.sum_sub_distrib]; ring
  exact ⟨hshift_mid.trans hq_diff.symm, hq_diff⟩

/-- Under the SRS-SRS `pq`-design, `oobTunedPredictor` coincides on every sample `s` of size `n`
with `srsOOBTunedSRBPredictor` (`designUnbiasML.tex:246`). -/
theorem srsSrsDesign_oobTunedPredictor_eq_srsOOBTuned {n n₁ : ℕ}
    (hn₁ : 0 < n₁) (hn₁n : n₁ < n) (hnN : n < Fintype.card U)
    (x : U → X) (y : U → ℝ) (μ : X → Finset U → ℝ) (x₀ : X) {s : Finset U} (hs : #s = n) :
    oobTunedPredictor (srsSrsDesign U n n₁ hn₁ hn₁n hnN) x y μ x₀ s =
      srsOOBTunedSRBPredictor (srsSrsDesign U n n₁ hn₁ hn₁n hnN) x y μ x₀ s := by
  have hshift := srsSrsDesign_oobTunedShift_eq hn₁ hn₁n hnN x y μ hs
  rw [oobTunedPredictor_def, srsOOBTunedSRBPredictor_def, sampleMean_def, hs, hshift.1, hshift.2]

/-- **Corollary 4 (`\label{OOB-SRS}`, unbiasedness)**: Under the SRS-SRS `pq`-design, the
OOB-tuned SRB predictor `oobTunedPredictor` is `p`-unbiased for out-of-sample prediction. -/
theorem srsSrsDesign_oobTunedPredictor_isPUnbiased {n n₁ : ℕ}
    (hn₁ : 0 < n₁) (hn₁n : n₁ < n) (hnN : n < Fintype.card U)
    (x : U → X) (y : U → ℝ) (μ : X → Finset U → ℝ) :
    IsPUnbiased (srsSrsDesign U n n₁ hn₁ hn₁n hnN) x y
      (oobTunedPredictor (srsSrsDesign U n n₁ hn₁ hn₁n hnN) x y μ) := by
  refine oobTunedPredictor_isPUnbiased (srsSrsDesign U n n₁ hn₁ hn₁n hnN) x y μ
    (srsSrsDesign_isRepresentativeTraining hn₁ hn₁n hnN x μ) (fun s hp huniv ↦ ?_)
    (fun _ hp _ hi ↦ srsSrsDesign_condInclusionOOBGivenS_eq_div hn₁ hn₁n hnN hp hi)
  have hcard := srsSrsDesign_card_eq_of_p_pos hn₁ hn₁n hnN hp
  rw [huniv, Finset.card_univ] at hcard; omega

end PredictionUnbiasedness

end Papers.arxiv_2606_28795
