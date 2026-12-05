module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinran Fang, Wei Feng, Yanmin Wang, Yunfei
   Chen, Baoquan Ren, Ning Ge, Shi Jin, "Joint Task Orchestration and Resource Optimization for
   SC3 Closed Loop in 6G Networks", arXiv:2603.23217 (v1), https://arxiv.org/abs/2603.23217.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_23217.ClosedLoopModel
public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.Combinatorics.Hall.Basic
public import Mathlib.Data.Nat.Choose.Basic

/-!
# Learning-Optimization-Integrated Actor-Critic (LOAC) Framework

Formalization of the LOAC actor-critic sensor-actuator pairing and resource orchestration
framework from Section III-B and Section IV of Fang et al., "Joint Task Orchestration and
Resource Optimization for $\mathbf{SC}^3$ Closed Loop in 6G Networks" (`arXiv:2603.23217v1`).

## Main declarations

- **Corrected pairing distribution and Algorithm 1**: `maskedPairingDenom`,
  `maskedPairingDenom_eq_sum_sdiff`, `maskedPairingDenom_nonneg`, `maskedPairingDenom_pos`,
  `correctedPairingProb`, `correctedPairingProb_nonneg`,
  `correctedPairingProb_eq_zero_of_not_mem`, `sum_correctedPairingProb_eq_one`,
  `sum_correctedPairingProb_eq_zero_iff`, `correctedPairingProb_le_one`, `IsSequentialSelection`,
  `isSequentialSelection_mem_effSets`, `isSequentialSelection_injective`, `pairingMatrixOfSel`,
  `isSequentialSelection_valid_pairing`, `IsAlg1Attempt`,
  `isSequentialSelection_isAlg1Attempt_of_pos`, `IsAlg1Result`, `isAlg1Result_valid_and_card_le`,
  `exists_injective_pairing_of_hall`, `exists_isSequentialSelection_of_hall`.
- **Actor DNN architecture, feature scaling, and cross-entropy loss**: `leakyRelu`,
  `leakyRelu_of_nonneg`, `leakyRelu_of_neg`, `leakyRelu_zero`, `continuous_leakyRelu`,
  `linearMinMaxNorm`, `linearMinMaxNorm_mem_Icc`, `logMinMaxNorm`, `logMinMaxNorm_mem_Icc`,
  `LoacActorNetwork`, `LoacActorNetwork.HasPaperHiddenDims`, `LoacActorNetwork.encodeSensor`,
  `LoacActorNetwork.encodeActuator`, `LoacActorNetwork.rawScore`,
  `LoacActorNetwork.continuous_rawScore`, `LoacActorNetwork.pairingProb`,
  `LoacActorNetwork.pairingProb_nonneg`, `LoacActorNetwork.pairingProb_pos`,
  `LoacActorNetwork.pairingProb_eq_zero_of_not_mem`, `LoacActorNetwork.sum_pairingProb_eq_one`,
  `LoacActorNetwork.maskedPairingDenom_pos`, `LoacActorNetwork.isSequentialSelection_isAlg1Attempt`,
  `pairingCrossEntropyLoss`, `pairingCrossEntropyLoss_nonneg`,
  `pairingCrossEntropyLoss_actor_nonneg`, `zeroLoacActorNetwork`.
- **Algorithm 2 critic candidate selection**: `IsOptimalCandidate`,
  `exists_isOptimalCandidate`, `isOptimalCandidate_cost_unique`,
  `isOptimalCandidate_le_of_embedding`, `isOptimalCandidate_antitone_minCost`.
- **Computational complexity counts**: `loacSubproblemVarCount`, `loacSubproblemConsCount`,
  `scaRelaxedVarCount`, `scaRelaxedConsCount`, `ipmWorkUnits`, `exhaustiveCandidateCount`,
  `loacSubproblemVarCount_lt_scaRelaxedVarCount`, `loacSubproblemConsCount_lt_scaRelaxedConsCount`,
  `factorial_le_exhaustiveCandidateCount`.
- **Baseline utility matrices and rate benchmarks**: `actuatorEntropyScore`,
  `commFirstSensorScore`, `compFirstSensorScore`, `ccaSensorScore`,
  `ccaSensorScore_eq_convexComb`, `baselineUtilityMatrix`, `sum_baselineUtilityMatrix_col`,
  `maxSumRateObj`, `maxMinRateObj`, `maxMinMarginRateObj`, `IsRateMarginFeasible`,
  `margin_le_maxMinMarginRateObj`, `qosAllocationRatio`.

## Source correspondence

- Section III-B-1, `\eqref{eq:pairing_prob}`--`\eqref{21}` and Algorithm 1:
  `maskedPairingDenom`, `correctedPairingProb`, `IsSequentialSelection`, `pairingMatrixOfSel`,
  `exists_injective_pairing_of_hall`, `IsAlg1Attempt`, `IsAlg1Result`.
- Section IV, `Fig. 7` and column-softmax normalization: `leakyRelu`,
  `linearMinMaxNorm`, `logMinMaxNorm`, `LoacActorNetwork`, `LoacActorNetwork.rawScore`,
  `LoacActorNetwork.pairingProb`, `LoacActorNetwork.maskedPairingDenom_pos`,
  `pairingCrossEntropyLoss`.
- Section III-B-2, `\eqref{25}`--`\eqref{26}` and Algorithm 2:
  `IsOptimalCandidate`, `exists_isOptimalCandidate`, `isOptimalCandidate_cost_unique`,
  `isOptimalCandidate_antitone_minCost`.
- Section III-B-3: `loacSubproblemVarCount`, `loacSubproblemConsCount`,
  `scaRelaxedVarCount`, `scaRelaxedConsCount`, `ipmWorkUnits`, `exhaustiveCandidateCount`.
- Section IV, `Fig. 10`, `Fig. 11`, `Fig. 12`:
  `actuatorEntropyScore`, `commFirstSensorScore`, `compFirstSensorScore`, `ccaSensorScore`,
  `baselineUtilityMatrix`, `maxSumRateObj`, `maxMinRateObj`, `maxMinMarginRateObj`,
  `qosAllocationRatio`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Real Set
open scoped BigOperators

namespace Papers.arxiv_2603_23217

noncomputable section

/-! ### Corrected pairing distribution and Algorithm 1 sequential selection -/

section SequentialPairing

/-- Denominator `∑_{j ∈ S_k} y_{jk}^{raw} · 1_{j ∉ S_selected}` of the masked pairing
probability distribution over unselected effective sensors. -/
def maskedPairingDenom {S K : ℕ} (effSets : Fin K → Finset (Fin S))
    (yRaw : Fin S → Fin K → ℝ) (selected : Finset (Fin S)) (k : Fin K) : ℝ :=
  ∑ j ∈ effSets k, if j ∉ selected then yRaw j k else 0

/-- Definitional formula for `maskedPairingDenom`. -/
theorem maskedPairingDenom_def {S K : ℕ} (effSets : Fin K → Finset (Fin S))
    (yRaw : Fin S → Fin K → ℝ) (selected : Finset (Fin S)) (k : Fin K) :
    maskedPairingDenom effSets yRaw selected k =
      ∑ j ∈ effSets k, if j ∉ selected then yRaw j k else 0 := rfl

/-- Evaluation of `maskedPairingDenom`. -/
@[simp, grind =]
lemma maskedPairingDenom_apply {S K : ℕ} (effSets : Fin K → Finset (Fin S))
    (yRaw : Fin S → Fin K → ℝ) (selected : Finset (Fin S)) (k : Fin K) :
    maskedPairingDenom effSets yRaw selected k =
      ∑ j ∈ effSets k, if j ∉ selected then yRaw j k else 0 := rfl

/-- `maskedPairingDenom` equals the sum of raw scores over unselected effective sensors
`effSets k \ selected`. -/
theorem maskedPairingDenom_eq_sum_sdiff {S K : ℕ} (effSets : Fin K → Finset (Fin S))
    (yRaw : Fin S → Fin K → ℝ) (selected : Finset (Fin S)) (k : Fin K) :
    maskedPairingDenom effSets yRaw selected k = ∑ j ∈ effSets k \ selected, yRaw j k := by
  rw [maskedPairingDenom_def, Finset.sdiff_eq_filter, Finset.sum_filter]

/-- Nonnegativity of `maskedPairingDenom` when raw scores on `effSets k` are nonnegative. -/
theorem maskedPairingDenom_nonneg {S K : ℕ} {effSets : Fin K → Finset (Fin S)}
    {yRaw : Fin S → Fin K → ℝ} {selected : Finset (Fin S)} {k : Fin K}
    (hy : ∀ j ∈ effSets k, 0 ≤ yRaw j k) :
    0 ≤ maskedPairingDenom effSets yRaw selected k := by
  rw [maskedPairingDenom_def]
  refine Finset.sum_nonneg fun j hj ↦ ?_
  split_ifs
  · exact le_rfl
  · exact hy j hj

/-- Strict positivity of `maskedPairingDenom` when `effSets k \ selected` is nonempty and raw
scores on `effSets k` are strictly positive. -/
theorem maskedPairingDenom_pos {S K : ℕ} {effSets : Fin K → Finset (Fin S)}
    {yRaw : Fin S → Fin K → ℝ} {selected : Finset (Fin S)} {k : Fin K}
    (hne : (effSets k \ selected).Nonempty) (hy : ∀ j ∈ effSets k, 0 < yRaw j k) :
    0 < maskedPairingDenom effSets yRaw selected k := by
  rw [maskedPairingDenom_eq_sum_sdiff]
  exact Finset.sum_pos (fun j hj ↦ hy j (Finset.mem_sdiff.mp hj).1) hne

/-- Corrected pairing probability `y_{sk}` for actuator `k` selecting sensor `s` given raw scores
`yRaw` and already-selected sensor set `selected`. -/
def correctedPairingProb {S K : ℕ} (effSets : Fin K → Finset (Fin S))
    (yRaw : Fin S → Fin K → ℝ) (selected : Finset (Fin S)) (s : Fin S) (k : Fin K) : ℝ :=
  (if s ∈ effSets k \ selected then yRaw s k else 0) /
    maskedPairingDenom effSets yRaw selected k

/-- Definitional formula for `correctedPairingProb`. -/
theorem correctedPairingProb_def {S K : ℕ} (effSets : Fin K → Finset (Fin S))
    (yRaw : Fin S → Fin K → ℝ) (selected : Finset (Fin S)) (s : Fin S) (k : Fin K) :
    correctedPairingProb effSets yRaw selected s k =
      (if s ∈ effSets k \ selected then yRaw s k else 0) /
        maskedPairingDenom effSets yRaw selected k := rfl

/-- Evaluation of `correctedPairingProb`. -/
@[simp, grind =]
lemma correctedPairingProb_apply {S K : ℕ} (effSets : Fin K → Finset (Fin S))
    (yRaw : Fin S → Fin K → ℝ) (selected : Finset (Fin S)) (s : Fin S) (k : Fin K) :
    correctedPairingProb effSets yRaw selected s k =
      (if s ∈ effSets k \ selected then yRaw s k else 0) /
        maskedPairingDenom effSets yRaw selected k := rfl

/-- Nonnegativity of `correctedPairingProb` when raw scores on `effSets k` are nonnegative. -/
theorem correctedPairingProb_nonneg {S K : ℕ} {effSets : Fin K → Finset (Fin S)}
    {yRaw : Fin S → Fin K → ℝ} {selected : Finset (Fin S)} {k : Fin K}
    (hy : ∀ j ∈ effSets k, 0 ≤ yRaw j k) (s : Fin S) :
    0 ≤ correctedPairingProb effSets yRaw selected s k := by
  rw [correctedPairingProb_def]
  refine div_nonneg ?_ (maskedPairingDenom_nonneg hy)
  split_ifs with hs
  · exact hy s (Finset.mem_sdiff.mp hs).1
  · exact le_rfl (a := (0 : ℝ))

/-- `correctedPairingProb` vanishes for any sensor `s ∉ effSets k \ selected`. -/
theorem correctedPairingProb_eq_zero_of_not_mem {S K : ℕ} {effSets : Fin K → Finset (Fin S)}
    {yRaw : Fin S → Fin K → ℝ} {selected : Finset (Fin S)} {s : Fin S} {k : Fin K}
    (hs : s ∉ effSets k \ selected) :
    correctedPairingProb effSets yRaw selected s k = 0 := by
  simp [hs]

/-- `correctedPairingProb` vanishes outside the effective sensor set `effSets k`. -/
theorem correctedPairingProb_eq_zero_of_not_mem_effSets {S K : ℕ}
    {effSets : Fin K → Finset (Fin S)} {yRaw : Fin S → Fin K → ℝ} {selected : Finset (Fin S)}
    {s : Fin S} {k : Fin K} (hs : s ∉ effSets k) :
    correctedPairingProb effSets yRaw selected s k = 0 :=
  correctedPairingProb_eq_zero_of_not_mem fun h ↦ hs (Finset.mem_sdiff.mp h).1

/-- `correctedPairingProb` vanishes for any sensor `s ∈ selected` already chosen earlier. -/
theorem correctedPairingProb_eq_zero_of_mem_selected {S K : ℕ}
    {effSets : Fin K → Finset (Fin S)} {yRaw : Fin S → Fin K → ℝ} {selected : Finset (Fin S)}
    {s : Fin S} {k : Fin K} (hs : s ∈ selected) :
    correctedPairingProb effSets yRaw selected s k = 0 :=
  correctedPairingProb_eq_zero_of_not_mem fun h ↦ (Finset.mem_sdiff.mp h).2 hs

/-- Each entry of `correctedPairingProb` is at most `1` when raw scores on `effSets k` are
nonnegative. -/
theorem correctedPairingProb_le_one {S K : ℕ} {effSets : Fin K → Finset (Fin S)}
    {yRaw : Fin S → Fin K → ℝ} {selected : Finset (Fin S)} {k : Fin K}
    (hy : ∀ j ∈ effSets k, 0 ≤ yRaw j k) (s : Fin S) :
    correctedPairingProb effSets yRaw selected s k ≤ 1 := by
  rw [correctedPairingProb_def, maskedPairingDenom_eq_sum_sdiff]
  refine div_le_one_of_le₀ ?_
    (Finset.sum_nonneg fun j hj ↦ hy j (Finset.mem_sdiff.mp hj).1)
  split_ifs with hs
  · exact Finset.single_le_sum (fun j hj ↦ hy j (Finset.mem_sdiff.mp hj).1) hs
  · exact Finset.sum_nonneg fun j hj ↦ hy j (Finset.mem_sdiff.mp hj).1

/-- Column normalization of `correctedPairingProb`: whenever `0 < maskedPairingDenom`, the
corrected probabilities over all `s : Fin S` sum to `1`. -/
theorem sum_correctedPairingProb_eq_one {S K : ℕ} {effSets : Fin K → Finset (Fin S)}
    {yRaw : Fin S → Fin K → ℝ} {selected : Finset (Fin S)} {k : Fin K}
    (hden : 0 < maskedPairingDenom effSets yRaw selected k) :
    ∑ s : Fin S, correctedPairingProb effSets yRaw selected s k = 1 := by
  simp_rw [correctedPairingProb_def]
  rw [← Finset.sum_div, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    ← maskedPairingDenom_eq_sum_sdiff]
  exact div_self hden.ne'

/-- When raw scores on `effSets k` are nonnegative, vanishing of the column sum
`∑ s ∈ effSets k, correctedPairingProb ... s k = 0` holds if and only if
`maskedPairingDenom ... k = 0`, matching the early-termination failure test in sequential
pairing generation. -/
theorem sum_correctedPairingProb_eq_zero_iff {S K : ℕ} {effSets : Fin K → Finset (Fin S)}
    {yRaw : Fin S → Fin K → ℝ} {selected : Finset (Fin S)} {k : Fin K}
    (hy : ∀ j ∈ effSets k, 0 ≤ yRaw j k) :
    (∑ s ∈ effSets k, correctedPairingProb effSets yRaw selected s k = 0) ↔
      maskedPairingDenom effSets yRaw selected k = 0 := by
  have hden_nn : 0 ≤ maskedPairingDenom effSets yRaw selected k := maskedPairingDenom_nonneg hy
  constructor
  · intro hsum
    by_contra hne
    have hden_pos : 0 < maskedPairingDenom effSets yRaw selected k :=
      lt_of_le_of_ne hden_nn (Ne.symm hne)
    have hsum_univ := sum_correctedPairingProb_eq_one hden_pos
    have hsum_eff : ∑ s ∈ effSets k, correctedPairingProb effSets yRaw selected s k = 1 := by
      rw [← hsum_univ]
      exact Finset.sum_subset (Finset.subset_univ _) fun s _ hs ↦
        correctedPairingProb_eq_zero_of_not_mem_effSets hs
    linarith
  · intro hden_zero
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    rw [correctedPairingProb_def, hden_zero, div_zero]

/-- Valid sequential selection trace `sel : Fin K → Fin S` along actuator permutation
`perm : Equiv.Perm (Fin K)`: at step `m`, actuator `perm m` selects a sensor in
`effSets (perm m)` not yet chosen by any earlier actuator `perm j` (`j < m`). -/
def IsSequentialSelection {S K : ℕ} (effSets : Fin K → Finset (Fin S))
    (perm : Equiv.Perm (Fin K)) (sel : Fin K → Fin S) : Prop :=
  ∀ m : Fin K, sel (perm m) ∈ effSets (perm m) \
    Finset.image (fun j : Fin m ↦ sel (perm ⟨j.1, lt_trans j.2 m.2⟩)) Finset.univ

/-- Definitional formula for `IsSequentialSelection`. -/
theorem isSequentialSelection_def {S K : ℕ} (effSets : Fin K → Finset (Fin S))
    (perm : Equiv.Perm (Fin K)) (sel : Fin K → Fin S) :
    IsSequentialSelection effSets perm sel =
      ∀ m : Fin K, sel (perm m) ∈ effSets (perm m) \
        Finset.image (fun j : Fin m ↦ sel (perm ⟨j.1, lt_trans j.2 m.2⟩)) Finset.univ := rfl

/-- Characterization of `IsSequentialSelection`. -/
@[simp, grind =]
lemma isSequentialSelection_iff {S K : ℕ} {effSets : Fin K → Finset (Fin S)}
    {perm : Equiv.Perm (Fin K)} {sel : Fin K → Fin S} :
    IsSequentialSelection effSets perm sel ↔
      ∀ m : Fin K, sel (perm m) ∈ effSets (perm m) \
        Finset.image (fun j : Fin m ↦ sel (perm ⟨j.1, lt_trans j.2 m.2⟩)) Finset.univ :=
  Iff.rfl

/-- Every actuator `k` in a valid sequential selection is paired with a sensor in its effective
sensor set `effSets k`. -/
theorem isSequentialSelection_mem_effSets {S K : ℕ} {effSets : Fin K → Finset (Fin S)}
    {perm : Equiv.Perm (Fin K)} {sel : Fin K → Fin S}
    (hsel : IsSequentialSelection effSets perm sel) (k : Fin K) :
    sel k ∈ effSets k := by
  have hm := (Finset.mem_sdiff.mp (hsel (perm.symm k))).1
  simpa only [Equiv.apply_symm_apply] using hm

/-- Every valid sequential selection is injective, ensuring each sensor is assigned to at most
one actuator. -/
theorem isSequentialSelection_injective {S K : ℕ} {effSets : Fin K → Finset (Fin S)}
    {perm : Equiv.Perm (Fin K)} {sel : Fin K → Fin S}
    (hsel : IsSequentialSelection effSets perm sel) :
    Function.Injective sel := by
  intro k₁ k₂ heq
  set m₁ := perm.symm k₁
  set m₂ := perm.symm k₂
  rcases lt_trichotomy m₁.1 m₂.1 with hlt | heq_idx | hgt
  · exfalso
    have hnot := (Finset.mem_sdiff.mp (hsel m₂)).2
    refine hnot (Finset.mem_image.mpr ⟨⟨m₁.1, hlt⟩, Finset.mem_univ _, ?_⟩)
    have h1 : (⟨m₁.1, lt_trans hlt m₂.2⟩ : Fin K) = m₁ := rfl
    rw [h1]
    simp only [m₁, m₂, Equiv.apply_symm_apply, heq]
  · have hm : m₁ = m₂ := Fin.ext heq_idx
    simpa only [m₁, m₂, Equiv.apply_symm_apply] using congrArg perm hm
  · exfalso
    have hnot := (Finset.mem_sdiff.mp (hsel m₁)).2
    refine hnot (Finset.mem_image.mpr ⟨⟨m₂.1, hgt⟩, Finset.mem_univ _, ?_⟩)
    have h2 : (⟨m₂.1, lt_trans hgt m₁.2⟩ : Fin K) = m₂ := rfl
    rw [h2]
    simp only [m₁, m₂, Equiv.apply_symm_apply, heq]

/-- Binary pairing matrix `a_{sk} = 1_{s = sel k}` induced by a sensor selection
`sel : Fin K → Fin S`. -/
def pairingMatrixOfSel {S K : ℕ} (sel : Fin K → Fin S) (s : Fin S) (k : Fin K) : ℝ :=
  if s = sel k then 1 else 0

/-- Definitional formula for `pairingMatrixOfSel`. -/
theorem pairingMatrixOfSel_def {S K : ℕ} (sel : Fin K → Fin S) (s : Fin S) (k : Fin K) :
    pairingMatrixOfSel sel s k = if s = sel k then 1 else 0 := rfl

/-- Evaluation of `pairingMatrixOfSel`. -/
@[simp, grind =]
lemma pairingMatrixOfSel_apply {S K : ℕ} (sel : Fin K → Fin S) (s : Fin S) (k : Fin K) :
    pairingMatrixOfSel sel s k = if s = sel k then 1 else 0 := rfl

/-- Every valid sequential trace `sel` produces a valid binary one-to-one pairing matrix
`pairingMatrixOfSel sel` satisfying row-sum `≤ 1`, column-sum `= 1`, effective-set masking,
and `{0, 1}` integrality. -/
theorem isSequentialSelection_valid_pairing {S K : ℕ} {effSets : Fin K → Finset (Fin S)}
    {perm : Equiv.Perm (Fin K)} {sel : Fin K → Fin S}
    (hsel : IsSequentialSelection effSets perm sel) :
    (∀ s : Fin S, ∑ k : Fin K, pairingMatrixOfSel sel s k ≤ 1) ∧
      (∀ k : Fin K, ∑ s : Fin S, pairingMatrixOfSel sel s k = 1) ∧
      (∀ (s : Fin S) (k : Fin K), s ∉ effSets k → pairingMatrixOfSel sel s k = 0) ∧
      (∀ (s : Fin S) (k : Fin K), pairingMatrixOfSel sel s k ∈ ({0, 1} : Set ℝ)) := by
  have hinj := isSequentialSelection_injective hsel
  have hmem := isSequentialSelection_mem_effSets hsel
  refine ⟨fun s ↦ ?_, fun k ↦ ?_, fun s k hs ↦ ?_, fun s k ↦ ?_⟩
  · by_cases hex : ∃ k₀ : Fin K, s = sel k₀
    · rcases hex with ⟨k₀, rfl⟩
      have hsum : ∑ k : Fin K, pairingMatrixOfSel sel (sel k₀) k = 1 := by
        rw [Finset.sum_eq_single k₀]
        · simp
        · intro k _ hne
          simp [hinj.ne hne.symm]
        · intro h
          exact False.elim (h (Finset.mem_univ k₀))
      linarith
    · push Not at hex
      have hsum : ∑ k : Fin K, pairingMatrixOfSel sel s k = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by simp [hex k]
      linarith
  · simp
  · have hne : s ≠ sel k := fun h ↦ hs (h ▸ hmem k)
    simp [hne]
  · rw [pairingMatrixOfSel_def]
    split_ifs <;> simp

/-- Valid positive-probability sequential pairing attempt for raw score matrix `yRaw`: at every
step `m` along `perm`, the chosen sensor `sel (perm m)` lies in the available set
`effSets (perm m) \ S_selected` and receives strictly positive corrected selection probability
(so in particular `0 < ∑ s ∈ effSets (perm m), correctedPairingProb ... = 1`). -/
def IsAlg1Attempt {S K : ℕ} (effSets : Fin K → Finset (Fin S)) (yRaw : Fin S → Fin K → ℝ)
    (perm : Equiv.Perm (Fin K)) (sel : Fin K → Fin S) : Prop :=
  IsSequentialSelection effSets perm sel ∧
    ∀ m : Fin K,
      let selected : Finset (Fin S) :=
        Finset.image (fun j : Fin m ↦ sel (perm ⟨j.1, lt_trans j.2 m.2⟩)) Finset.univ
      0 < correctedPairingProb effSets yRaw selected (sel (perm m)) (perm m)

/-- Definitional formula for `IsAlg1Attempt`. -/
theorem isAlg1Attempt_def {S K : ℕ} (effSets : Fin K → Finset (Fin S)) (yRaw : Fin S → Fin K → ℝ)
    (perm : Equiv.Perm (Fin K)) (sel : Fin K → Fin S) :
    IsAlg1Attempt effSets yRaw perm sel =
      (IsSequentialSelection effSets perm sel ∧
        ∀ m : Fin K,
          let selected : Finset (Fin S) :=
            Finset.image (fun j : Fin m ↦ sel (perm ⟨j.1, lt_trans j.2 m.2⟩)) Finset.univ
          0 < correctedPairingProb effSets yRaw selected (sel (perm m)) (perm m)) := rfl

/-- Characterization of `IsAlg1Attempt`. -/
@[simp, grind =]
lemma isAlg1Attempt_iff {S K : ℕ} {effSets : Fin K → Finset (Fin S)}
    {yRaw : Fin S → Fin K → ℝ} {perm : Equiv.Perm (Fin K)} {sel : Fin K → Fin S} :
    IsAlg1Attempt effSets yRaw perm sel ↔
      IsSequentialSelection effSets perm sel ∧
        ∀ m : Fin K,
          let selected : Finset (Fin S) :=
            Finset.image (fun j : Fin m ↦ sel (perm ⟨j.1, lt_trans j.2 m.2⟩)) Finset.univ
          0 < correctedPairingProb effSets yRaw selected (sel (perm m)) (perm m) :=
  Iff.rfl

/-- Every sequential selection trace under strictly positive effective raw scores is automatically
a positive-probability `IsAlg1Attempt` with normalized step distributions summing to `1`. -/
theorem isSequentialSelection_isAlg1Attempt_of_pos {S K : ℕ} {effSets : Fin K → Finset (Fin S)}
    {yRaw : Fin S → Fin K → ℝ} {perm : Equiv.Perm (Fin K)} {sel : Fin K → Fin S}
    (hy : ∀ k s, s ∈ effSets k → 0 < yRaw s k)
    (hsel : IsSequentialSelection effSets perm sel) :
    IsAlg1Attempt effSets yRaw perm sel ∧
      ∀ m : Fin K,
        let selected : Finset (Fin S) :=
          Finset.image (fun j : Fin m ↦ sel (perm ⟨j.1, lt_trans j.2 m.2⟩)) Finset.univ
        ∑ s ∈ effSets (perm m), correctedPairingProb effSets yRaw selected s (perm m) = 1 := by
  refine ⟨⟨hsel, fun m ↦ ?_⟩, fun m ↦ ?_⟩
  · dsimp only
    set selected : Finset (Fin S) :=
      Finset.image (fun j : Fin m ↦ sel (perm ⟨j.1, lt_trans j.2 m.2⟩)) Finset.univ
    have hmem : sel (perm m) ∈ effSets (perm m) \ selected := hsel m
    have hden : 0 < maskedPairingDenom effSets yRaw selected (perm m) :=
      maskedPairingDenom_pos ⟨sel (perm m), hmem⟩ fun j hj ↦ hy (perm m) j hj
    simp only [correctedPairingProb_def, hmem, ↓reduceIte]
    exact div_pos (hy (perm m) (sel (perm m)) (Finset.mem_sdiff.mp hmem).1) hden
  · dsimp only
    set selected : Finset (Fin S) :=
      Finset.image (fun j : Fin m ↦ sel (perm ⟨j.1, lt_trans j.2 m.2⟩)) Finset.univ
    have hmem : sel (perm m) ∈ effSets (perm m) \ selected := hsel m
    have hden : 0 < maskedPairingDenom effSets yRaw selected (perm m) :=
      maskedPairingDenom_pos ⟨sel (perm m), hmem⟩ fun j hj ↦ hy (perm m) j hj
    rw [← sum_correctedPairingProb_eq_one hden]
    exact Finset.sum_subset (Finset.subset_univ _) fun s _ hs ↦
      correctedPairingProb_eq_zero_of_not_mem_effSets hs

/-- Output invariant of generating `I` distinct pairing solutions within `nMax` attempts per
solution: every candidate `i : Fin I` arises from a valid `IsAlg1Attempt` within attempt budget
`attemptIdx i < nMax`, and all `I` pairing matrices are pairwise distinct (`Injective`). -/
def IsAlg1Result {S K I : ℕ} (effSets : Fin K → Finset (Fin S)) (yRaw : Fin S → Fin K → ℝ)
    (nMax : ℕ) (attemptIdx : Fin I → ℕ) (perms : Fin I → Equiv.Perm (Fin K))
    (sels : Fin I → Fin K → Fin S) : Prop :=
  (∀ i : Fin I, attemptIdx i < nMax) ∧
    (∀ i : Fin I, IsAlg1Attempt effSets yRaw (perms i) (sels i)) ∧
    Function.Injective (fun i : Fin I ↦ pairingMatrixOfSel (sels i))

/-- Definitional formula for `IsAlg1Result`. -/
theorem isAlg1Result_def {S K I : ℕ} (effSets : Fin K → Finset (Fin S))
    (yRaw : Fin S → Fin K → ℝ) (nMax : ℕ) (attemptIdx : Fin I → ℕ)
    (perms : Fin I → Equiv.Perm (Fin K)) (sels : Fin I → Fin K → Fin S) :
    IsAlg1Result effSets yRaw nMax attemptIdx perms sels =
      ((∀ i : Fin I, attemptIdx i < nMax) ∧
        (∀ i : Fin I, IsAlg1Attempt effSets yRaw (perms i) (sels i)) ∧
        Function.Injective (fun i : Fin I ↦ pairingMatrixOfSel (sels i))) := rfl

/-- Characterization of `IsAlg1Result`. -/
@[simp, grind =]
lemma isAlg1Result_iff {S K I : ℕ} {effSets : Fin K → Finset (Fin S)}
    {yRaw : Fin S → Fin K → ℝ} {nMax : ℕ} {attemptIdx : Fin I → ℕ}
    {perms : Fin I → Equiv.Perm (Fin K)} {sels : Fin I → Fin K → Fin S} :
    IsAlg1Result effSets yRaw nMax attemptIdx perms sels ↔
      (∀ i : Fin I, attemptIdx i < nMax) ∧
        (∀ i : Fin I, IsAlg1Attempt effSets yRaw (perms i) (sels i)) ∧
        Function.Injective (fun i : Fin I ↦ pairingMatrixOfSel (sels i)) :=
  Iff.rfl

/-- Every generated candidate in an `IsAlg1Result` yields a valid one-to-one binary pairing matrix,
and the total candidate count `I` is bounded above by the valid assignment pool size `I ≤ S^K`. -/
theorem isAlg1Result_valid_and_card_le {S K I : ℕ} {effSets : Fin K → Finset (Fin S)}
    {yRaw : Fin S → Fin K → ℝ} {nMax : ℕ} {attemptIdx : Fin I → ℕ}
    {perms : Fin I → Equiv.Perm (Fin K)} {sels : Fin I → Fin K → Fin S}
    (hres : IsAlg1Result effSets yRaw nMax attemptIdx perms sels) :
    (∀ i : Fin I,
      (∀ s : Fin S, ∑ k : Fin K, pairingMatrixOfSel (sels i) s k ≤ 1) ∧
        (∀ k : Fin K, ∑ s : Fin S, pairingMatrixOfSel (sels i) s k = 1) ∧
        (∀ (s : Fin S) (k : Fin K), s ∉ effSets k → pairingMatrixOfSel (sels i) s k = 0) ∧
        (∀ (s : Fin S) (k : Fin K), pairingMatrixOfSel (sels i) s k ∈ ({0, 1} : Set ℝ))) ∧
      I ≤ Fintype.card (Fin K → Fin S) := by
  refine ⟨fun i ↦ isSequentialSelection_valid_pairing (hres.2.1 i).1, ?_⟩
  have hinj_sel : Function.Injective sels := by
    intro i j hij
    exact hres.2.2 (congrArg pairingMatrixOfSel hij)
  simpa using Fintype.card_le_of_injective sels hinj_sel

/-- Hall's marriage existence criterion for valid sensor-actuator pairings: there exists an
injective pairing `sel : Fin K → Fin S` with `sel k ∈ effSets k` for all `k` if and only if
every subset `J` of actuators has at least `#J` compatible sensors in `⋃_{k ∈ J} effSets k`. -/
theorem exists_injective_pairing_of_hall {S K : ℕ} (effSets : Fin K → Finset (Fin S)) :
    (∀ J : Finset (Fin K), J.card ≤ (J.biUnion effSets).card) ↔
      ∃ sel : Fin K → Fin S, Function.Injective sel ∧ ∀ k : Fin K, sel k ∈ effSets k :=
  Finset.all_card_le_biUnion_card_iff_exists_injective effSets

/-- Under Hall's marriage condition, for every actuator permutation `perm : Equiv.Perm (Fin K)`
there exists a valid sequential selection trace `sel`. -/
theorem exists_isSequentialSelection_of_hall {S K : ℕ} (effSets : Fin K → Finset (Fin S))
    (hhall : ∀ J : Finset (Fin K), J.card ≤ (J.biUnion effSets).card)
    (perm : Equiv.Perm (Fin K)) :
    ∃ sel : Fin K → Fin S, IsSequentialSelection effSets perm sel := by
  obtain ⟨sel, hinj, hmem⟩ := (exists_injective_pairing_of_hall effSets).mp hhall
  refine ⟨sel, fun m ↦ Finset.mem_sdiff.mpr ⟨hmem (perm m), fun himg ↦ ?_⟩⟩
  rcases Finset.mem_image.mp himg with ⟨j, _, hj⟩
  have hpi : perm ⟨j.1, lt_trans j.2 m.2⟩ = perm m := hinj hj
  have hidx : (⟨j.1, lt_trans j.2 m.2⟩ : Fin K) = m := perm.injective hpi
  exact Nat.ne_of_lt j.2 (congrArg Fin.val hidx)

end SequentialPairing

/-! ### Actor DNN architecture, feature normalization, and cross-entropy loss -/

section ActorNetwork

/-- LeakyReLU activation function with negative-slope coefficient `α`:
`leakyRelu α x = x` for `0 ≤ x` and `α * x` for `x < 0`. -/
def leakyRelu (α x : ℝ) : ℝ :=
  if 0 ≤ x then x else α * x

/-- Definitional formula for `leakyRelu`. -/
theorem leakyRelu_def (α x : ℝ) :
    leakyRelu α x = if 0 ≤ x then x else α * x := rfl

/-- Evaluation of `leakyRelu`. -/
@[simp, grind =]
lemma leakyRelu_apply (α x : ℝ) :
    leakyRelu α x = if 0 ≤ x then x else α * x := rfl

/-- On nonnegative inputs `0 ≤ x`, `leakyRelu α x = x`. -/
theorem leakyRelu_of_nonneg (α : ℝ) {x : ℝ} (hx : 0 ≤ x) : leakyRelu α x = x := by
  simp [hx]

/-- On strictly negative inputs `x < 0`, `leakyRelu α x = α * x`. -/
theorem leakyRelu_of_neg (α : ℝ) {x : ℝ} (hx : x < 0) : leakyRelu α x = α * x := by
  simp [not_le.mpr hx]

/-- At `x = 0`, `leakyRelu α 0 = 0`. -/
theorem leakyRelu_zero (α : ℝ) : leakyRelu α 0 = 0 := by
  simp

/-- Continuity of `leakyRelu α` on `ℝ` for every negative slope `α : ℝ`. -/
theorem continuous_leakyRelu (α : ℝ) : Continuous (leakyRelu α) := by
  have heq : leakyRelu α = fun x : ℝ ↦ max 0 x + α * min 0 x := by
    funext x
    rw [leakyRelu_def]
    split_ifs with hx
    · rw [max_eq_right hx, min_eq_left hx, mul_zero, add_zero]
    · have hlt : x ≤ 0 := le_of_not_ge hx
      rw [max_eq_left hlt, min_eq_right hlt, zero_add]
  rw [heq]
  fun_prop

/-- Linear min-max feature normalization `(x - xMin) / (xMax - xMin)` for bounded features
such as intrinsic entropy `log_2 |det A_k|`. -/
def linearMinMaxNorm (xMin xMax x : ℝ) : ℝ :=
  (x - xMin) / (xMax - xMin)

/-- Definitional formula for `linearMinMaxNorm`. -/
theorem linearMinMaxNorm_def (xMin xMax x : ℝ) :
    linearMinMaxNorm xMin xMax x = (x - xMin) / (xMax - xMin) := rfl

/-- Evaluation of `linearMinMaxNorm`. -/
@[simp, grind =]
lemma linearMinMaxNorm_apply (xMin xMax x : ℝ) :
    linearMinMaxNorm xMin xMax x = (x - xMin) / (xMax - xMin) := rfl

/-- Whenever `xMin < xMax` and `x ∈ [xMin, xMax]`, `linearMinMaxNorm xMin xMax x ∈ [0, 1]`. -/
theorem linearMinMaxNorm_mem_Icc {xMin xMax x : ℝ} (hMinMax : xMin < xMax)
    (hx : x ∈ Set.Icc xMin xMax) :
    linearMinMaxNorm xMin xMax x ∈ Set.Icc 0 1 := by
  have hden : 0 < xMax - xMin := sub_pos.mpr hMinMax
  rw [linearMinMaxNorm_def, Set.mem_Icc]
  exact ⟨div_nonneg (sub_nonneg.mpr hx.1) hden.le,
    (div_le_one hden).mpr (sub_le_sub_right hx.2 xMin)⟩

/-- Logarithmic min-max feature normalization
`(log_10 x - log_10 xMin) / (log_10 xMax - log_10 xMin)` for positive quantities spanning orders
of magnitude (such as channel gains and computational intensities). -/
def logMinMaxNorm (xMin xMax x : ℝ) : ℝ :=
  (Real.logb 10 x - Real.logb 10 xMin) / (Real.logb 10 xMax - Real.logb 10 xMin)

/-- Definitional formula for `logMinMaxNorm`. -/
theorem logMinMaxNorm_def (xMin xMax x : ℝ) :
    logMinMaxNorm xMin xMax x =
      (Real.logb 10 x - Real.logb 10 xMin) / (Real.logb 10 xMax - Real.logb 10 xMin) := rfl

/-- Evaluation of `logMinMaxNorm`. -/
@[simp, grind =]
lemma logMinMaxNorm_apply (xMin xMax x : ℝ) :
    logMinMaxNorm xMin xMax x =
      (Real.logb 10 x - Real.logb 10 xMin) / (Real.logb 10 xMax - Real.logb 10 xMin) := rfl

/-- Whenever `0 < xMin < xMax` and `x ∈ [xMin, xMax]`, `logMinMaxNorm xMin xMax x ∈ [0, 1]`. -/
theorem logMinMaxNorm_mem_Icc {xMin xMax x : ℝ} (hMin : 0 < xMin) (hMinMax : xMin < xMax)
    (hx : x ∈ Set.Icc xMin xMax) :
    logMinMaxNorm xMin xMax x ∈ Set.Icc 0 1 := by
  have hlt : Real.logb 10 xMin < Real.logb 10 xMax :=
    Real.logb_lt_logb (by norm_num) hMin hMinMax
  have hle1 : Real.logb 10 xMin ≤ Real.logb 10 x :=
    (Real.logb_le_logb (by norm_num) hMin (lt_of_lt_of_le hMin hx.1)).mpr hx.1
  have hle2 : Real.logb 10 x ≤ Real.logb 10 xMax :=
    (Real.logb_le_logb (by norm_num) (lt_of_lt_of_le hMin hx.1)
      (lt_of_lt_of_le hMin (hx.1.trans hx.2))).mpr hx.2
  rw [logMinMaxNorm_def]
  exact linearMinMaxNorm_mem_Icc hlt ⟨hle1, hle2⟩

/-- Deep neural network architecture of the LOAC actor module: a sensor-trait encoder
(`ℝ^2 → ℝ^{128}`), an actuator-trait encoder (`ℝ^2 → ℝ^{128}`), a pairing network
(`ℝ^{256} → ℝ^1`), and LeakyReLU negative slope `slope`. -/
@[ext]
structure LoacActorNetwork where
  /-- Sensor-trait encoder mapping normalized `[|h_s^u|^2, γ_s]` to `ℝ^{128}`. -/
  sensorEncoder : NeuralNetwork.ANN
  /-- Actuator-trait encoder mapping normalized `[|h_k^d|^2, log_2 |det A_k|]` to `ℝ^{128}`. -/
  actuatorEncoder : NeuralNetwork.ANN
  /-- Pairing network mapping concatenated sensor-actuator embeddings in `ℝ^{256}` to `ℝ^1`. -/
  pairingNet : NeuralNetwork.ANN
  /-- Negative-slope coefficient `α` of the LeakyReLU activation (`0.1` in the reference model). -/
  slope : ℝ
  /-- Sensor encoder input dimension equals `2`. -/
  hSensorIn : sensorEncoder.inDim = 2
  /-- Sensor encoder output dimension equals `128`. -/
  hSensorOut : sensorEncoder.outDim = 128
  /-- Actuator encoder input dimension equals `2`. -/
  hActuatorIn : actuatorEncoder.inDim = 2
  /-- Actuator encoder output dimension equals `128`. -/
  hActuatorOut : actuatorEncoder.outDim = 128
  /-- Pairing network input dimension equals `256`. -/
  hPairingIn : pairingNet.inDim = 256
  /-- Pairing network output dimension equals `1`. -/
  hPairingOut : pairingNet.outDim = 1

namespace LoacActorNetwork

/-- Predicate capturing the hidden layer widths `[128]` for the sensor and actuator encoders,
`[512, 256, 128]` for the pairing network, and LeakyReLU negative slope `0.1`. -/
def HasPaperHiddenDims (net : LoacActorNetwork) : Prop :=
  net.sensorEncoder.hiddenDim = [128] ∧
    net.actuatorEncoder.hiddenDim = [128] ∧
    net.pairingNet.hiddenDim = [512, 256, 128] ∧
    net.slope = 1 / 10

/-- Definitional formula for `LoacActorNetwork.HasPaperHiddenDims`. -/
theorem hasPaperHiddenDims_def (net : LoacActorNetwork) :
    net.HasPaperHiddenDims =
      (net.sensorEncoder.hiddenDim = [128] ∧
        net.actuatorEncoder.hiddenDim = [128] ∧
        net.pairingNet.hiddenDim = [512, 256, 128] ∧
        net.slope = 1 / 10) := rfl

/-- Characterization of `LoacActorNetwork.HasPaperHiddenDims`. -/
@[simp, grind =]
lemma hasPaperHiddenDims_iff (net : LoacActorNetwork) :
    net.HasPaperHiddenDims ↔
      net.sensorEncoder.hiddenDim = [128] ∧
        net.actuatorEncoder.hiddenDim = [128] ∧
        net.pairingNet.hiddenDim = [512, 256, 128] ∧
        net.slope = 1 / 10 :=
  Iff.rfl

/-- Encoded 128-dimensional feature vector of a normalized 2-dimensional sensor trait vector. -/
def encodeSensor (net : LoacActorNetwork) (xSensor : Fin 2 → ℝ) : Fin 128 → ℝ :=
  net.sensorEncoder.realizeAt (leakyRelu net.slope) net.hSensorIn net.hSensorOut xSensor

/-- Definitional formula for `LoacActorNetwork.encodeSensor`. -/
theorem encodeSensor_def (net : LoacActorNetwork) (xSensor : Fin 2 → ℝ) :
    net.encodeSensor xSensor =
      net.sensorEncoder.realizeAt (leakyRelu net.slope) net.hSensorIn net.hSensorOut xSensor :=
  rfl

/-- Encoded 128-dimensional feature vector of a normalized 2-dimensional actuator trait vector. -/
def encodeActuator (net : LoacActorNetwork) (xActuator : Fin 2 → ℝ) : Fin 128 → ℝ :=
  net.actuatorEncoder.realizeAt (leakyRelu net.slope) net.hActuatorIn net.hActuatorOut xActuator

/-- Definitional formula for `LoacActorNetwork.encodeActuator`. -/
theorem encodeActuator_def (net : LoacActorNetwork) (xActuator : Fin 2 → ℝ) :
    net.encodeActuator xActuator =
      net.actuatorEncoder.realizeAt (leakyRelu net.slope) net.hActuatorIn net.hActuatorOut
        xActuator :=
  rfl

/-- Unnormalized pairing score `y_{sk}^{raw}` produced by feeding the concatenated sensor and
actuator embeddings into `net.pairingNet`. -/
def rawScore {S K : ℕ} (net : LoacActorNetwork)
    (xSensor : Fin S → Fin 2 → ℝ) (xActuator : Fin K → Fin 2 → ℝ)
    (s : Fin S) (k : Fin K) : ℝ :=
  net.pairingNet.realizeAt (leakyRelu net.slope) net.hPairingIn net.hPairingOut
    (Fin.append (net.encodeSensor (xSensor s)) (net.encodeActuator (xActuator k))) 0

/-- Definitional formula for `LoacActorNetwork.rawScore`. -/
theorem rawScore_def {S K : ℕ} (net : LoacActorNetwork)
    (xSensor : Fin S → Fin 2 → ℝ) (xActuator : Fin K → Fin 2 → ℝ)
    (s : Fin S) (k : Fin K) :
    net.rawScore xSensor xActuator s k =
      net.pairingNet.realizeAt (leakyRelu net.slope) net.hPairingIn net.hPairingOut
        (Fin.append (net.encodeSensor (xSensor s)) (net.encodeActuator (xActuator k))) 0 :=
  rfl

/-- Continuity of `net.rawScore` with respect to the normalized sensor and actuator trait
matrices. -/
theorem continuous_rawScore {S K : ℕ} (net : LoacActorNetwork) (s : Fin S) (k : Fin K) :
    Continuous (fun p : (Fin S → Fin 2 → ℝ) × (Fin K → Fin 2 → ℝ) ↦
      net.rawScore p.1 p.2 s k) := by
  have hact := continuous_leakyRelu net.slope
  have hs : Continuous (fun p : (Fin S → Fin 2 → ℝ) × (Fin K → Fin 2 → ℝ) ↦
      net.encodeSensor (p.1 s)) :=
    (net.sensorEncoder.continuous_realizeAt hact net.hSensorIn net.hSensorOut).comp
      ((continuous_apply s).comp continuous_fst)
  have ha : Continuous (fun p : (Fin S → Fin 2 → ℝ) × (Fin K → Fin 2 → ℝ) ↦
      net.encodeActuator (p.2 k)) :=
    (net.actuatorEncoder.continuous_realizeAt hact net.hActuatorIn net.hActuatorOut).comp
      ((continuous_apply k).comp continuous_snd)
  have happ : Continuous (fun p : (Fin S → Fin 2 → ℝ) × (Fin K → Fin 2 → ℝ) ↦
      Fin.append (net.encodeSensor (p.1 s)) (net.encodeActuator (p.2 k))) := by
    refine continuous_pi fun i ↦ ?_
    refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i
    · simpa only [Fin.append_left, Function.comp_def] using (continuous_apply i₁).comp hs
    · simpa only [Fin.append_right, Function.comp_def] using (continuous_apply i₂).comp ha
  exact (continuous_apply 0).comp
    ((net.pairingNet.continuous_realizeAt hact net.hPairingIn net.hPairingOut).comp happ)

/-- Masked column-wise softmax pairing probability `y_{sk}`: applies `Finset.softmax (effSets k)`
over `s ∈ effSets k` and sets `y_{sk} = 0` for `s ∉ effSets k`. -/
def pairingProb {S K : ℕ} (net : LoacActorNetwork)
    (effSets : Fin K → Finset (Fin S))
    (xSensor : Fin S → Fin 2 → ℝ) (xActuator : Fin K → Fin 2 → ℝ)
    (s : Fin S) (k : Fin K) : ℝ :=
  if s ∈ effSets k then
    (effSets k).softmax (fun j ↦ net.rawScore xSensor xActuator j k) s
  else 0

/-- Definitional formula for `LoacActorNetwork.pairingProb`. -/
theorem pairingProb_def {S K : ℕ} (net : LoacActorNetwork)
    (effSets : Fin K → Finset (Fin S))
    (xSensor : Fin S → Fin 2 → ℝ) (xActuator : Fin K → Fin 2 → ℝ)
    (s : Fin S) (k : Fin K) :
    net.pairingProb effSets xSensor xActuator s k =
      if s ∈ effSets k then
        (effSets k).softmax (fun j ↦ net.rawScore xSensor xActuator j k) s
      else 0 := rfl

/-- Evaluation of `LoacActorNetwork.pairingProb`. -/
@[simp, grind =]
lemma pairingProb_apply {S K : ℕ} (net : LoacActorNetwork)
    (effSets : Fin K → Finset (Fin S))
    (xSensor : Fin S → Fin 2 → ℝ) (xActuator : Fin K → Fin 2 → ℝ)
    (s : Fin S) (k : Fin K) :
    net.pairingProb effSets xSensor xActuator s k =
      if s ∈ effSets k then
        (effSets k).softmax (fun j ↦ net.rawScore xSensor xActuator j k) s
      else 0 := rfl

/-- Every entry `y_{sk}` produced by `LoacActorNetwork.pairingProb` is nonnegative. -/
theorem pairingProb_nonneg {S K : ℕ} (net : LoacActorNetwork)
    (effSets : Fin K → Finset (Fin S))
    (xSensor : Fin S → Fin 2 → ℝ) (xActuator : Fin K → Fin 2 → ℝ)
    (s : Fin S) (k : Fin K) :
    0 ≤ net.pairingProb effSets xSensor xActuator s k := by
  rw [pairingProb_def]
  split_ifs
  · exact Finset.softmax_nonneg _ _ _
  · exact le_rfl (a := (0 : ℝ))

/-- Strict positivity of `LoacActorNetwork.pairingProb` on every effective sensor `s ∈ effSets k`
(since masked softmax is strictly positive on its support). -/
theorem pairingProb_pos {S K : ℕ} (net : LoacActorNetwork)
    {effSets : Fin K → Finset (Fin S)}
    (xSensor : Fin S → Fin 2 → ℝ) (xActuator : Fin K → Fin 2 → ℝ)
    {s : Fin S} {k : Fin K} (hs : s ∈ effSets k) :
    0 < net.pairingProb effSets xSensor xActuator s k := by
  simp only [pairingProb_def, hs, ↓reduceIte]
  exact Finset.softmax_pos ⟨s, hs⟩ _ _

/-- Sensing-range masking condition: `y_{sk} = 0` whenever `s ∉ effSets k`. -/
theorem pairingProb_eq_zero_of_not_mem {S K : ℕ} (net : LoacActorNetwork)
    {effSets : Fin K → Finset (Fin S)}
    (xSensor : Fin S → Fin 2 → ℝ) (xActuator : Fin K → Fin 2 → ℝ)
    {s : Fin S} {k : Fin K} (hs : s ∉ effSets k) :
    net.pairingProb effSets xSensor xActuator s k = 0 := by
  simp [hs]

/-- Column-sum normalization: whenever `effSets k` is nonempty, `∑_{s=1}^S y_{sk} = 1`. -/
theorem sum_pairingProb_eq_one {S K : ℕ} (net : LoacActorNetwork)
    {effSets : Fin K → Finset (Fin S)}
    (xSensor : Fin S → Fin 2 → ℝ) (xActuator : Fin K → Fin 2 → ℝ)
    {k : Fin K} (hk : (effSets k).Nonempty) :
    ∑ s : Fin S, net.pairingProb effSets xSensor xActuator s k = 1 := by
  simp_rw [pairingProb_def]
  rw [Finset.sum_ite_mem, Finset.univ_inter]
  exact Finset.sum_softmax hk _

/-- Connecting the actor network's masked softmax output to the sequential masking denominator:
whenever there remains at least one unselected effective sensor in `effSets k \ selected`,
`0 < maskedPairingDenom effSets (net.pairingProb effSets xSensor xActuator) selected k`,
and therefore the sequential probability column sums to `1`. -/
theorem maskedPairingDenom_pos {S K : ℕ} (net : LoacActorNetwork)
    {effSets : Fin K → Finset (Fin S)} (xSensor : Fin S → Fin 2 → ℝ)
    (xActuator : Fin K → Fin 2 → ℝ) {selected : Finset (Fin S)} {k : Fin K}
    (hne : (effSets k \ selected).Nonempty) :
    0 < maskedPairingDenom effSets (net.pairingProb effSets xSensor xActuator) selected k :=
  Papers.arxiv_2603_23217.maskedPairingDenom_pos hne fun _ hj ↦
    net.pairingProb_pos xSensor xActuator hj

end LoacActorNetwork

/-- Any sequential selection trace `sel` yields a positive-probability `IsAlg1Attempt` for any
actor network `net`'s masked softmax output `net.pairingProb effSets xSensor xActuator`. -/
theorem LoacActorNetwork.isSequentialSelection_isAlg1Attempt {S K : ℕ} (net : LoacActorNetwork)
    {effSets : Fin K → Finset (Fin S)} (xSensor : Fin S → Fin 2 → ℝ)
    (xActuator : Fin K → Fin 2 → ℝ) {perm : Equiv.Perm (Fin K)} {sel : Fin K → Fin S}
    (hsel : IsSequentialSelection effSets perm sel) :
    IsAlg1Attempt effSets (net.pairingProb effSets xSensor xActuator) perm sel :=
  (isSequentialSelection_isAlg1Attempt_of_pos
    (fun _ _ hs ↦ net.pairingProb_pos xSensor xActuator hs) hsel).1

/-- Cross-entropy training loss `-∑_{k=1}^K log y_{s_k, k}` of the actor network against a
target pairing `sel : Fin K → Fin S`. -/
def pairingCrossEntropyLoss {S K : ℕ} (Y : Fin S → Fin K → ℝ)
    (sel : Fin K → Fin S) : ℝ :=
  -∑ k : Fin K, Real.log (Y (sel k) k)

/-- Definitional formula for `pairingCrossEntropyLoss`. -/
theorem pairingCrossEntropyLoss_def {S K : ℕ} (Y : Fin S → Fin K → ℝ)
    (sel : Fin K → Fin S) :
    pairingCrossEntropyLoss Y sel = -∑ k : Fin K, Real.log (Y (sel k) k) := rfl

/-- Evaluation of `pairingCrossEntropyLoss`. -/
@[simp, grind =]
lemma pairingCrossEntropyLoss_apply {S K : ℕ} (Y : Fin S → Fin K → ℝ)
    (sel : Fin K → Fin S) :
    pairingCrossEntropyLoss Y sel = -∑ k : Fin K, Real.log (Y (sel k) k) := rfl

/-- Nonnegativity of `pairingCrossEntropyLoss` when each selected probability satisfies
`0 < Y (sel k) k ≤ 1`. -/
theorem pairingCrossEntropyLoss_nonneg {S K : ℕ} {Y : Fin S → Fin K → ℝ}
    {sel : Fin K → Fin S} (hpos : ∀ k : Fin K, 0 < Y (sel k) k)
    (hle : ∀ k : Fin K, Y (sel k) k ≤ 1) :
    0 ≤ pairingCrossEntropyLoss Y sel := by
  rw [pairingCrossEntropyLoss_def, neg_nonneg]
  exact Finset.sum_nonpos fun k _ ↦ Real.log_nonpos (hpos k).le (hle k)

/-- Nonnegativity of the actor network cross-entropy loss whenever every target sensor
`sel k` lies in `effSets k`. -/
theorem pairingCrossEntropyLoss_actor_nonneg {S K : ℕ} (net : LoacActorNetwork)
    {effSets : Fin K → Finset (Fin S)}
    (xSensor : Fin S → Fin 2 → ℝ) (xActuator : Fin K → Fin 2 → ℝ)
    {sel : Fin K → Fin S} (hsel : ∀ k : Fin K, sel k ∈ effSets k) :
    0 ≤ pairingCrossEntropyLoss (net.pairingProb effSets xSensor xActuator) sel := by
  refine pairingCrossEntropyLoss_nonneg (fun k ↦ ?_) (fun k ↦ ?_)
  · exact net.pairingProb_pos xSensor xActuator (hsel k)
  · rw [LoacActorNetwork.pairingProb_def, ite_eq_left_iff.mpr fun h ↦ absurd (hsel k) h]
    exact Finset.softmax_le_one _ (hsel k)

/-- Concrete instantiation of `LoacActorNetwork` with layer dimensions `[2, 128, 128]` for the
encoders, `[256, 512, 256, 128, 1]` for the pairing network, and LeakyReLU negative slope
`0.1`. -/
def zeroLoacActorNetwork : LoacActorNetwork where
  sensorEncoder :=
    ⟨2, 128, NeuralNetwork.ANNChain.cons (⟨0, 0⟩ : NeuralNetwork.AffineLayer 2 128)
      (NeuralNetwork.ANNChain.single (⟨0, 0⟩ : NeuralNetwork.AffineLayer 128 128))⟩
  actuatorEncoder :=
    ⟨2, 128, NeuralNetwork.ANNChain.cons (⟨0, 0⟩ : NeuralNetwork.AffineLayer 2 128)
      (NeuralNetwork.ANNChain.single (⟨0, 0⟩ : NeuralNetwork.AffineLayer 128 128))⟩
  pairingNet :=
    ⟨256, 1, NeuralNetwork.ANNChain.cons (⟨0, 0⟩ : NeuralNetwork.AffineLayer 256 512)
      (NeuralNetwork.ANNChain.cons (⟨0, 0⟩ : NeuralNetwork.AffineLayer 512 256)
        (NeuralNetwork.ANNChain.cons (⟨0, 0⟩ : NeuralNetwork.AffineLayer 256 128)
          (NeuralNetwork.ANNChain.single (⟨0, 0⟩ : NeuralNetwork.AffineLayer 128 1))))⟩
  slope := 1 / 10
  hSensorIn := rfl
  hSensorOut := rfl
  hActuatorIn := rfl
  hActuatorOut := rfl
  hPairingIn := rfl
  hPairingOut := rfl

/-- `zeroLoacActorNetwork` satisfies `HasPaperHiddenDims`. -/
theorem zeroLoacActorNetwork_hasPaperHiddenDims :
    zeroLoacActorNetwork.HasPaperHiddenDims :=
  ⟨rfl, rfl, rfl, rfl⟩

end ActorNetwork

/-! ### Critic candidate selection (Algorithm 2) -/

section CriticSelection

/-- Optimal candidate selection: candidate index `iStar : Fin I` achieves the minimal critic LQR
cost `costs iStar ≤ costs i` across all `I` generated pairing candidates. -/
def IsOptimalCandidate {I : ℕ} (costs : Fin I → ℝ) (iStar : Fin I) : Prop :=
  ∀ i : Fin I, costs iStar ≤ costs i

/-- Definitional formula for `IsOptimalCandidate`. -/
theorem isOptimalCandidate_def {I : ℕ} (costs : Fin I → ℝ) (iStar : Fin I) :
    IsOptimalCandidate costs iStar = ∀ i : Fin I, costs iStar ≤ costs i := rfl

/-- Characterization of `IsOptimalCandidate`. -/
@[simp, grind =]
lemma isOptimalCandidate_iff {I : ℕ} {costs : Fin I → ℝ} {iStar : Fin I} :
    IsOptimalCandidate costs iStar ↔ ∀ i : Fin I, costs iStar ≤ costs i :=
  Iff.rfl

/-- Whenever `0 < I`, there exists at least one optimal candidate `iStar : Fin I` minimizing
`costs`. -/
theorem exists_isOptimalCandidate {I : ℕ} (hI : 0 < I) (costs : Fin I → ℝ) :
    ∃ iStar : Fin I, IsOptimalCandidate costs iStar := by
  have : Nonempty (Fin I) := ⟨⟨0, hI⟩⟩
  obtain ⟨iStar, _, hmin⟩ := Finset.exists_min_image Finset.univ costs Finset.univ_nonempty
  exact ⟨iStar, fun i ↦ hmin i (Finset.mem_univ i)⟩

/-- Any two optimal candidates `i₁, i₂` achieve the exact same minimal LQR cost. -/
theorem isOptimalCandidate_cost_unique {I : ℕ} {costs : Fin I → ℝ} {i₁ i₂ : Fin I}
    (h₁ : IsOptimalCandidate costs i₁) (h₂ : IsOptimalCandidate costs i₂) :
    costs i₁ = costs i₂ :=
  le_antisymm (h₁ i₂) (h₂ i₁)

/-- If `jStar : Fin J` is optimal for `costsJ` and `f : Fin I → Fin J` embeds a smaller
candidate pool with `costsJ (f i) ≤ costsI i`, then `costsJ jStar ≤ costsI i` for every
`i : Fin I`. -/
theorem isOptimalCandidate_le_of_embedding {I J : ℕ} {costsI : Fin I → ℝ}
    {costsJ : Fin J → ℝ} {jStar : Fin J}
    (hjStar : IsOptimalCandidate costsJ jStar) (f : Fin I → Fin J)
    (hle : ∀ i : Fin I, costsJ (f i) ≤ costsI i) (i : Fin I) :
    costsJ jStar ≤ costsI i :=
  (hjStar (f i)).trans (hle i)

/-- Monotonic non-increase of the minimal LQR cost under candidate pool expansion `0 < I ≤ J`:
for every optimal candidate `iStar` of `costsI`, there exists an optimal candidate `jStar` of
`costsJ` with `costsJ jStar ≤ costsI iStar`. -/
theorem isOptimalCandidate_antitone_minCost {I J : ℕ} (hI : 0 < I) (hIJ : I ≤ J)
    {costsI : Fin I → ℝ} {costsJ : Fin J → ℝ} {iStar : Fin I}
    (_hiStar : IsOptimalCandidate costsI iStar)
    (hle : ∀ i : Fin I, costsJ (Fin.castLE hIJ i) ≤ costsI i) :
    ∃ jStar : Fin J, IsOptimalCandidate costsJ jStar ∧ costsJ jStar ≤ costsI iStar := by
  obtain ⟨jStar, hjStar⟩ := exists_isOptimalCandidate (lt_of_lt_of_le hI hIJ) costsJ
  exact ⟨jStar, hjStar, isOptimalCandidate_le_of_embedding hjStar (Fin.castLE hIJ) hle iStar⟩

end CriticSelection

/-! ### Computational complexity variable and constraint counts -/

section ComplexityCounts

/-- Number of continuous optimization variables `3K` in the LOAC pairing-fixed subproblem
`(P3)`. -/
def loacSubproblemVarCount (K : ℕ) : ℕ := 3 * K

/-- Number of inequality constraints `9K + 3` in the LOAC pairing-fixed subproblem `(P3)`. -/
def loacSubproblemConsCount (K : ℕ) : ℕ := 9 * K + 3

/-- Number of continuous optimization variables `SK + 3K + S` in the SCA-relaxed continuous
problem. -/
def scaRelaxedVarCount (S K : ℕ) : ℕ := S * K + 3 * K + S

/-- Number of inequality constraints `SK + 3S + 11K + 3` in the SCA-relaxed continuous
problem. -/
def scaRelaxedConsCount (S K : ℕ) : ℕ := S * K + 3 * S + 11 * K + 3

/-- Interior-point method per-iteration dimension parameter `N_var + N_cons` entering the
`O((N_var + N_cons)^{3.5} log(1 / ε))` complexity bound. -/
def ipmWorkUnits (nVar nCons : ℕ) : ℕ := nVar + nCons

/-- Total number of candidate sensor-actuator assignments `_S P_K = S! / (S - K)!` explored by
exhaustive search. -/
def exhaustiveCandidateCount (S K : ℕ) : ℕ := Nat.descFactorial S K

/-- Definitional formula for `loacSubproblemVarCount`. -/
theorem loacSubproblemVarCount_def (K : ℕ) : loacSubproblemVarCount K = 3 * K := rfl

/-- Definitional formula for `loacSubproblemConsCount`. -/
theorem loacSubproblemConsCount_def (K : ℕ) : loacSubproblemConsCount K = 9 * K + 3 := rfl

/-- Definitional formula for `scaRelaxedVarCount`. -/
theorem scaRelaxedVarCount_def (S K : ℕ) :
    scaRelaxedVarCount S K = S * K + 3 * K + S := rfl

/-- Definitional formula for `scaRelaxedConsCount`. -/
theorem scaRelaxedConsCount_def (S K : ℕ) :
    scaRelaxedConsCount S K = S * K + 3 * S + 11 * K + 3 := rfl

/-- Definitional formula for `ipmWorkUnits`. -/
theorem ipmWorkUnits_def (nVar nCons : ℕ) : ipmWorkUnits nVar nCons = nVar + nCons := rfl

/-- Definitional formula for `exhaustiveCandidateCount`. -/
theorem exhaustiveCandidateCount_def (S K : ℕ) :
    exhaustiveCandidateCount S K = Nat.descFactorial S K := rfl

/-- Interior-point dimension sum `N_var + N_cons = 12K + 3` for the LOAC subproblem `(P3)`. -/
@[simp, grind =]
theorem loacIpmWorkUnits_eq (K : ℕ) :
    ipmWorkUnits (loacSubproblemVarCount K) (loacSubproblemConsCount K) = 12 * K + 3 := by
  dsimp [ipmWorkUnits, loacSubproblemVarCount, loacSubproblemConsCount]
  omega

/-- Interior-point dimension sum `N_var + N_cons = 2SK + 4S + 14K + 3` for the SCA-relaxed
subproblem. -/
@[simp, grind =]
theorem scaIpmWorkUnits_eq (S K : ℕ) :
    ipmWorkUnits (scaRelaxedVarCount S K) (scaRelaxedConsCount S K) =
      2 * S * K + 4 * S + 14 * K + 3 := by
  dsimp [ipmWorkUnits, scaRelaxedVarCount, scaRelaxedConsCount]
  ring

/-- For every `S > 0`, the LOAC subproblem variable count `3K` is strictly smaller than the
SCA-relaxed variable count `SK + 3K + S`. -/
theorem loacSubproblemVarCount_lt_scaRelaxedVarCount {S : ℕ} (hS : 0 < S) (K : ℕ) :
    loacSubproblemVarCount K < scaRelaxedVarCount S K := by
  dsimp [loacSubproblemVarCount, scaRelaxedVarCount]
  omega

/-- For every `S > 0`, the LOAC subproblem constraint count `9K + 3` is strictly smaller than
the SCA-relaxed constraint count `SK + 3S + 11K + 3`. -/
theorem loacSubproblemConsCount_lt_scaRelaxedConsCount {S : ℕ} (hS : 0 < S) (K : ℕ) :
    loacSubproblemConsCount K < scaRelaxedConsCount S K := by
  dsimp [loacSubproblemConsCount, scaRelaxedConsCount]
  omega

/-- For `K ≤ S`, the exhaustive search candidate count `_S P_K` is at least `K !`. -/
theorem factorial_le_exhaustiveCandidateCount {S K : ℕ} (hKS : K ≤ S) :
    Nat.factorial K ≤ exhaustiveCandidateCount S K := by
  rw [exhaustiveCandidateCount_def, Nat.descFactorial_eq_factorial_mul_choose]
  exact Nat.le_mul_of_pos_right _ (Nat.choose_pos hKS)

end ComplexityCounts

/-! ### Baseline utility matrices and rate benchmarks -/

section BaselinesAndBenchmarks

/-- Normalized intrinsic-entropy priority score `u_k^{actuator}` of actuator `k` for heuristic
pairing baselines. -/
def actuatorEntropyScore {K : ℕ} (entropies : Fin K → ℝ) (k : Fin K) : ℝ :=
  entropies k / ∑ j : Fin K, entropies j

/-- Definitional formula for `actuatorEntropyScore`. -/
theorem actuatorEntropyScore_def {K : ℕ} (entropies : Fin K → ℝ) (k : Fin K) :
    actuatorEntropyScore entropies k = entropies k / ∑ j : Fin K, entropies j := rfl

/-- Evaluation of `actuatorEntropyScore`. -/
@[simp, grind =]
lemma actuatorEntropyScore_apply {K : ℕ} (entropies : Fin K → ℝ) (k : Fin K) :
    actuatorEntropyScore entropies k = entropies k / ∑ j : Fin K, entropies j := rfl

/-- Nonnegativity of `actuatorEntropyScore` when intrinsic entropies are nonnegative. -/
theorem actuatorEntropyScore_nonneg {K : ℕ} {entropies : Fin K → ℝ}
    (hent : ∀ j : Fin K, 0 ≤ entropies j) (k : Fin K) :
    0 ≤ actuatorEntropyScore entropies k :=
  div_nonneg (hent k) (Finset.sum_nonneg fun j _ ↦ hent j)

/-- Sum of `actuatorEntropyScore` over all actuators `k : Fin K` equals `1` whenever the total
intrinsic entropy is nonzero. -/
theorem sum_actuatorEntropyScore_eq_one {K : ℕ} {entropies : Fin K → ℝ}
    (hsum : ∑ j : Fin K, entropies j ≠ 0) :
    ∑ k : Fin K, actuatorEntropyScore entropies k = 1 := by
  simp_rw [actuatorEntropyScore_def]
  rw [← Finset.sum_div, div_self hsum]

/-- Communication-first sensor priority score `|h_s^u|^2 / ∑_{j ∈ S_k} |h_j^u|^2` ranking
effective sensors by uplink channel gain. -/
def commFirstSensorScore {S K : ℕ} (effSets : Fin K → Finset (Fin S))
    (ulGainSq : Fin S → ℝ) (s : Fin S) (k : Fin K) : ℝ :=
  ulGainSq s / ∑ j ∈ effSets k, ulGainSq j

/-- Definitional formula for `commFirstSensorScore`. -/
theorem commFirstSensorScore_def {S K : ℕ} (effSets : Fin K → Finset (Fin S))
    (ulGainSq : Fin S → ℝ) (s : Fin S) (k : Fin K) :
    commFirstSensorScore effSets ulGainSq s k = ulGainSq s / ∑ j ∈ effSets k, ulGainSq j := rfl

/-- Evaluation of `commFirstSensorScore`. -/
@[simp, grind =]
lemma commFirstSensorScore_apply {S K : ℕ} (effSets : Fin K → Finset (Fin S))
    (ulGainSq : Fin S → ℝ) (s : Fin S) (k : Fin K) :
    commFirstSensorScore effSets ulGainSq s k = ulGainSq s / ∑ j ∈ effSets k, ulGainSq j := rfl

/-- Computing-first sensor priority score `(1 / γ_s) / ∑_{j ∈ S_k} (1 / γ_j)` ranking effective
sensors by inverse computational intensity. -/
def compFirstSensorScore {S K : ℕ} (effSets : Fin K → Finset (Fin S))
    (compIntensity : Fin S → ℝ) (s : Fin S) (k : Fin K) : ℝ :=
  (compIntensity s)⁻¹ / ∑ j ∈ effSets k, (compIntensity j)⁻¹

/-- Definitional formula for `compFirstSensorScore`. -/
theorem compFirstSensorScore_def {S K : ℕ} (effSets : Fin K → Finset (Fin S))
    (compIntensity : Fin S → ℝ) (s : Fin S) (k : Fin K) :
    compFirstSensorScore effSets compIntensity s k =
      (compIntensity s)⁻¹ / ∑ j ∈ effSets k, (compIntensity j)⁻¹ := rfl

/-- Evaluation of `compFirstSensorScore`. -/
@[simp, grind =]
lemma compFirstSensorScore_apply {S K : ℕ} (effSets : Fin K → Finset (Fin S))
    (compIntensity : Fin S → ℝ) (s : Fin S) (k : Fin K) :
    compFirstSensorScore effSets compIntensity s k =
      (compIntensity s)⁻¹ / ∑ j ∈ effSets k, (compIntensity j)⁻¹ := rfl

/-- Communication-computation-aware (CCA) sensor priority score with convex-combination weight
`ω ∈ [0, 1]`. -/
def ccaSensorScore {S K : ℕ} (effSets : Fin K → Finset (Fin S))
    (ulGainSq compIntensity : Fin S → ℝ) (ω : ℝ) (s : Fin S) (k : Fin K) : ℝ :=
  ω * commFirstSensorScore effSets ulGainSq s k +
    (1 - ω) * compFirstSensorScore effSets compIntensity s k

/-- Definitional formula for `ccaSensorScore`. -/
theorem ccaSensorScore_def {S K : ℕ} (effSets : Fin K → Finset (Fin S))
    (ulGainSq compIntensity : Fin S → ℝ) (ω : ℝ) (s : Fin S) (k : Fin K) :
    ccaSensorScore effSets ulGainSq compIntensity ω s k =
      ω * commFirstSensorScore effSets ulGainSq s k +
        (1 - ω) * compFirstSensorScore effSets compIntensity s k := rfl

/-- Convex-combination identity expressing `ccaSensorScore` as
`ω * commFirstSensorScore + (1 - ω) * compFirstSensorScore`. -/
@[simp, grind =]
theorem ccaSensorScore_eq_convexComb {S K : ℕ} (effSets : Fin K → Finset (Fin S))
    (ulGainSq compIntensity : Fin S → ℝ) (ω : ℝ) (s : Fin S) (k : Fin K) :
    ccaSensorScore effSets ulGainSq compIntensity ω s k =
      ω * commFirstSensorScore effSets ulGainSq s k +
        (1 - ω) * compFirstSensorScore effSets compIntensity s k := rfl

/-- At `ω = 1`, `ccaSensorScore` reduces to `commFirstSensorScore`. -/
theorem ccaSensorScore_one {S K : ℕ} (effSets : Fin K → Finset (Fin S))
    (ulGainSq compIntensity : Fin S → ℝ) (s : Fin S) (k : Fin K) :
    ccaSensorScore effSets ulGainSq compIntensity 1 s k =
      commFirstSensorScore effSets ulGainSq s k := by
  simp

/-- At `ω = 0`, `ccaSensorScore` reduces to `compFirstSensorScore`. -/
theorem ccaSensorScore_zero {S K : ℕ} (effSets : Fin K → Finset (Fin S))
    (ulGainSq compIntensity : Fin S → ℝ) (s : Fin S) (k : Fin K) :
    ccaSensorScore effSets ulGainSq compIntensity 0 s k =
      compFirstSensorScore effSets compIntensity s k := by
  simp

/-- Nonnegativity of `commFirstSensorScore` when squared channel gains on `effSets k` are
nonnegative. -/
theorem commFirstSensorScore_nonneg {S K : ℕ} {effSets : Fin K → Finset (Fin S)}
    {ulGainSq : Fin S → ℝ} {s : Fin S} {k : Fin K} (hs : s ∈ effSets k)
    (hg : ∀ j ∈ effSets k, 0 ≤ ulGainSq j) :
    0 ≤ commFirstSensorScore effSets ulGainSq s k :=
  div_nonneg (hg s hs) (Finset.sum_nonneg hg)

/-- Nonnegativity of `compFirstSensorScore` when computational intensities on `effSets k` are
nonnegative. -/
theorem compFirstSensorScore_nonneg {S K : ℕ} {effSets : Fin K → Finset (Fin S)}
    {compIntensity : Fin S → ℝ} {s : Fin S} {k : Fin K} (hs : s ∈ effSets k)
    (hγ : ∀ j ∈ effSets k, 0 ≤ compIntensity j) :
    0 ≤ compFirstSensorScore effSets compIntensity s k :=
  div_nonneg (inv_nonneg.mpr (hγ s hs))
    (Finset.sum_nonneg fun j hj ↦ inv_nonneg.mpr (hγ j hj))

/-- Nonnegativity of `ccaSensorScore` for `ω ∈ [0, 1]` and nonnegative channel/computing
parameters on `effSets k`. -/
theorem ccaSensorScore_nonneg {S K : ℕ} {effSets : Fin K → Finset (Fin S)}
    {ulGainSq compIntensity : Fin S → ℝ} {ω : ℝ} (hω₀ : 0 ≤ ω) (hω₁ : ω ≤ 1)
    {s : Fin S} {k : Fin K} (hs : s ∈ effSets k)
    (hg : ∀ j ∈ effSets k, 0 ≤ ulGainSq j) (hγ : ∀ j ∈ effSets k, 0 ≤ compIntensity j) :
    0 ≤ ccaSensorScore effSets ulGainSq compIntensity ω s k := by
  rw [ccaSensorScore_def]
  exact add_nonneg (mul_nonneg hω₀ (commFirstSensorScore_nonneg hs hg))
    (mul_nonneg (sub_nonneg.mpr hω₁) (compFirstSensorScore_nonneg hs hγ))

/-- Normalization of `commFirstSensorScore` over `effSets k` when `effSets k` is nonempty and
squared channel gains are strictly positive. -/
theorem sum_commFirstSensorScore_eq_one {S K : ℕ} {effSets : Fin K → Finset (Fin S)}
    {ulGainSq : Fin S → ℝ} {k : Fin K} (hk : (effSets k).Nonempty)
    (hg : ∀ j ∈ effSets k, 0 < ulGainSq j) :
    ∑ s ∈ effSets k, commFirstSensorScore effSets ulGainSq s k = 1 := by
  simp_rw [commFirstSensorScore_def]
  rw [← Finset.sum_div]
  exact div_self (Finset.sum_pos hg hk).ne'

/-- Normalization of `compFirstSensorScore` over `effSets k` when `effSets k` is nonempty and
computational intensities are strictly positive. -/
theorem sum_compFirstSensorScore_eq_one {S K : ℕ} {effSets : Fin K → Finset (Fin S)}
    {compIntensity : Fin S → ℝ} {k : Fin K} (hk : (effSets k).Nonempty)
    (hγ : ∀ j ∈ effSets k, 0 < compIntensity j) :
    ∑ s ∈ effSets k, compFirstSensorScore effSets compIntensity s k = 1 := by
  simp_rw [compFirstSensorScore_def]
  rw [← Finset.sum_div]
  exact div_self (Finset.sum_pos (fun j hj ↦ inv_pos.mpr (hγ j hj)) hk).ne'

/-- Normalization of `ccaSensorScore` over `effSets k` when `effSets k` is nonempty and
channel/computing parameters are strictly positive. -/
theorem sum_ccaSensorScore_eq_one {S K : ℕ} {effSets : Fin K → Finset (Fin S)}
    {ulGainSq compIntensity : Fin S → ℝ} (ω : ℝ) {k : Fin K} (hk : (effSets k).Nonempty)
    (hg : ∀ j ∈ effSets k, 0 < ulGainSq j) (hγ : ∀ j ∈ effSets k, 0 < compIntensity j) :
    ∑ s ∈ effSets k, ccaSensorScore effSets ulGainSq compIntensity ω s k = 1 := by
  simp_rw [ccaSensorScore_def, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_commFirstSensorScore_eq_one hk hg, sum_compFirstSensorScore_eq_one hk hγ]
  ring

/-- Heuristic baseline utility matrix `u_{sk} = u_{sk}^{sensor} * u_k^{actuator}` for `s ∈ S_k`
and `0` otherwise. -/
def baselineUtilityMatrix {S K : ℕ} (effSets : Fin K → Finset (Fin S))
    (sensorScore : Fin S → Fin K → ℝ) (actuatorScore : Fin K → ℝ)
    (s : Fin S) (k : Fin K) : ℝ :=
  if s ∈ effSets k then sensorScore s k * actuatorScore k else 0

/-- Definitional formula for `baselineUtilityMatrix`. -/
theorem baselineUtilityMatrix_def {S K : ℕ} (effSets : Fin K → Finset (Fin S))
    (sensorScore : Fin S → Fin K → ℝ) (actuatorScore : Fin K → ℝ)
    (s : Fin S) (k : Fin K) :
    baselineUtilityMatrix effSets sensorScore actuatorScore s k =
      if s ∈ effSets k then sensorScore s k * actuatorScore k else 0 := rfl

/-- Evaluation of `baselineUtilityMatrix`. -/
@[simp, grind =]
lemma baselineUtilityMatrix_apply {S K : ℕ} (effSets : Fin K → Finset (Fin S))
    (sensorScore : Fin S → Fin K → ℝ) (actuatorScore : Fin K → ℝ)
    (s : Fin S) (k : Fin K) :
    baselineUtilityMatrix effSets sensorScore actuatorScore s k =
      if s ∈ effSets k then sensorScore s k * actuatorScore k else 0 := rfl

/-- Entries of `baselineUtilityMatrix` vanish outside `effSets k`. -/
theorem baselineUtilityMatrix_eq_zero_of_not_mem {S K : ℕ}
    {effSets : Fin K → Finset (Fin S)} (sensorScore : Fin S → Fin K → ℝ)
    (actuatorScore : Fin K → ℝ) {s : Fin S} {k : Fin K} (hs : s ∉ effSets k) :
    baselineUtilityMatrix effSets sensorScore actuatorScore s k = 0 := by
  simp [hs]

/-- Nonnegativity of `baselineUtilityMatrix` when sensor and actuator priority scores are
nonnegative. -/
theorem baselineUtilityMatrix_nonneg {S K : ℕ} {effSets : Fin K → Finset (Fin S)}
    {sensorScore : Fin S → Fin K → ℝ} {actuatorScore : Fin K → ℝ} {k : Fin K}
    (hsens : ∀ s ∈ effSets k, 0 ≤ sensorScore s k) (hact : 0 ≤ actuatorScore k)
    (s : Fin S) :
    0 ≤ baselineUtilityMatrix effSets sensorScore actuatorScore s k := by
  rw [baselineUtilityMatrix_def]
  split_ifs with hs
  · exact mul_nonneg (hsens s hs) hact
  · exact le_rfl (a := (0 : ℝ))

/-- Column sum of `baselineUtilityMatrix` equals `actuatorScore k` whenever the sensor priority
scores on `effSets k` sum to `1`. -/
theorem sum_baselineUtilityMatrix_col {S K : ℕ} {effSets : Fin K → Finset (Fin S)}
    {sensorScore : Fin S → Fin K → ℝ} (actuatorScore : Fin K → ℝ) {k : Fin K}
    (hsum : ∑ s ∈ effSets k, sensorScore s k = 1) :
    ∑ s : Fin S, baselineUtilityMatrix effSets sensorScore actuatorScore s k =
      actuatorScore k := by
  simp_rw [baselineUtilityMatrix_def]
  rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_mul, hsum, one_mul]

/-- Max-sum rate benchmark objective `∑_{k=1}^K D_k^{SC^3}` over closed loops. -/
def maxSumRateObj {K : ℕ} (cner : Fin K → ℝ) : ℝ :=
  ∑ k : Fin K, cner k

/-- Definitional formula for `maxSumRateObj`. -/
theorem maxSumRateObj_def {K : ℕ} (cner : Fin K → ℝ) :
    maxSumRateObj cner = ∑ k : Fin K, cner k := rfl

/-- Max-min rate benchmark objective `min_k D_k^{SC^3}` over nonempty closed-loop index sets. -/
def maxMinRateObj {K : ℕ} (hK : 0 < K) (cner : Fin K → ℝ) : ℝ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hK⟩⟩) cner

/-- Definitional formula for `maxMinRateObj`. -/
theorem maxMinRateObj_def {K : ℕ} (hK : 0 < K) (cner : Fin K → ℝ) :
    maxMinRateObj hK cner =
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hK⟩⟩) cner := rfl

/-- Max-min margin rate benchmark objective `min_k (D_k^{SC^3} - log_2 |det A_k|)` over nonempty
closed-loop index sets. -/
def maxMinMarginRateObj {K : ℕ} (hK : 0 < K) (cner entropies : Fin K → ℝ) : ℝ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hK⟩⟩) (fun k ↦ cner k - entropies k)

/-- Definitional formula for `maxMinMarginRateObj`. -/
theorem maxMinMarginRateObj_def {K : ℕ} (hK : 0 < K) (cner entropies : Fin K → ℝ) :
    maxMinMarginRateObj hK cner entropies =
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hK⟩⟩)
        (fun k ↦ cner k - entropies k) := rfl

/-- Stability margin constraint `D_k^{SC^3} ≥ log_2 |det A_k| + Δ_k` enforced by rate-oriented
closed-loop benchmarks. -/
def IsRateMarginFeasible {K : ℕ} (cner entropies margin : Fin K → ℝ) : Prop :=
  ∀ k : Fin K, entropies k + margin k ≤ cner k

/-- Definitional formula for `IsRateMarginFeasible`. -/
theorem isRateMarginFeasible_def {K : ℕ} (cner entropies margin : Fin K → ℝ) :
    IsRateMarginFeasible cner entropies margin =
      ∀ k : Fin K, entropies k + margin k ≤ cner k := rfl

/-- Characterization of `IsRateMarginFeasible`. -/
@[simp, grind =]
lemma isRateMarginFeasible_iff {K : ℕ} {cner entropies margin : Fin K → ℝ} :
    IsRateMarginFeasible cner entropies margin ↔
      ∀ k : Fin K, entropies k + margin k ≤ cner k :=
  Iff.rfl

/-- Whenever `IsRateMarginFeasible` holds with uniform lower margin `Δ ≤ margin k`, the worst-case
margin rate `maxMinMarginRateObj` is at least `Δ`. -/
theorem margin_le_maxMinMarginRateObj {K : ℕ} (hK : 0 < K)
    {cner entropies margin : Fin K → ℝ} {Δ : ℝ}
    (hfeas : IsRateMarginFeasible cner entropies margin) (hΔ : ∀ k : Fin K, Δ ≤ margin k) :
    Δ ≤ maxMinMarginRateObj hK cner entropies := by
  rw [maxMinMarginRateObj_def, Finset.le_inf'_iff]
  intro k _
  linarith [hfeas k, hΔ k]

/-- Proportional resource allocation ratio `log_2 |det A_k| / ∑_{j=1}^K log_2 |det A_j|` used
by the intrinsic-entropy QoS baseline. -/
def qosAllocationRatio {K : ℕ} (entropies : Fin K → ℝ) (k : Fin K) : ℝ :=
  entropies k / ∑ j : Fin K, entropies j

/-- Definitional formula for `qosAllocationRatio`. -/
theorem qosAllocationRatio_def {K : ℕ} (entropies : Fin K → ℝ) (k : Fin K) :
    qosAllocationRatio entropies k = entropies k / ∑ j : Fin K, entropies j := rfl

/-- Evaluation of `qosAllocationRatio`. -/
@[simp, grind =]
lemma qosAllocationRatio_apply {K : ℕ} (entropies : Fin K → ℝ) (k : Fin K) :
    qosAllocationRatio entropies k = entropies k / ∑ j : Fin K, entropies j := rfl

/-- `qosAllocationRatio` coincides with `actuatorEntropyScore`. -/
theorem qosAllocationRatio_eq_actuatorEntropyScore {K : ℕ} (entropies : Fin K → ℝ) (k : Fin K) :
    qosAllocationRatio entropies k = actuatorEntropyScore entropies k := rfl

/-- Nonnegativity of `qosAllocationRatio` for nonnegative intrinsic entropies. -/
theorem qosAllocationRatio_nonneg {K : ℕ} {entropies : Fin K → ℝ}
    (hent : ∀ j : Fin K, 0 ≤ entropies j) (k : Fin K) :
    0 ≤ qosAllocationRatio entropies k :=
  actuatorEntropyScore_nonneg hent k

/-- Normalization of `qosAllocationRatio`: the ratios sum to `1` across all `K` closed loops
whenever the total intrinsic entropy is nonzero. -/
theorem sum_qosAllocationRatio_eq_one {K : ℕ} {entropies : Fin K → ℝ}
    (hsum : ∑ j : Fin K, entropies j ≠ 0) :
    ∑ k : Fin K, qosAllocationRatio entropies k = 1 :=
  sum_actuatorEntropyScore_eq_one hsum

end BaselinesAndBenchmarks

end

end Papers.arxiv_2603_23217
