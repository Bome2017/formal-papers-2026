module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Merve Karakas, Osama Hanna, Lin F. Yang,
   Christina Fragouli, "Best-Arm Identification with Noisy Actuation", arXiv:2604.02255 (v1),
   https://arxiv.org/abs/2604.02255. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_02255.SingleShotMixing

/-!
# Non-Identifiability Under Non-Injective Mixing and Effective Block Channels

Formalization of non-identifiability under non-injective single-shot mixing (including the sharp
$\delta < 1/2$ impossibility bound and randomized/deterministic counterexamples at $\delta = 1/2$),
and effective block channels $\widetilde{W}$ for preshared block codes from Merve Karakas,
Osama Hanna, Lin F. Yang, and Christina Fragouli, *"Best-Arm Identification with Noisy Actuation"*,
`arXiv:2604.02255v1` (`isit2026/isit_version.tex`, Sections 3.1
and 4.1).

## Main declarations

- **Non-identifiability under non-injective mixing**:
  `mixedRewardMeasure_bernoulliBandit`, `bernoulli_mixedRewardMeasure_eq_of_sum_eq`,
  `not_delta_correct_singleShot_of_mixedRewardMeasure_eq`,
  `not_delta_correct_singleShot_bernoulli_of_sum_eq`,
  `exists_delta_correct_singleShot_at_half`, `exists_deterministic_singleShot_at_half`.
- **Effective block channels for non-zero-error codes**:
  `effectiveBlockChannel`, `effectiveBlockChannel_def`,
  `effectiveBlockChannel_eq_pure_of_isZeroErrorCode`,
  `mixedBandit_effectiveBlockChannel_of_isZeroErrorCode`.

## Source correspondence

- `isit2026/isit_version.tex` (`arXiv:2604.02255v1`):
  - Lemma 1:
    `not_delta_correct_singleShot_of_mixedRewardMeasure_eq`,
    `not_delta_correct_singleShot_bernoulli_of_sum_eq`,
    `exists_delta_correct_singleShot_at_half`, `exists_deterministic_singleShot_at_half`.
  - Remark 3: `effectiveBlockChannel`,
    `effectiveBlockChannel_eq_pure_of_isZeroErrorCode`,
    `mixedBandit_effectiveBlockChannel_of_isZeroErrorCode`.

## Formalization Notes

- Lemma 1 (`\label{lem:baseline-nonident}`, `isit_version.tex:342-346`) states that if there exist
  $\mu \ne \mu'$ with $W\mu = W\mu'$ and $\arg\max_i \mu_i \ne \arg\max_i \mu'_i$, then no
  algorithm can be $\delta$-correct for all instances for any $\delta < 1$. As formalized here,
  (i) the statement applies to single-shot un-decoded algorithms (under coded protocols, e.g. on
  $C_6$ at $\varepsilon = 1/2$, $W$ has a nontrivial nullspace yet `scheme2ParityProtocol` in
  `ZeroErrorWrappers` is $\delta$-correct for all $\delta \in (0, 1)$), (ii) equality of mixed
  means $W\mu = W\mu'$ implies equality of the full mixed reward laws when reward laws are
  parameterized by their means (such as Bernoulli instances), and (iii) the sharp failure
  threshold is $\delta < 1/2$ rather than $\delta < 1$, since at $\delta = 1/2 < 1$ both a
  zero-pull coin-flip protocol (`exists_delta_correct_singleShot_at_half`) and a deterministic
  one-pull protocol (`exists_deterministic_singleShot_at_half`) are $\delta$-correct on the
  indistinguishable Bernoulli pair $\mu = (1, 0), \mu' = (0, 1)$ under the symmetric binary
  channel ($\varepsilon = 1/2$).
-/

@[expose] public section

open scoped Finset BigOperators ENNReal NNReal Topology Matrix
open Filter MeasureTheory ProbabilityTheory Set InformationTheory

namespace Papers.arxiv_2604_02255

section NonIdentifiabilityAndEffectiveChannel

/-- Mixed reward distribution of a Bernoulli bandit under channel `W` equals the Bernoulli
distribution with mixed mean $\sum_y W(y \mid i) \mu_y$. -/
theorem mixedRewardMeasure_bernoulliBandit {K : ℕ} (W : DiscreteChannel (Fin K) (Fin K))
    {μ : Fin K → ℝ} (hμ₀ : ∀ y : Fin K, 0 ≤ μ y) (hμ₁ : ∀ y : Fin K, μ y ≤ 1) (i : Fin K) :
    mixedRewardMeasure W (bernoulliBandit μ) i =
      bernoulliMeasure (∑ y : Fin K, (W i y).toReal * μ y) := by
  have hsum_w : ∑ y : Fin K, (W i y).toReal = 1 := by
    have h1 : ∑ y : Fin K, W i y = 1 :=
      (tsum_fintype (fun y ↦ W i y)).symm.trans (PMF.tsum_coe (W i))
    rw [← ENNReal.toReal_sum (fun y _ ↦ (W i).apply_ne_top y), h1, ENNReal.toReal_one]
  have h1_sub : 1 - ∑ y : Fin K, (W i y).toReal * μ y =
      ∑ y : Fin K, (W i y).toReal * (1 - μ y) := by
    calc
      1 - ∑ y : Fin K, (W i y).toReal * μ y
          = (∑ y : Fin K, (W i y).toReal) - ∑ y : Fin K, (W i y).toReal * μ y := by
            rw [hsum_w]
      _ = ∑ y : Fin K, ((W i y).toReal - (W i y).toReal * μ y) := by
            rw [← Finset.sum_sub_distrib]
      _ = ∑ y : Fin K, (W i y).toReal * (1 - μ y) := by
            refine Finset.sum_congr rfl fun y _ ↦ by ring
  ext S hS
  rw [mixedRewardMeasure_apply W (bernoulliBandit μ) i S, bernoulliMeasure_apply hS]
  have hterm : ∀ y : Fin K,
      W i y * (bernoulliBandit μ).rewardMeasure y S =
        ENNReal.ofReal ((W i y).toReal * (1 - μ y)) * S.indicator 1 0 +
          ENNReal.ofReal ((W i y).toReal * μ y) * S.indicator 1 1 := by
    intro y
    rw [bernoulliBandit_def, bernoulliMeasure_apply hS, mul_add, ← mul_assoc, ← mul_assoc]
    have hw : W i y = ENNReal.ofReal (W i y).toReal :=
      (ENNReal.ofReal_toReal ((W i).apply_ne_top y)).symm
    conv_lhs =>
      rw [hw, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul]
  rw [h1_sub,
    ← ENNReal.ofReal_sum_of_nonneg
      (fun y _ ↦ mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr (hμ₁ y))),
    ← ENNReal.ofReal_sum_of_nonneg
      (fun y _ ↦ mul_nonneg ENNReal.toReal_nonneg (hμ₀ y))]

/-- If two Bernoulli mean vectors `μ` and `μ'` have equal mixed means $W\mu = W\mu'$, then their
command-conditioned reward distributions under `W` are identical. -/
theorem bernoulli_mixedRewardMeasure_eq_of_sum_eq {K : ℕ} (W : DiscreteChannel (Fin K) (Fin K))
    {μ μ' : Fin K → ℝ} (hμ₀ : ∀ y, 0 ≤ μ y) (hμ₁ : ∀ y, μ y ≤ 1)
    (hμ'₀ : ∀ y, 0 ≤ μ' y) (hμ'₁ : ∀ y, μ' y ≤ 1)
    (hmix : ∀ i : Fin K, ∑ y : Fin K, (W i y).toReal * μ y = ∑ y : Fin K, (W i y).toReal * μ' y) :
    mixedRewardMeasure W (bernoulliBandit μ) = mixedRewardMeasure W (bernoulliBandit μ') := by
  ext i : 1
  rw [mixedRewardMeasure_bernoulliBandit W hμ₀ hμ₁ i,
    mixedRewardMeasure_bernoulliBandit W hμ'₀ hμ'₁ i, hmix i]

/-- Lemma 1 (`\label{lem:baseline-nonident}`, general command-conditioned law form): if
`mixedRewardMeasure W B = mixedRewardMeasure W B'` and `aStar ≠ aStar'`, then no measurable
single-shot protocol can be `δ`-correct on both `(B, aStar)` and `(B', aStar')` for any
`δ < 1 / 2`. -/
theorem not_delta_correct_singleShot_of_mixedRewardMeasure_eq {K : ℕ} {U : Type*}
    [MeasurableSpace U] (W : DiscreteChannel (Fin K) (Fin K)) {B B' : BanditInstance K}
    (hB : IsProbBandit B) (hB' : IsProbBandit B') (ρ : Measure U) [IsProbabilityMeasure ρ]
    {alg : CleanBAIAlgorithm K U} (halg : IsMeasurableCleanAlg alg)
    (hmix : mixedRewardMeasure W B = mixedRewardMeasure W B') {aStar aStar' : Fin K}
    (hne : aStar ≠ aStar') {δ : ℝ} (hδ : δ < 1 / 2) :
    ¬ (IsDeltaCorrectActuation W B ρ δ (singleShotProtocol alg) aStar ∧
      IsDeltaCorrectActuation W B' ρ δ (singleShotProtocol alg) aStar') := by
  rintro ⟨hcorr₁, hcorr₂⟩
  rw [isDeltaCorrectActuation_singleShotProtocol_iff W hB ρ δ halg aStar] at hcorr₁
  rw [isDeltaCorrectActuation_singleShotProtocol_iff W hB' ρ δ halg aStar'] at hcorr₂
  have hmb : mixedBandit W B' = mixedBandit W B := by
    simp only [mixedBandit_def, hmix]
  rw [hmb] at hcorr₂
  let μ₀ := ρ.prod (cleanMeasure (mixedBandit W B))
  have : IsProbabilityMeasure (cleanMeasure (mixedBandit W B)) :=
    isProbabilityMeasure_cleanMeasure (isProbBandit_mixedBandit W hB)
  have : IsProbabilityMeasure μ₀ := inferInstance
  let E₁ : Set (U × CleanOmega K) := {p | cleanEstimate alg p.1 p.2 = some aStar}
  let E₂ : Set (U × CleanOmega K) := {p | cleanEstimate alg p.1 p.2 = some aStar'}
  have hdisj : Disjoint E₁ E₂ := by
    rw [Set.disjoint_left]
    intro p hp₁ hp₂
    exact hne (Option.some.inj (hp₁.symm.trans hp₂))
  have hsum_le : μ₀ E₁ + μ₀ E₂ ≤ 1 := by
    rw [← measure_union hdisj (measurableSet_cleanEstimate_eq_some halg aStar')]
    exact (measure_mono (Set.subset_univ _)).trans (le_of_eq measure_univ)
  have htwo_le : ENNReal.ofReal (1 - δ) + ENNReal.ofReal (1 - δ) ≤ 1 :=
    (add_le_add hcorr₁ hcorr₂).trans hsum_le
  have hpos : 0 ≤ 1 - δ := by linarith
  rw [← ENNReal.ofReal_add hpos hpos] at htwo_le
  have hgt : (1 : ℝ≥0∞) < ENNReal.ofReal ((1 - δ) + (1 - δ)) := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
  exact not_lt_of_ge htwo_le hgt

/-- Lemma 1 (`\label{lem:baseline-nonident}`, Bernoulli mean-mixing form): if two Bernoulli
bandits with distinct unique best arms `aStar ≠ aStar'` satisfy $W\mu = W\mu'$, no measurable
single-shot protocol can be `δ`-correct on both instances for any `δ < 1 / 2`. -/
theorem not_delta_correct_singleShot_bernoulli_of_sum_eq {K : ℕ} {U : Type*}
    [MeasurableSpace U] (W : DiscreteChannel (Fin K) (Fin K)) {μ μ' : Fin K → ℝ}
    (hμ₀ : ∀ y, 0 ≤ μ y) (hμ₁ : ∀ y, μ y ≤ 1) (hμ'₀ : ∀ y, 0 ≤ μ' y) (hμ'₁ : ∀ y, μ' y ≤ 1)
    (hmix : ∀ i : Fin K, ∑ y : Fin K, (W i y).toReal * μ y = ∑ y : Fin K, (W i y).toReal * μ' y)
    {aStar aStar' : Fin K} (hne : aStar ≠ aStar') (ρ : Measure U) [IsProbabilityMeasure ρ]
    {alg : CleanBAIAlgorithm K U} (halg : IsMeasurableCleanAlg alg) {δ : ℝ} (hδ : δ < 1 / 2) :
    ¬ (IsDeltaCorrectActuation W (bernoulliBandit μ) ρ δ (singleShotProtocol alg) aStar ∧
      IsDeltaCorrectActuation W (bernoulliBandit μ') ρ δ (singleShotProtocol alg) aStar') :=
  not_delta_correct_singleShot_of_mixedRewardMeasure_eq W
    (isProbBandit_bernoulliBandit hμ₀ hμ₁) (isProbBandit_bernoulliBandit hμ'₀ hμ'₁) ρ halg
    (bernoulli_mixedRewardMeasure_eq_of_sum_eq W hμ₀ hμ₁ hμ'₀ hμ'₁ hmix) hne hδ

/-- Sharpness counterexample at $\delta = 1/2 < 1$ (randomized): a zero-pull uniform coin-flip
single-shot algorithm (`U = Fin 2`) is `δ`-correct on every `2`-armed bandit for all `δ ≥ 1 / 2`. -/
theorem exists_delta_correct_singleShot_at_half (W : DiscreteChannel (Fin 2) (Fin 2)) :
    ∃ (alg : CleanBAIAlgorithm 2 (Fin 2)) (ρ : Measure (Fin 2)),
      IsProbabilityMeasure ρ ∧ IsMeasurableCleanAlg alg ∧
      ∀ (B : BanditInstance 2), IsProbBandit B → ∀ (aStar : Fin 2) {δ : ℝ}, 1 / 2 ≤ δ →
        IsDeltaCorrectActuation W B ρ δ (singleShotProtocol alg) aStar := by
  let alg : CleanBAIAlgorithm 2 (Fin 2) :=
    { decide := fun t u _ ↦ match t with
        | 0 => Sum.inr u
        | _ + 1 => Sum.inr 0 }
  let ρ : Measure (Fin 2) := (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1
  have hρ : IsProbabilityMeasure ρ := by
    constructor
    dsimp only [ρ]
    simp [ENNReal.inv_two_add_inv_two]
  have halg : IsMeasurableCleanAlg alg := by
    intro t
    cases t with
    | zero =>
      exact (measurable_of_fintype_domain (Sum.inr : Fin 2 → Fin 2 ⊕ Fin 2)).comp measurable_fst
    | succ t => exact measurable_const
  refine ⟨alg, ρ, hρ, halg, fun B hB aStar {δ} hδ ↦ ?_⟩
  have : IsProbabilityMeasure (actuationMeasure W B) := isProbabilityMeasure_actuationMeasure W hB
  rw [isDeltaCorrectActuation_def]
  have hsub : ({aStar} : Set (Fin 2)) ×ˢ Set.univ ⊆
      {p : Fin 2 × ActuationOmega 2 |
        actuationEstimate (singleShotProtocol alg) p.1 p.2 = some aStar} := by
    rintro ⟨u, ω⟩ ⟨hu, _⟩
    rw [Set.mem_singleton_iff] at hu
    subst hu
    exact actuationEstimate_eq_of_stoppedAt (singleShotProtocol alg) u ω
      (t := 0) (h := Fin.elim0) (y := Fin.elim0) rfl rfl
  have hρ_val : ρ {aStar} = 1 / 2 := by
    fin_cases aStar <;> simp [ρ, Measure.dirac_apply']
  have hle : ENNReal.ofReal (1 - δ) ≤ 1 / 2 := by
    have h1 : ENNReal.ofReal (1 - δ) ≤ ENNReal.ofReal (1 / 2) :=
      ENNReal.ofReal_le_ofReal (by linarith)
    have h2 : ENNReal.ofReal (1 / 2 : ℝ) = 1 / 2 := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    exact h1.trans_eq h2
  calc
    ENNReal.ofReal (1 - δ) ≤ 1 / 2 := hle
    _ = ρ {aStar} * (actuationMeasure W B) Set.univ := by rw [hρ_val, measure_univ, mul_one]
    _ = (ρ.prod (actuationMeasure W B)) (({aStar} : Set (Fin 2)) ×ˢ Set.univ) :=
        (Measure.prod_prod _ _).symm
    _ ≤ (ρ.prod (actuationMeasure W B))
          {p : Fin 2 × ActuationOmega 2 |
            actuationEstimate (singleShotProtocol alg) p.1 p.2 = some aStar} :=
        measure_mono hsub

/-- Sharpness counterexample at $\delta = 1/2 < 1$ (deterministic): over the symmetric binary
channel (`typewriterChannel 2 (1 / 2)`), the indistinguishable Bernoulli pair $\mu = (1, 0)$ and
$\mu' = (0, 1)$ satisfies $W\mu = W\mu'$, yet a deterministic one-pull single-shot algorithm
(`U = Unit`) is `δ`-correct on both instances for every `δ ≥ 1 / 2`. -/
theorem exists_deterministic_singleShot_at_half :
    let W := typewriterChannel 2 (1 / 2) (by norm_num) (by norm_num)
    let μ : Fin 2 → ℝ := ![1, 0]
    let μ' : Fin 2 → ℝ := ![0, 1]
    ∃ (alg : CleanBAIAlgorithm 2 Unit),
      IsMeasurableCleanAlg alg ∧
      (∀ i : Fin 2, ∑ y : Fin 2, (W i y).toReal * μ y = ∑ y : Fin 2, (W i y).toReal * μ' y) ∧
      IsUniqueBestArm (bernoulliBandit μ) 0 ∧
      IsUniqueBestArm (bernoulliBandit μ') 1 ∧
      ∀ {δ : ℝ}, 1 / 2 ≤ δ →
        IsDeltaCorrectActuation W (bernoulliBandit μ) (Measure.dirac ()) δ
          (singleShotProtocol alg) 0 ∧
        IsDeltaCorrectActuation W (bernoulliBandit μ') (Measure.dirac ()) δ
          (singleShotProtocol alg) 1 := by
  dsimp only
  let W := typewriterChannel 2 (1 / 2) (by norm_num) (by norm_num)
  let μ : Fin 2 → ℝ := ![1, 0]
  let μ' : Fin 2 → ℝ := ![0, 1]
  have hμ₀ : ∀ y : Fin 2, 0 ≤ μ y := fun y ↦ by fin_cases y <;> norm_num [μ]
  have hμ₁ : ∀ y : Fin 2, μ y ≤ 1 := fun y ↦ by fin_cases y <;> norm_num [μ]
  have hμ'₀ : ∀ y : Fin 2, 0 ≤ μ' y := fun y ↦ by fin_cases y <;> norm_num [μ']
  have hμ'₁ : ∀ y : Fin 2, μ' y ≤ 1 := fun y ↦ by fin_cases y <;> norm_num [μ']
  have hW_val : ∀ i y : Fin 2, (W i y).toReal = 1 / 2 := by
    intro i y
    fin_cases i <;> fin_cases y <;> simp [W, typewriterChannel_apply_succ_succ] <;> norm_num
  have hmix_val : ∀ i : Fin 2, ∑ y : Fin 2, (W i y).toReal * μ y = 1 / 2 := by
    intro i
    rw [Fin.sum_univ_two, hW_val i 0, hW_val i 1]
    norm_num [μ]
  have hmix'_val : ∀ i : Fin 2, ∑ y : Fin 2, (W i y).toReal * μ' y = 1 / 2 := by
    intro i
    rw [Fin.sum_univ_two, hW_val i 0, hW_val i 1]
    norm_num [μ']
  have hmix : ∀ i : Fin 2,
      ∑ y : Fin 2, (W i y).toReal * μ y = ∑ y : Fin 2, (W i y).toReal * μ' y :=
    fun i ↦ (hmix_val i).trans (hmix'_val i).symm
  have hbest : IsUniqueBestArm (bernoulliBandit μ) 0 := by
    intro a ha
    rw [armMean_bernoulliBandit hμ₀ hμ₁ a, armMean_bernoulliBandit hμ₀ hμ₁ 0]
    fin_cases a
    · exact absurd rfl ha
    · norm_num [μ]
  have hbest' : IsUniqueBestArm (bernoulliBandit μ') 1 := by
    intro a ha
    rw [armMean_bernoulliBandit hμ'₀ hμ'₁ a, armMean_bernoulliBandit hμ'₀ hμ'₁ 1]
    fin_cases a
    · norm_num [μ']
    · exact absurd rfl ha
  let alg : CleanBAIAlgorithm 2 Unit :=
    { decide := fun t _ h ↦ match t with
        | 0 => Sum.inl 0
        | 1 => Sum.inr (if (h 0).2 ≤ 0 then 0 else 1)
        | _ + 2 => Sum.inr 0 }
  have halg : IsMeasurableCleanAlg alg := by
    intro t
    rcases t with _ | _ | t
    · exact measurable_const
    · have hs : MeasurableSet {p : Unit × (Fin 1 → Fin 2 × ℝ) | (p.2 0).2 ≤ 0} :=
        measurableSet_le (measurable_snd.comp
          ((measurable_pi_apply (0 : Fin 1)).comp measurable_snd)) measurable_const
      have heq : (fun p : Unit × (Fin 1 → Fin 2 × ℝ) ↦ alg.decide 1 p.1 p.2) =
          fun p ↦ if (p.2 0).2 ≤ 0 then Sum.inr 0 else Sum.inr 1 := by
        ext ⟨u, h⟩
        dsimp only [alg]
        split_ifs <;> rfl
      rw [heq]
      exact Measurable.ite hs measurable_const measurable_const
    · exact measurable_const
  refine ⟨alg, halg, hmix, hbest, hbest', fun {δ} hδ ↦ ?_⟩
  have h_est_val : ∀ (ω : CleanOmega 2),
      cleanEstimate alg () ω = some (if ω 0 0 ≤ 0 then 0 else 1) := by
    intro ω
    have htr1 : cleanTrace alg () ω 1 = some (Fin.snoc Fin.elim0 (0, ω 0 0)) := rfl
    have hdec1 : alg.decide 1 () (Fin.snoc Fin.elim0 (0, ω 0 0)) =
        Sum.inr (if ω 0 0 ≤ 0 then 0 else 1) := by
      dsimp only [alg]
      simp [Fin.snoc]
    exact cleanEstimate_eq_of_stoppedAt alg () ω htr1 hdec1
  have h_le_of_delta : ENNReal.ofReal (1 - δ) ≤ 1 / 2 := by
    have h1 : ENNReal.ofReal (1 - δ) ≤ ENNReal.ofReal (1 / 2) :=
      ENNReal.ofReal_le_ofReal (by linarith)
    have h2 : ENNReal.ofReal (1 / 2 : ℝ) = 1 / 2 := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    exact h1.trans_eq h2
  have h_eval_clean : ∀ (B : BanditInstance 2), IsProbBandit B →
      ∀ (S : Set ℝ), MeasurableSet S →
        ((Measure.dirac ()).prod (cleanMeasure B))
          {p : Unit × CleanOmega 2 | p.2 0 0 ∈ S} = B.rewardMeasure 0 S := by
    intro B hB S hS
    have : ∀ a : Fin 2, IsProbabilityMeasure (B.rewardMeasure a) := hB
    have : IsProbabilityMeasure (cleanMeasure B) := isProbabilityMeasure_cleanMeasure hB
    have hpre : {p : Unit × CleanOmega 2 | p.2 0 0 ∈ S} =
        Set.univ ×ˢ {ω : CleanOmega 2 | ω 0 0 ∈ S} := by ext ⟨u, ω⟩; simp
    rw [hpre, Measure.prod_prod, measure_univ, one_mul]
    have hcomp : {ω : CleanOmega 2 | ω 0 0 ∈ S} =
        ((fun r : Fin 2 → ℝ ↦ r 0) ∘ (fun ω : CleanOmega 2 ↦ ω 0)) ⁻¹' S := rfl
    rw [hcomp, ← Measure.map_apply ((measurable_pi_apply 0).comp (measurable_pi_apply 0)) hS,
      ← Measure.map_map (measurable_pi_apply 0) (measurable_pi_apply 0),
      cleanMeasure_def, Measure.infinitePi_map_eval,
      (measurePreserving_eval B.rewardMeasure 0).map_eq]
  have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = 1 / 2 := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  constructor
  · rw [isDeltaCorrectActuation_singleShotProtocol_iff W (isProbBandit_bernoulliBandit hμ₀ hμ₁)
      (Measure.dirac ()) δ halg 0, isDeltaCorrectClean_def]
    have hset : {p : Unit × CleanOmega 2 | cleanEstimate alg p.1 p.2 = some 0} =
        {p : Unit × CleanOmega 2 | p.2 0 0 ∈ Set.Iic (0 : ℝ)} := by
      ext ⟨u, ω⟩
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, h_est_val ω]
      by_cases h0 : ω 0 0 ≤ 0 <;> simp [h0]
    rw [hset, h_eval_clean _ (isProbBandit_mixedBandit W (isProbBandit_bernoulliBandit hμ₀ hμ₁))
      (Set.Iic 0) measurableSet_Iic, mixedBandit_def]
    dsimp only
    rw [mixedRewardMeasure_bernoulliBandit W hμ₀ hμ₁ 0, hmix_val 0,
      bernoulliMeasure_apply measurableSet_Iic]
    have hi0 : (Set.Iic (0 : ℝ)).indicator (1 : ℝ → ℝ≥0∞) 0 = 1 :=
      Set.indicator_of_mem (Set.mem_Iic.mpr le_rfl) _
    have hi1 : (Set.Iic (0 : ℝ)).indicator (1 : ℝ → ℝ≥0∞) 1 = 0 :=
      Set.indicator_of_notMem (by simp) _
    rw [hi0, hi1, mul_one, mul_zero, add_zero]
    have hsub_half : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [hsub_half, hhalf]
    exact h_le_of_delta
  · rw [isDeltaCorrectActuation_singleShotProtocol_iff W (isProbBandit_bernoulliBandit hμ'₀ hμ'₁)
      (Measure.dirac ()) δ halg 1, isDeltaCorrectClean_def]
    have hset : {p : Unit × CleanOmega 2 | cleanEstimate alg p.1 p.2 = some 1} =
        {p : Unit × CleanOmega 2 | p.2 0 0 ∈ (Set.Iic (0 : ℝ))ᶜ} := by
      ext ⟨u, ω⟩
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, h_est_val ω]
      by_cases h0 : ω 0 0 ≤ 0
      · simp [h0]
      · simp [h0, lt_of_not_ge h0]
    rw [hset, h_eval_clean _ (isProbBandit_mixedBandit W (isProbBandit_bernoulliBandit hμ'₀ hμ'₁))
      (Set.Iic 0)ᶜ measurableSet_Iic.compl, mixedBandit_def]
    dsimp only
    rw [mixedRewardMeasure_bernoulliBandit W hμ'₀ hμ'₁ 0, hmix'_val 0,
      bernoulliMeasure_apply measurableSet_Iic.compl]
    have hi0 : (Set.Iic (0 : ℝ))ᶜ.indicator (1 : ℝ → ℝ≥0∞) 0 = 0 :=
      Set.indicator_of_notMem (by simp) _
    have hi1 : (Set.Iic (0 : ℝ))ᶜ.indicator (1 : ℝ → ℝ≥0∞) 1 = 1 :=
      Set.indicator_of_mem (by simp) _
    rw [hi0, hi1, mul_zero, mul_one, zero_add, hhalf]
    exact h_le_of_delta

/-- Effective discrete memoryless channel $\widetilde{W}$ on `Fin K` induced by presharing a
length-`n` block code `code : BlockCode X Y n (Fin K)` over `W : DiscreteChannel X Y`
(Remark 3). -/
noncomputable def effectiveBlockChannel {X Y : Type*} {n K : ℕ}
    (W : DiscreteChannel X Y) (code : BlockCode X Y n (Fin K)) :
    DiscreteChannel (Fin K) (Fin K) :=
  fun m ↦ (dmcExtend n W (code.enc m)).map code.dec

/-- Definitional unfolding of `effectiveBlockChannel`. -/
lemma effectiveBlockChannel_def {X Y : Type*} {n K : ℕ}
    (W : DiscreteChannel X Y) (code : BlockCode X Y n (Fin K)) (m : Fin K) :
    effectiveBlockChannel W code m = (dmcExtend n W (code.enc m)).map code.dec := rfl

/-- When `code` is a zero-error block code over `W`, its induced effective channel
`effectiveBlockChannel W code` is the noiseless identity channel `PMF.pure`. -/
theorem effectiveBlockChannel_eq_pure_of_isZeroErrorCode {X Y : Type*} {n K : ℕ}
    {W : DiscreteChannel X Y} {code : BlockCode X Y n (Fin K)}
    (hcode : IsZeroErrorCode W code) (m : Fin K) :
    effectiveBlockChannel W code m = PMF.pure m := by
  ext m'
  rw [effectiveBlockChannel_def, PMF.map_apply, PMF.pure_apply]
  split_ifs with hm
  · subst hm
    refine (tsum_congr fun y ↦ ?_).trans (PMF.tsum_coe (dmcExtend n W (code.enc m')))
    split_ifs with hdec
    · rfl
    · by_cases hy : 0 < dmcExtend n W (code.enc m') y
      · exact absurd (hcode.dec_eq_of_pos_dmcExtend hy).symm hdec
      · simp only [not_lt, nonpos_iff_eq_zero] at hy
        exact hy.symm
  · refine (tsum_congr fun y ↦ ?_).trans tsum_zero
    split_ifs with hdec
    · by_cases hy : 0 < dmcExtend n W (code.enc m) y
      · exact absurd (hdec.trans (hcode.dec_eq_of_pos_dmcExtend hy)) hm
      · simp only [not_lt, nonpos_iff_eq_zero] at hy
        exact hy
    · rfl

/-- Under a zero-error preshared block code, the induced effective mixed bandit equals the true
bandit `B` without any mean mixing. -/
theorem mixedBandit_effectiveBlockChannel_of_isZeroErrorCode {X Y : Type*} {n K : ℕ}
    {W : DiscreteChannel X Y} {code : BlockCode X Y n (Fin K)}
    (hcode : IsZeroErrorCode W code) (B : BanditInstance K) :
    mixedBandit (effectiveBlockChannel W code) B = B := by
  ext i S
  rw [mixedBandit_def]
  dsimp only
  rw [mixedRewardMeasure_def, Finset.sum_eq_single i]
  · rw [effectiveBlockChannel_eq_pure_of_isZeroErrorCode hcode i, PMF.pure_apply_self, one_smul]
  · intro y _ hy
    rw [effectiveBlockChannel_eq_pure_of_isZeroErrorCode hcode i, PMF.pure_apply_of_ne i y hy,
      zero_smul]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

end NonIdentifiabilityAndEffectiveChannel

end Papers.arxiv_2604_02255
