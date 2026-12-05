module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chia-Yu Hsu, Shubhanshu Shekhar,
   "Classifier-Based Nonparametric Sequential Hypothesis Testing", arXiv:2603.20135 (v1),
   https://arxiv.org/abs/2603.20135v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.SetTheory.Ordinal.CocountableMeasure
public import Papers.arxiv_2603_20135.LordenOptimality
public import Papers.arxiv_2603_20135.OfflineTraining
public import Papers.arxiv_2603_20135.RoundIdentification
public import Papers.arxiv_2603_20135.SequentialTest

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.InformationTheory.KullbackLeibler.Basic

/-!
# Source Discrepancy Counterexamples

Genuine-carrier counterexamples for all compiled-source discrepancies documented in
`README.md#formalization-notes`
from Chia-Yu Hsu and Shubhanshu Shekhar, *Classifier-Based Nonparametric Sequential Hypothesis
Testing* (`arXiv:2603.20135v1`), proved under standard Lean axioms.

## Main declarations

* Remark 2.1 permutation discrepancy:
  `Papers.arxiv_2603_20135.not_isSeparableClassifier_permuteTuple_of_ne_one`,
  `Papers.arxiv_2603_20135.diracPair_mem_and_permuteTuple_swap_notMem_distinguishableSet`,
  `Papers.arxiv_2603_20135.exists_permuteTuple_not_mem_distinguishableSet`.
* Proposition 3.3 and Appendix C identification-rate and tie-breaking discrepancies:
  `Papers.arxiv_2603_20135.prop33CounterexampleTuple`,
  `Papers.arxiv_2603_20135.instIsProbabilityMeasureProp33CounterexampleTuple`,
  `Papers.arxiv_2603_20135.isSeparableClassifier_prop33CounterexampleTuple`,
  `Papers.arxiv_2603_20135.prop33CounterexampleTuple_mem_distinguishableSet`,
  `Papers.arxiv_2603_20135.onlineMeasure_prop33CounterexampleTuple_predictedClassAtRound_ne_ge`,
  `Papers.arxiv_2603_20135.not_isBigO_exp_neg_predictedClassAtRound_ne`,
  `Papers.arxiv_2603_20135.strict_union_lt_predictedClassAtRound_ne_three`.
* Appendix B Lemma B.2 harmonic-root and empirical-band drift counterexamples:
  `Papers.arxiv_2603_20135.sqrt_lt_sum_Icc_one_div_sqrt`,
  `Papers.arxiv_2603_20135.lemmaB2Tuple`, `Papers.arxiv_2603_20135.lemmaB2Stream`,
  `Papers.arxiv_2603_20135.lemmaB2Stream_mem_empiricalBandEvent`,
  `Papers.arxiv_2603_20135.mean_confusionLabelNullDiff_lemmaB2Stream_lt`,
  `Papers.arxiv_2603_20135.onlineMeasure_lemmaB2_counterexample_pos`,
  `Papers.arxiv_2603_20135.exists_empiricalBandEvent_not_lemma_B2_bound`.
* Section 4.2 and Appendix G global-argmax SCD infinite Lorden detection delay:
  `Papers.arxiv_2603_20135.essSup_condPostChangeDelay_scdGlobalStoppingTime_ge`,
  `Papers.arxiv_2603_20135.lordenDetectionDelay_scdGlobalStoppingTime_eq_top`,
  `Papers.arxiv_2603_20135.lordenDetectionDelay_onlineFiltration_scdGlobalStoppingTime_eq_top`.
* Appendix D Proposition D.1 uncountable VC-1 non-approximated ERM failure:
  `Papers.arxiv_2603_20135.CocountableOmegaOne`, `Papers.arxiv_2603_20135.omegaOneTuple`,
  `Papers.arxiv_2603_20135.omegaOneVCClass`,
  `Papers.arxiv_2603_20135.hasVCDimLe_labelPreimageFamily_omegaOneVCClass`,
  `Papers.arxiv_2603_20135.offlineMeasure_omegaOneVCClass_sup_dev_eq_one`,
  `Papers.arxiv_2603_20135.offlineMeasure_omegaOneVCClass_erm_separable_eq_zero`,
  `Papers.arxiv_2603_20135.exists_uncountable_vc_one_erm_not_separable`,
  `Papers.arxiv_2603_20135.not_isCountablyApproximatedClass_omegaOneVCClass`.
* Section 3.2.1 Proposition 3.10 and Appendix E finite-`N` exact power-one impossibility:
  `Papers.arxiv_2603_20135.not_exists_perm_levelAlphaPowerOne_of_klDiv_ne_top`.

## Source correspondence

* Section 2 Remark 2.1, Section 3.1.2 Proposition 3.3 and Appendix C, Appendix B
  Lemma B.2, Section 4.2
  and Appendix G, Section 3.2.1 Proposition 3.9 / Appendix D
  Proposition D.1, and Section 3.2.1 Proposition 3.10 / Appendix E.

## Formalization Notes

See `README.md#formalization-notes` for full mathematical documentation of all six items.
-/

@[expose] public section

namespace Papers.arxiv_2603_20135

open Asymptotics Filter InformationTheory MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

/-! ### 1. Label-permutation separability counterexamples -/

section PermutationCounterexamples

/-- No fixed classifier `g` can remain separable under a non-identity permutation `σ ≠ 1` of `P`. -/
theorem not_isSeparableClassifier_permuteTuple_of_ne_one {𝒳 : Type*} [MeasurableSpace 𝒳] {L : ℕ}
    {P : Fin (L + 1) → Measure 𝒳} {g : 𝒳 → Fin (L + 1)} {σ : Equiv.Perm (Fin (L + 1))}
    (hsep : IsSeparableClassifier P g) (hσ : σ ≠ 1) :
    ¬ IsSeparableClassifier (permuteTuple σ P) g := fun hperm ↦ by
  have ⟨θ, hθ⟩ : ∃ θ : Fin (L + 1), σ θ ≠ θ := by by_contra! h; exact hσ (Equiv.ext h)
  have h1 := isSeparableClassifier_iff.mp hsep (σ θ) θ hθ.symm
  have h2 := isSeparableClassifier_iff.mp hperm θ (σ θ) hθ
  rw [confusionProb_permuteTuple, confusionProb_permuteTuple] at h2; exact lt_asymm h1 h2

/-- Point-mass binary tuple `![δ_0, δ_1]` belongs to `distinguishableSet {id}`, whereas swapping
its two coordinates leaves `distinguishableSet {id}`. -/
theorem diracPair_mem_and_permuteTuple_swap_notMem_distinguishableSet :
    ![Measure.dirac (0 : Fin 2), Measure.dirac (1 : Fin 2)] ∈
        distinguishableSet {(id : Fin 2 → Fin 2)} ∧
      permuteTuple (Equiv.swap 0 1) ![Measure.dirac (0 : Fin 2), Measure.dirac (1 : Fin 2)] ∉
        distinguishableSet {(id : Fin 2 → Fin 2)} := by
  let P : Fin 2 → Measure (Fin 2) := ![Measure.dirac 0, Measure.dirac 1]
  have hprob : ∀ θ : Fin 2, IsProbabilityMeasure (P θ) := fun θ ↦ by
    fin_cases θ
    · change IsProbabilityMeasure (Measure.dirac (0 : Fin 2)); infer_instance
    · change IsProbabilityMeasure (Measure.dirac (1 : Fin 2)); infer_instance
  have hsep : IsSeparableClassifier P id := isSeparableClassifier_iff.mpr fun θ m hm ↦ by
    fin_cases θ <;> fin_cases m <;> first | exact (hm rfl).elim | simp [confusionProb_def, P]
  refine ⟨⟨hprob, id, Set.mem_singleton id, measurable_id, hsep⟩, fun ⟨_, g, hg, _, hgs⟩ ↦ ?_⟩
  rw [Set.mem_singleton_iff.mp hg] at hgs
  exact not_isSeparableClassifier_permuteTuple_of_ne_one hsep (by decide) hgs

/-- Existence of a binary probability-measure tuple `P`, classifier family `𝒢`, and permutation
`σ` with `P ∈ distinguishableSet 𝒢` and `permuteTuple σ P ∉ distinguishableSet 𝒢`. -/
theorem exists_permuteTuple_not_mem_distinguishableSet :
    ∃ (P : Fin 2 → Measure (Fin 2)) (𝒢 : Set (Fin 2 → Fin 2)) (σ : Equiv.Perm (Fin 2)),
      P ∈ distinguishableSet 𝒢 ∧ permuteTuple σ P ∉ distinguishableSet 𝒢 :=
  ⟨_, _, Equiv.swap 0 1, diracPair_mem_and_permuteTuple_swap_notMem_distinguishableSet⟩

end PermutationCounterexamples

/-! ### 2. Identification decay-rate and tie-breaking counterexamples -/

section IdentificationCounterexamples

private lemma map_infinitePi_fin {𝒳 : Type*} [MeasurableSpace 𝒳] (μ : ℕ → Measure 𝒳)
    [∀ s, IsProbabilityMeasure (μ s)] (k : ℕ) :
    (Measure.infinitePi μ).map (fun (X : ℕ → 𝒳) (i : Fin k) ↦ X i) =
      Measure.pi fun i : Fin k ↦ μ i := by
  rw [Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective, Measure.infinitePi_eq_pi]

/-- Symmetric `(3 / 5, 2 / 5)` binary distribution tuple on `Fin 2`. -/
noncomputable def prop33CounterexampleTuple : Fin 2 → Measure (Fin 2)
  | 0 => ENNReal.ofReal (3 / 5 : ℝ) • Measure.dirac 0 + ENNReal.ofReal (2 / 5 : ℝ) • Measure.dirac 1
  | 1 => ENNReal.ofReal (2 / 5 : ℝ) • Measure.dirac 0 + ENNReal.ofReal (3 / 5 : ℝ) • Measure.dirac 1

@[simp, grind =] theorem prop33CounterexampleTuple_zero : prop33CounterexampleTuple 0 =
    ENNReal.ofReal (3 / 5 : ℝ) • Measure.dirac 0 +
      ENNReal.ofReal (2 / 5 : ℝ) • Measure.dirac 1 := rfl

@[simp, grind =] theorem prop33CounterexampleTuple_one : prop33CounterexampleTuple 1 =
    ENNReal.ofReal (2 / 5 : ℝ) • Measure.dirac 0 +
      ENNReal.ofReal (3 / 5 : ℝ) • Measure.dirac 1 := rfl

/-- Each component of `prop33CounterexampleTuple` is a probability measure on `Fin 2`. -/
instance instIsProbabilityMeasureProp33CounterexampleTuple (θ : Fin 2) :
    IsProbabilityMeasure (prop33CounterexampleTuple θ) := by
  constructor; fin_cases θ <;>
    (simp only [Fin.zero_eta, Fin.mk_one, prop33CounterexampleTuple_zero,
      prop33CounterexampleTuple_one, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one];
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num)

/-- Singleton evaluation of `(prop33CounterexampleTuple θ).real`. -/
theorem prop33CounterexampleTuple_real_apply (θ m : Fin 2) :
    (prop33CounterexampleTuple θ).real {m} = if θ = m then 3 / 5 else 2 / 5 := by
  fin_cases θ <;> fin_cases m <;> simp [measureReal_def] <;> norm_num

/-- The identity classifier `id : Fin 2 → Fin 2` is separable for `prop33CounterexampleTuple`. -/
theorem isSeparableClassifier_prop33CounterexampleTuple :
    IsSeparableClassifier prop33CounterexampleTuple id := by
  rw [isSeparableClassifier_iff]; intro θ m hm
  have hp (a b : Fin 2) : confusionProb prop33CounterexampleTuple id a b =
      (prop33CounterexampleTuple a).real {b} := rfl
  rw [hp, hp, prop33CounterexampleTuple_real_apply, prop33CounterexampleTuple_real_apply]
  fin_cases θ <;> fin_cases m <;> simp_all <;> norm_num

/-- `prop33CounterexampleTuple` belongs to `distinguishableSet {id}`. -/
theorem prop33CounterexampleTuple_mem_distinguishableSet :
    prop33CounterexampleTuple ∈ distinguishableSet {(id : Fin 2 → Fin 2)} :=
  ⟨instIsProbabilityMeasureProp33CounterexampleTuple, id, Set.mem_singleton id, measurable_id,
    isSeparableClassifier_prop33CounterexampleTuple⟩

/-- The minimum separability gap of `prop33CounterexampleTuple` under `id` equals `1 / 5`. -/
@[simp, grind =] theorem minSeparabilityGap_prop33CounterexampleTuple :
    minSeparabilityGap prop33CounterexampleTuple id = 1 / 5 := by
  have hpair (θ m : Fin 2) (hm : m ≠ θ) :
      confusionPairGap prop33CounterexampleTuple id θ m = 1 / 5 := by
    change (prop33CounterexampleTuple θ).real {θ} - (prop33CounterexampleTuple θ).real {m} = 1 / 5
    rw [prop33CounterexampleTuple_real_apply, prop33CounterexampleTuple_real_apply]
    fin_cases θ <;> fin_cases m <;> simp_all <;> norm_num
  exact le_antisymm ((minSeparabilityGap_le_confusionPairGap prop33CounterexampleTuple id
    (θ := 0) (m := 1) (by decide)).trans_eq (hpair 0 1 (by decide)))
    ((le_minSeparabilityGap_iff (L := 1) le_rfl).mpr fun θ m hm ↦ (hpair θ m hm).ge)

private lemma onlineMeasure_prop33_all_zero_eq (k : ℕ) :
    (onlineMeasure prop33CounterexampleTuple 1).real {X : ℕ → Fin 2 | ∀ s < k, X s = 0} =
      (2 / 5 : ℝ) ^ k := by
  let proj : (ℕ → Fin 2) → (Fin k → Fin 2) := fun X i ↦ X (i : ℕ)
  have hproj : Measurable proj := Measurable.of_eval fun i ↦ measurable_pi_apply (i : ℕ)
  have hpre : {X : ℕ → Fin 2 | ∀ s < k, X s = 0} =
      proj ⁻¹' Set.univ.pi (fun _ : Fin k ↦ {(0 : Fin 2)}) := by ext X; simp [proj, Fin.forall_iff]
  have hmap : (onlineMeasure prop33CounterexampleTuple 1).map proj =
      Measure.pi (fun _ : Fin k ↦ prop33CounterexampleTuple 1) := by
    rw [onlineMeasure_def]; exact map_infinitePi_fin _ k
  rw [hpre, ← map_measureReal_apply hproj (MeasurableSet.univ_pi fun _ ↦ measurableSet_singleton 0),
    hmap, measureReal_def, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.toReal_pow, ← measureReal_def, prop33CounterexampleTuple_real_apply]; norm_num

/-- Lower bound `(2 / 5) ^ (t - 1)` on the misidentification probability of
`predictedClassAtRound id · t` at alternative `θ = 1` under `prop33CounterexampleTuple`. -/
theorem onlineMeasure_prop33CounterexampleTuple_predictedClassAtRound_ne_ge {t : ℕ} (ht : 1 ≤ t) :
    (2 / 5 : ℝ) ^ (t - 1) ≤ (onlineMeasure prop33CounterexampleTuple 1).real
      {X | predictedClassAtRound id X t ≠ 1} := by
  rw [← onlineMeasure_prop33_all_zero_eq (t - 1)]
  refine measureReal_mono fun X hX ↦ ?_
  simp only [mem_ofPred_eq] at hX ⊢
  rcases eq_or_lt_of_le ht with rfl | ht2
  · simp
  · let k := t - 1; have hk : k ≠ 0 := by omega
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    rw [predictedClassAtRound_def, empiricalArgmax_def, empiricalLabelArgmax_def]
    refine smallestArgmax_ne_iff.mpr (Or.inl ⟨0, ?_⟩)
    have hf0 : empiricalFreq (fun s ↦ id (X s)) k 0 = 1 := by
      rw [empiricalFreq_of_ne_zero _ hk]
      have hsum : (∑ s ∈ Finset.range k, if id (X s) = (0 : Fin 2) then (1 : ℝ) else 0) =
          ∑ _s ∈ Finset.range k, (1 : ℝ) :=
        Finset.sum_congr rfl fun s hs ↦
          ite_eq_left_iff.mpr fun h ↦ absurd (hX s (Finset.mem_range.mp hs)) h
      rw [hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
        inv_mul_cancel₀ hk_pos.ne']
    have hf1 : empiricalFreq (fun s ↦ id (X s)) k 1 = 0 := by
      rw [empiricalFreq_of_ne_zero _ hk, Finset.sum_eq_zero fun s hs ↦ ?_, mul_zero]
      simp [hX s (Finset.mem_range.mp hs)]
    linarith

/-- On `prop33CounterexampleTuple`, the misidentification probability of `predictedClassAtRound`
does not decay at unit exponential rate `O(e^{-t})`. -/
theorem not_isBigO_exp_neg_predictedClassAtRound_ne :
    ¬ ((fun t : ℕ ↦ (onlineMeasure prop33CounterexampleTuple 1).real
      {X | predictedClassAtRound id X t ≠ 1}) =O[atTop] (fun t : ℕ ↦ Real.exp (-(t : ℝ)))) := by
  intro hO; obtain ⟨c, hc⟩ := hO.bound
  let r : ℝ := 2 * Real.exp 1 / 5
  have hr_gt1 : 1 < r := by
    have he : (5 / 2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    dsimp [r]; linarith
  have hpow := (tendsto_pow_atTop_atTop_of_one_lt hr_gt1).eventually
    (eventually_ge_atTop (max 1 ((2 / 5) * c + 1)))
  obtain ⟨t, ht_O, ht_r, ht1⟩ := (hc.and (hpow.and (eventually_ge_atTop 1))).exists
  have hnorm_le : (2 / 5 : ℝ) ^ (t - 1) ≤ c * Real.exp (-(t : ℝ)) :=
    (onlineMeasure_prop33CounterexampleTuple_predictedClassAtRound_ne_ge ht1).trans
      (by simpa only [Real.norm_of_nonneg measureReal_nonneg,
        Real.norm_of_nonneg (Real.exp_pos _).le] using ht_O)
  have hexp_t : Real.exp (t : ℝ) = Real.exp 1 ^ t := by
    simpa only [Nat.mul_one, mul_one] using Real.exp_nat_mul 1 t
  have hmul := mul_le_mul_of_nonneg_left hnorm_le
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 5) (Real.exp_pos (t : ℝ)).le)
  have h25 : (2 / 5 : ℝ) * (2 / 5 : ℝ) ^ (t - 1) = (2 / 5 : ℝ) ^ t := by
    conv_rhs => rw [show t = t - 1 + 1 by omega, pow_succ']
  have hlhs : (2 / 5 : ℝ) * Real.exp (t : ℝ) * (2 / 5 : ℝ) ^ (t - 1) = r ^ t := by
    calc (2 / 5 : ℝ) * Real.exp (t : ℝ) * (2 / 5 : ℝ) ^ (t - 1)
        = (2 / 5 : ℝ) ^ t * Real.exp 1 ^ t := by rw [hexp_t, ← h25]; ring
      _ = r ^ t := by rw [← mul_pow]; dsimp [r]; ring
  have hrhs : (2 / 5 : ℝ) * Real.exp (t : ℝ) * (c * Real.exp (-(t : ℝ))) = (2 / 5) * c := by
    calc (2 / 5 : ℝ) * Real.exp (t : ℝ) * (c * Real.exp (-(t : ℝ)))
        = (2 / 5) * c * (Real.exp (t : ℝ) * Real.exp (-(t : ℝ))) := by ring
      _ = (2 / 5) * c := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  rw [hlhs, hrhs] at hmul; linarith [le_max_right 1 ((2 / 5) * c + 1)]

/-- At round `t = 3` under `prop33CounterexampleTuple`, the strict-inequality empirical-frequency
event has strictly smaller probability than `{X | predictedClassAtRound id X 3 ≠ 1}` because tie
events with `0 < 1` select label `0`. -/
theorem strict_union_lt_predictedClassAtRound_ne_three :
    (onlineMeasure prop33CounterexampleTuple 1).real
        {X | ∃ m ≠ (1 : Fin 2), empiricalLabelProb id X 2 1 < empiricalLabelProb id X 2 m} <
      (onlineMeasure prop33CounterexampleTuple 1).real
        {X | predictedClassAtRound id X 3 ≠ 1} := by
  let μ := onlineMeasure prop33CounterexampleTuple 1
  let S_strict : Set (ℕ → Fin 2) :=
    {X | ∃ m ≠ (1 : Fin 2), empiricalLabelProb id X 2 1 < empiricalLabelProb id X 2 m}
  let S_ne : Set (ℕ → Fin 2) := {X | predictedClassAtRound id X 3 ≠ 1}
  let T_tie : Set (ℕ → Fin 2) := {X | X 0 = 0 ∧ X 1 = 1}
  let pairProj : (ℕ → Fin 2) → Fin 2 × Fin 2 := fun X ↦ (X 0, X 1)
  have hpair_meas : Measurable pairProj := (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  have hemp2 (X : ℕ → Fin 2) (m : Fin 2) : empiricalLabelProb id X 2 m =
      (2 : ℝ)⁻¹ * ((if X 0 = m then 1 else 0) + (if X 1 = m then 1 else 0)) := by
    rw [empiricalLabelProb_of_ne_zero id X (by decide) m, Finset.sum_range_succ, Finset.range_one,
      Finset.sum_singleton]; rfl
  have hT_tie_meas : MeasurableSet T_tie :=
    ((measurable_pi_apply 0) (measurableSet_singleton 0)).inter
      ((measurable_pi_apply 1) (measurableSet_singleton 1))
  have hdisj : Disjoint S_strict T_tie := Set.disjoint_left.mpr fun X ⟨m, hm, hlt⟩ ⟨h0, h1⟩ ↦ by
    fin_cases m
    · simp only [Fin.zero_eta] at hlt; rw [hemp2, hemp2, h0, h1] at hlt; norm_num at hlt
    · exact hm rfl
  have hsub : S_strict ∪ T_tie ⊆ S_ne := by
    rintro X (⟨m, _, hlt⟩ | ⟨h0, h1⟩) <;>
      rw [mem_ofPred_eq, predictedClassAtRound_def, empiricalArgmax_def, empiricalLabelArgmax_def]
    · exact smallestArgmax_ne_iff.mpr (Or.inl ⟨m, hlt⟩)
    · refine smallestArgmax_ne_iff.mpr (Or.inr ⟨0, by decide, ?_⟩)
      change empiricalLabelProb id X 2 1 ≤ empiricalLabelProb id X 2 0
      rw [hemp2, hemp2, h0, h1]; norm_num
  have hT_pos : 0 < μ.real T_tie := by
    have hmap : μ.map pairProj =
        (prop33CounterexampleTuple 1).prod (prop33CounterexampleTuple 1) := by
      dsimp [μ, pairProj]; rw [onlineMeasure_def]
      exact Measure.infinitePi_map_eval_prod (by decide : (0 : ℕ) ≠ 1)
    have hpre : T_tie = pairProj ⁻¹' ({(0 : Fin 2)} ×ˢ {(1 : Fin 2)}) := by ext X; simp [T_tie,
      pairProj]
    rw [hpre, ← map_measureReal_apply hpair_meas ((measurableSet_singleton 0).prod
      (measurableSet_singleton 1)), hmap, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul,
      ← measureReal_def, ← measureReal_def, prop33CounterexampleTuple_real_apply,
      prop33CounterexampleTuple_real_apply]; norm_num
  linarith [(measureReal_union hdisj hT_tie_meas (μ := μ)).symm.trans_le (measureReal_mono hsub)]

end IdentificationCounterexamples

/-! ### 3. Harmonic-root and empirical-band drift counterexamples -/

section HarmonicAndBandCounterexamples

/-- For every `n ≥ 2`, the harmonic-square-root sum `∑_{i=1}^n 1 / √i` strictly exceeds `√n`. -/
theorem sqrt_lt_sum_Icc_one_div_sqrt {n : ℕ} (hn : 2 ≤ n) :
    √(n : ℝ) < ∑ i ∈ Finset.Icc 1 n, 1 / √(i : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide, Finset.sum_pair (by decide)]
    simp only [Nat.cast_one, Real.sqrt_one, div_one, Nat.cast_ofNat]
    have hsq2_pos : 0 < √(2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
    have hsq2_gt1 : 1 < √(2 : ℝ) := Real.sqrt_one ▸ Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hmul : (1 + 1 / √(2 : ℝ)) * √(2 : ℝ) = √(2 : ℝ) + 1 := by field_simp
    nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), hmul, hsq2_pos, hsq2_gt1]
  | succ m _ ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    let a : ℝ := √(m : ℝ); let b : ℝ := √((m + 1 : ℕ) : ℝ)
    have ha_pos : 0 < a := Real.sqrt_pos.mpr (by positivity)
    have hb_pos : 0 < b := Real.sqrt_pos.mpr (by positivity)
    have hab : a < b := Real.sqrt_lt_sqrt (by positivity) (by exact_mod_cast Nat.lt_succ_self m)
    have ha_sq : a * a = (m : ℝ) := Real.mul_self_sqrt (by positivity)
    have hb_sq : b * b = (m : ℝ) + 1 := by
      simpa [b, Nat.cast_add, Nat.cast_one] using
        Real.mul_self_sqrt (Nat.cast_nonneg (m + 1) : (0 : ℝ) ≤ (m + 1 : ℕ))
    linarith [(lt_div_iff₀ hb_pos).mpr (by nlinarith : (b - a) * b < 1)]

/-- Four-class probability-measure tuple on `Fin 4` used to witness failure of the unscaled
empirical-band average drift bound at `n =
  65` with strictly positive `onlineMeasure` probability. -/
noncomputable def lemmaB2Tuple : Fin 4 → Measure (Fin 4)
  | 0 => Measure.dirac 0
  | 1 => Measure.dirac 1
  | 2 => Measure.dirac 2
  | 3 => ENNReal.ofReal (1 / 1000 : ℝ) • Measure.dirac 0 +
      ENNReal.ofReal (1 / 10 : ℝ) • Measure.dirac 1 +
      ENNReal.ofReal (199 / 1000 : ℝ) • Measure.dirac 2 +
      ENNReal.ofReal (7 / 10 : ℝ) • Measure.dirac 3

@[simp, grind =] theorem lemmaB2Tuple_zero : lemmaB2Tuple 0 = Measure.dirac 0 := rfl
@[simp, grind =] theorem lemmaB2Tuple_one : lemmaB2Tuple 1 = Measure.dirac 1 := rfl
@[simp, grind =] theorem lemmaB2Tuple_two : lemmaB2Tuple 2 = Measure.dirac 2 := rfl
@[simp, grind =] theorem lemmaB2Tuple_three : lemmaB2Tuple 3 =
    ENNReal.ofReal (1 / 1000 : ℝ) • Measure.dirac 0 +
      ENNReal.ofReal (1 / 10 : ℝ) • Measure.dirac 1 +
      ENNReal.ofReal (199 / 1000 : ℝ) • Measure.dirac 2 +
      ENNReal.ofReal (7 / 10 : ℝ) • Measure.dirac 3 := rfl

/-- Every component of `lemmaB2Tuple` is a probability measure on `Fin 4`. -/
instance instIsProbabilityMeasureLemmaB2Tuple (θ : Fin 4) :
    IsProbabilityMeasure (lemmaB2Tuple θ) := by
  fin_cases θ
  · rw [Fin.zero_eta, lemmaB2Tuple_zero]; infer_instance
  · rw [Fin.mk_one, lemmaB2Tuple_one]; infer_instance
  · change IsProbabilityMeasure (lemmaB2Tuple 2); rw [lemmaB2Tuple_two]; infer_instance
  · change IsProbabilityMeasure (lemmaB2Tuple 3); constructor
    simp only [lemmaB2Tuple_three, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num

private def lemmaB2ScaledProb : Fin 4 → ℤ | 0 => 1 | 1 => 100 | 2 => 199 | 3 => 700

private lemma confusionProb_lemmaB2Tuple_three (j : Fin 4) :
    confusionProb lemmaB2Tuple id 3 j = (lemmaB2ScaledProb j : ℝ) / 1000 := by
  rw [confusionProb_def, show {x : Fin 4 | id x = j} = {j} by ext x; simp]
  fin_cases j <;> simp [lemmaB2ScaledProb, measureReal_def] <;> norm_num

/-- The identity classifier `id : Fin 4 → Fin 4` is separable for `lemmaB2Tuple`. -/
theorem isSeparableClassifier_lemmaB2Tuple : IsSeparableClassifier lemmaB2Tuple id := by
  rw [isSeparableClassifier_iff]; intro θ m hm; fin_cases θ
  · fin_cases m <;> simp_all [confusionProb_def]
  · fin_cases m <;> simp_all [confusionProb_def]
  · fin_cases m <;> simp_all [confusionProb_def]
  · change confusionProb lemmaB2Tuple id 3 m < confusionProb lemmaB2Tuple id 3 3
    rw [confusionProb_lemmaB2Tuple_three, confusionProb_lemmaB2Tuple_three]
    fin_cases m <;> simp_all [lemmaB2ScaledProb] <;> norm_num

/-- `lemmaB2Tuple` belongs to `distinguishableSet {id}`. -/
theorem lemmaB2Tuple_mem_distinguishableSet :
    lemmaB2Tuple ∈ distinguishableSet {(id : Fin 4 → Fin 4)} :=
  ⟨instIsProbabilityMeasureLemmaB2Tuple, id, Set.mem_singleton id, measurable_id,
    isSeparableClassifier_lemmaB2Tuple⟩

/-- At alternative `θ = 3`, `confusionNullGap lemmaB2Tuple id 3` equals `699 / 1000`. -/
@[simp, grind =] theorem confusionNullGap_lemmaB2Tuple_three :
    confusionNullGap lemmaB2Tuple id 3 = 699 / 1000 := by
  rw [confusionNullGap_def, confusionProb_lemmaB2Tuple_three, confusionProb_lemmaB2Tuple_three]
  simp [lemmaB2ScaledProb]; norm_num

/-- Deterministic label stream on `Fin 4` cycling through `(0, 1, 3)` for `s < 39` and `(1, 3)`
for `s ≥ 39`. -/
def lemmaB2Stream (s : ℕ) : Fin 4 :=
  if s < 39 then if s % 3 = 0 then 0 else if s % 3 = 1 then 1 else 3
  else if (s - 39) % 2 = 0 then 1 else 3

theorem lemmaB2Stream_def (s : ℕ) : lemmaB2Stream s =
    (if s < 39 then if s % 3 = 0 then 0 else if s % 3 = 1 then 1 else 3
      else if (s - 39) % 2 = 0 then 1 else 3) := rfl

private def lemmaB2CountNat (t : ℕ) : Fin 4 → ℕ
  | 0 => (min t 39 + 2) / 3
  | 1 => (min t 39 + 1) / 3 + (t - 39 + 1) / 2
  | 2 => 0
  | 3 => min t 39 / 3 + (t - 39) / 2

private def lemmaB2CountClosed (t : ℕ) (j : Fin 4) : ℤ := (lemmaB2CountNat t j : ℤ)

private lemma lemmaB2Count_eq_closed (t : ℕ) (j : Fin 4) :
    (∑ s ∈ Finset.range t, if lemmaB2Stream s = j then (1 : ℤ) else 0) =
      lemmaB2CountClosed t j := by
  suffices h : (∑ s ∈ Finset.range t, if lemmaB2Stream s = j then (1 : ℕ) else 0) =
      lemmaB2CountNat t j by
    simpa [lemmaB2CountClosed] using congrArg (Nat.cast : ℕ → ℤ) h
  induction t with
  | zero => fin_cases j <;> simp [lemmaB2CountNat]
  | succ t ih =>
    rw [Finset.sum_range_succ, ih]
    rcases lt_or_ge t 39 with ht | ht
    · have hmin1 : min (t + 1) 39 = t + 1 := Nat.min_eq_left (by omega)
      have hmin0 : min t 39 = t := Nat.min_eq_left (by omega)
      have hsub1 : t + 1 - 39 = 0 := by omega
      have hsub0 : t - 39 = 0 := by omega
      fin_cases j <;> dsimp [lemmaB2Stream, lemmaB2CountNat] <;> simp only [ht, ↓reduceIte]
      · simp only [hmin1, hmin0]; split_ifs <;> omega
      · simp only [hmin1, hmin0, hsub1, hsub0]; split_ifs <;> omega
      · rw [ite_eq_right_iff.mpr (by split_ifs <;> decide)]
      · simp only [hmin1, hmin0, hsub1, hsub0]; split_ifs <;> omega
    · have hmin1 : min (t + 1) 39 = 39 := Nat.min_eq_right (by omega)
      have hmin0 : min t 39 = 39 := Nat.min_eq_right ht
      have hnot : ¬ t < 39 := not_lt.mpr ht
      fin_cases j <;> dsimp [lemmaB2Stream, lemmaB2CountNat] <;> simp only [hnot, ↓reduceIte]
      · simp only [hmin1, hmin0]; split_ifs <;> omega
      · simp only [hmin1, hmin0]; split_ifs <;> omega
      · rw [ite_eq_right_iff.mpr (by split_ifs <;> decide)]
      · simp only [hmin1, hmin0]; split_ifs <;> omega

private lemma lemmaB2Count_band_omega : ∀ t : ℕ, 1 ≤ t → t ≤ 65 → ∀ j : Fin 4,
    2 * (1000 * lemmaB2CountClosed t j - (t : ℤ) * lemmaB2ScaledProb j) ^ 2 ≤
      13000000 * (t : ℤ) := by
  have hcheck : ∀ t ∈ Finset.Icc 1 65, ∀ j : Fin 4,
      2 * (1000 * (lemmaB2CountNat t j : ℤ) - (t : ℤ) * lemmaB2ScaledProb j) ^ 2 ≤
        13000000 * (t : ℤ) := by
    decide
  intro t ht1 ht65 j
  exact hcheck t (Finset.mem_Icc.mpr ⟨ht1, ht65⟩) j

private lemma lemmaB2Count_argmax_omega :
    (∀ s : ℕ, 1 ≤ s → s ≤ 39 → ∀ m : Fin 4,
      lemmaB2CountClosed s m ≤ lemmaB2CountClosed s 0) ∧
    (∀ s : ℕ, 40 ≤ s → s ≤ 64 →
      lemmaB2CountClosed s 0 < lemmaB2CountClosed s 1 ∧
      ∀ m : Fin 4, lemmaB2CountClosed s m ≤ lemmaB2CountClosed s 1) := by
  have h1 : ∀ s ∈ Finset.Icc 1 39, ∀ m : Fin 4,
      lemmaB2CountNat s m ≤ lemmaB2CountNat s 0 := by decide
  have h2 : ∀ s ∈ Finset.Icc 40 64,
      lemmaB2CountNat s 0 < lemmaB2CountNat s 1 ∧
      ∀ m : Fin 4, lemmaB2CountNat s m ≤ lemmaB2CountNat s 1 := by decide
  refine ⟨fun s hs1 hs39 m ↦ ?_, fun s hs40 hs64 ↦ ?_⟩
  · exact Int.ofNat_le.mpr (h1 s (Finset.mem_Icc.mpr ⟨hs1, hs39⟩) m)
  · obtain ⟨ha, hb⟩ := h2 s (Finset.mem_Icc.mpr ⟨hs40, hs64⟩)
    exact ⟨Int.ofNat_lt.mpr ha, fun m ↦ Int.ofNat_le.mpr (hb m)⟩

private lemma thirteen_lt_log_two_mul_65_cubed_and_lt_27_div_2 :
    13 < Real.log (2 * (65 : ℝ) ^ 3) ∧ Real.log (2 * (65 : ℝ) ^ 3) < 27 / 2 := by
  refine ⟨?_, ?_⟩
  · have he_lt : Real.exp 1 < 272 / 100 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hexp13 : Real.exp 13 < 2 * (65 : ℝ) ^ 3 :=
      (by norm_num : Real.exp 13 = Real.exp ((13 : ℕ) * 1)).trans_lt
        ((Real.exp_nat_mul 1 13).trans_lt ((pow_lt_pow_left₀ he_lt (Real.exp_pos 1).le
          (by norm_num)).trans (by norm_num)))
    simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos 13) hexp13
  · have he_gt : (27 / 10 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hexp27 : (2 * (65 : ℝ) ^ 3) ^ 2 < Real.exp 27 :=
      (by norm_num : (2 * (65 : ℝ) ^ 3) ^ 2 < (27 / 10 : ℝ) ^ 27).trans
        ((pow_lt_pow_left₀ he_gt (by norm_num) (by norm_num)).trans_eq
          ((Real.exp_nat_mul 1 27).symm.trans (by norm_num)))
    have hlog27 : Real.log ((2 * (65 : ℝ) ^ 3) ^ 2) < 27 := by
      simpa only [Real.log_exp] using Real.log_lt_log (by norm_num) hexp27
    rw [Real.log_pow] at hlog27
    norm_num at hlog27
    linarith

private lemma empiricalLabelProb_lemmaB2Stream (t : ℕ) (ht : t ≠ 0) (j : Fin 4) :
    empiricalLabelProb id lemmaB2Stream t j = (t : ℝ)⁻¹ * (lemmaB2CountClosed t j : ℝ) := by
  rw [empiricalLabelProb_of_ne_zero id lemmaB2Stream ht j]
  congr 1; rw [← lemmaB2Count_eq_closed t j]; simp

/-- `lemmaB2Stream` belongs to `empiricalBandEvent lemmaB2Tuple id 3 65`. -/
theorem lemmaB2Stream_mem_empiricalBandEvent :
    lemmaB2Stream ∈ empiricalBandEvent lemmaB2Tuple id 3 65 := by
  rw [mem_empiricalBandEvent_iff]; intro t ht1 ht65 j
  have ht0 : t ≠ 0 := by omega
  have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
  have hdec : (2 : ℝ) * (1000 * (lemmaB2CountClosed t j : ℝ) -
      (t : ℝ) * (lemmaB2ScaledProb j : ℝ)) ^ 2 ≤ 13000000 * (t : ℝ) := by
    exact_mod_cast lemmaB2Count_band_omega t ht1 ht65 j
  have hlog13 : (13 : ℝ) < Real.log (2 * (65 : ℝ) ^ 3) :=
    thirteen_lt_log_two_mul_65_cubed_and_lt_27_div_2.1
  have hsq_le : (empiricalLabelProb id lemmaB2Stream t j - confusionProb lemmaB2Tuple id 3 j) ^ 2 ≤
      Real.log (2 * (65 : ℝ) ^ 3) / (2 * (t : ℝ)) := by
    rw [empiricalLabelProb_lemmaB2Stream t ht0 j, confusionProb_lemmaB2Tuple_three j]
    have hdiff : (t : ℝ)⁻¹ * (lemmaB2CountClosed t j : ℝ) - (lemmaB2ScaledProb j : ℝ) / 1000 =
        (1000 * (lemmaB2CountClosed t j : ℝ) - (t : ℝ) * (lemmaB2ScaledProb j : ℝ)) /
          (1000 * (t : ℝ)) := by
      have := ht_pos.ne'; field_simp
    rw [hdiff, div_pow, le_div_iff₀ (by positivity)]
    have hdiv : (1000 * (lemmaB2CountClosed t j : ℝ) - (t : ℝ) * (lemmaB2ScaledProb j : ℝ)) ^ 2 /
        (1000 * (t : ℝ)) ^ 2 * (2 * (t : ℝ)) =
        2 * (1000 * (lemmaB2CountClosed t j : ℝ) - (t : ℝ) * (lemmaB2ScaledProb j : ℝ)) ^ 2 /
          (1000000 * (t : ℝ)) := by have := ht_pos.ne'; field_simp; ring
    rw [hdiv, div_le_iff₀ (by positivity)]
    nlinarith [hlog13]
  rw [empiricalRadius_def, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq_le

/-- Along `lemmaB2Stream ∈ empiricalBandEvent lemmaB2Tuple id 3 65`, the average empirical-argmax
null diff at `n = 65` is strictly below `confusionNullGap - √(2 log(2 · 65^3) / 65)`. -/
theorem mean_confusionLabelNullDiff_lemmaB2Stream_lt :
    (65 : ℝ)⁻¹ * (∑ s ∈ Finset.range 65,
      confusionLabelNullDiff lemmaB2Tuple id 3 (empiricalArgmax id lemmaB2Stream s)) <
        confusionNullGap lemmaB2Tuple id 3 - √(2 * Real.log (2 * (65 : ℝ) ^ 3) / 65) := by
  obtain ⟨harg0_om, harg1_om⟩ := lemmaB2Count_argmax_omega
  have harg0 : ∀ s < 40, empiricalArgmax id lemmaB2Stream s = 0 := fun s hs ↦ by
    rcases Nat.eq_zero_or_pos s with rfl | hs_pos; · exact empiricalArgmax_zero id lemmaB2Stream
    rw [empiricalArgmax_def, empiricalLabelArgmax_def]
    refine smallestArgmax_eq_iff.mpr ⟨fun m ↦ ?_, fun m hm ↦ absurd hm (Fin.not_lt_zero m)⟩
    change empiricalLabelProb id lemmaB2Stream s m ≤ empiricalLabelProb id lemmaB2Stream s 0
    rw [empiricalLabelProb_lemmaB2Stream s hs_pos.ne',
      empiricalLabelProb_lemmaB2Stream s hs_pos.ne']
    exact mul_le_mul_of_nonneg_left
      (by exact_mod_cast harg0_om s hs_pos (by omega) m) (by positivity)
  have harg1 : ∀ i < 25, empiricalArgmax id lemmaB2Stream (40 + i) = 1 := fun i hi ↦ by
    have hs_pos : 0 < 40 + i := by omega
    obtain ⟨hlt0, hle1⟩ := harg1_om (40 + i) (by omega) (by omega)
    rw [empiricalArgmax_def, empiricalLabelArgmax_def]
    refine smallestArgmax_eq_iff.mpr ⟨fun m ↦ ?_, fun m hm ↦ ?_⟩
    · change empiricalLabelProb id lemmaB2Stream _ m ≤ empiricalLabelProb id lemmaB2Stream _ 1
      rw [empiricalLabelProb_lemmaB2Stream _ hs_pos.ne',
        empiricalLabelProb_lemmaB2Stream _ hs_pos.ne']
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hle1 m) (by positivity)
    · have hm0 : m = 0 := by fin_cases m <;> simp_all
      subst hm0; change empiricalLabelProb id lemmaB2Stream _ 0 <
        empiricalLabelProb id lemmaB2Stream _ 1
      rw [empiricalLabelProb_lemmaB2Stream _ hs_pos.ne',
        empiricalLabelProb_lemmaB2Stream _ hs_pos.ne']
      exact mul_lt_mul_of_pos_left (by exact_mod_cast hlt0) (by positivity)
  have hdiff1 : confusionLabelNullDiff lemmaB2Tuple id 3 1 = 99 / 1000 := by
    rw [confusionLabelNullDiff_def, confusionProb_lemmaB2Tuple_three,
      confusionProb_lemmaB2Tuple_three]; simp [lemmaB2ScaledProb]; norm_num
  have hmean_eq : (65 : ℝ)⁻¹ * (∑ s ∈ Finset.range 65,
      confusionLabelNullDiff lemmaB2Tuple id 3 (empiricalArgmax id lemmaB2Stream s)) =
      99 / 2600 := by
    rw [show (65 : ℕ) = 40 + 25 by rfl, Finset.sum_range_add,
      Finset.sum_eq_zero fun s hs ↦ by
        rw [harg0 s (Finset.mem_range.mp hs), confusionLabelNullDiff_zero],
      Finset.sum_congr rfl fun i hi ↦ by rw [harg1 i (Finset.mem_range.mp hi), hdiff1],
      zero_add, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; norm_num
  have hlog27 : Real.log (2 * (65 : ℝ) ^ 3) < 27 / 2 :=
    thirteen_lt_log_two_mul_65_cubed_and_lt_27_div_2.2
  have hrad_lt : √(2 * Real.log (2 * (65 : ℝ) ^ 3) / 65) < 65 / 100 := by
    refine (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 65 / 100)).mpr ?_
    calc 2 * Real.log (2 * (65 : ℝ) ^ 3) / 65 < 2 * (27 / 2) / 65 := by gcongr
      _ < (65 / 100) ^ 2 := by norm_num
  rw [hmean_eq, confusionNullGap_lemmaB2Tuple_three]; linarith

/-- The Lemma B.2 counterexample event at `n = 65` has strictly positive probability under
`onlineMeasure lemmaB2Tuple 3`. -/
theorem onlineMeasure_lemmaB2_counterexample_pos :
    0 < (onlineMeasure lemmaB2Tuple 3).real
      {X : ℕ → Fin 4 | X ∈ empiricalBandEvent lemmaB2Tuple id 3 65 ∧
        (65 : ℝ)⁻¹ * (∑ s ∈ Finset.range 65,
          confusionLabelNullDiff lemmaB2Tuple id 3 (empiricalArgmax id X s)) <
            confusionNullGap lemmaB2Tuple id 3 -
              √(2 * Real.log (2 * (65 : ℝ) ^ 3) / 65)} := by
  let C : Set (ℕ → Fin 4) := Set.pi (Finset.range 65 : Set ℕ) fun s ↦ {lemmaB2Stream s}
  have hsub : C ⊆ {X : ℕ → Fin 4 | X ∈ empiricalBandEvent lemmaB2Tuple id 3 65 ∧
      (65 : ℝ)⁻¹ * (∑ s ∈ Finset.range 65,
        confusionLabelNullDiff lemmaB2Tuple id 3 (empiricalArgmax id X s)) <
          confusionNullGap lemmaB2Tuple id 3 - √(2 * Real.log (2 * (65 : ℝ) ^ 3) / 65)} := by
    intro X hX
    have hagree : ∀ s < 65, X s = lemmaB2Stream s := fun s hs ↦
      Set.mem_singleton_iff.mp (hX s (Finset.mem_coe.mpr (Finset.mem_range.mpr hs)))
    refine ⟨?_, ?_⟩
    · rw [mem_empiricalBandEvent_iff]
      intro t ht1 ht65 j
      have hprob : empiricalLabelProb id X t j = empiricalLabelProb id lemmaB2Stream t j :=
        empiricalFreq_congr (fun i hi ↦ hagree i (by omega)) j
      rw [hprob]
      exact mem_empiricalBandEvent_iff.mp lemmaB2Stream_mem_empiricalBandEvent t ht1 ht65 j
    · have hsum : (∑ s ∈ Finset.range 65,
          confusionLabelNullDiff lemmaB2Tuple id 3 (empiricalArgmax id X s)) =
          ∑ s ∈ Finset.range 65,
            confusionLabelNullDiff lemmaB2Tuple id 3 (empiricalArgmax id lemmaB2Stream s) :=
        Finset.sum_congr rfl fun s hs ↦ by
          simp only [empiricalArgmax_def, id_eq]
          congr 1
          exact empiricalLabelArgmax_congr fun i hi ↦
            hagree i (lt_trans hi (Finset.mem_range.mp hs))
      rw [hsum]
      exact mean_confusionLabelNullDiff_lemmaB2Stream_lt
  have hmeas_C : onlineMeasure lemmaB2Tuple 3 C =
      ∏ s ∈ Finset.range 65, lemmaB2Tuple 3 {lemmaB2Stream s} := by
    rw [onlineMeasure_def]
    exact Measure.infinitePi_pi (fun _ : ℕ ↦ lemmaB2Tuple 3) fun _ _ ↦ measurableSet_singleton _
  have hpos_pt : ∀ j : Fin 4, 0 < lemmaB2Tuple 3 {j} := fun j ↦ by
    fin_cases j <;> simp [lemmaB2Tuple_three, ENNReal.ofReal_pos]
  have hC_ne : onlineMeasure lemmaB2Tuple 3 C ≠ 0 := by
    rw [hmeas_C, Finset.prod_ne_zero_iff]
    exact fun s _ ↦ (hpos_pt (lemmaB2Stream s)).ne'
  have hC_real_pos : 0 < (onlineMeasure lemmaB2Tuple 3).real C := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos hC_ne (measure_ne_top _ _)
  exact lt_of_lt_of_le hC_real_pos (measureReal_mono hsub)

/-- Genuine-carrier counterexample showing that membership in `empiricalBandEvent P g θ n` under a
separable classifier does not imply the unscaled `Δ_θ - √(2 log(2 n^3) / n)` lower bound, and
that the violating event has strictly positive `onlineMeasure P θ` probability. -/
theorem exists_empiricalBandEvent_not_lemma_B2_bound :
    ∃ (P : Fin 4 → Measure (Fin 4)) (g : Fin 4 → Fin 4) (θ : Fin 4) (n : ℕ) (X : ℕ → Fin 4),
      P ∈ distinguishableSet {g} ∧ Measurable g ∧ IsSeparableClassifier P g ∧ θ ≠ 0 ∧ 1 ≤ n ∧
        X ∈ empiricalBandEvent P g θ n ∧
        (n : ℝ)⁻¹ * (∑ s ∈ Finset.range n, confusionLabelNullDiff P g θ (empiricalArgmax g X s)) <
          confusionNullGap P g θ - √(2 * Real.log (2 * (n : ℝ) ^ 3) / (n : ℝ)) ∧
        0 < (onlineMeasure P θ).real
          {X' : ℕ → Fin 4 | X' ∈ empiricalBandEvent P g θ n ∧
            (n : ℝ)⁻¹ * (∑ s ∈ Finset.range n,
              confusionLabelNullDiff P g θ (empiricalArgmax g X' s)) <
                confusionNullGap P g θ - √(2 * Real.log (2 * (n : ℝ) ^ 3) / (n : ℝ))} :=
  ⟨lemmaB2Tuple, id, 3, 65, lemmaB2Stream, lemmaB2Tuple_mem_distinguishableSet, measurable_id,
    isSeparableClassifier_lemmaB2Tuple, by decide, by decide, lemmaB2Stream_mem_empiricalBandEvent,
    by simpa using mean_confusionLabelNullDiff_lemmaB2Stream_lt,
    by simpa using onlineMeasure_lemmaB2_counterexample_pos⟩

end HarmonicAndBandCounterexamples

/-! ### 4. Global-argmax sequential change-point infinite Lorden detection delay -/

section GlobalSCDInfiniteDelay
variable {𝒳 : Type*} {L : ℕ}

private lemma scdGlobal_truncatedDelay_eq_on_allZeroPrefix (g : 𝒳 → Fin (L + 1)) {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) {T : ℕ} {X : ℕ → 𝒳} (hX : ∀ s < T, g (X s) = 0) :
    truncatedPostChangeDelay (scdGlobalStoppingTime g α) T (T + 2) X = ((T + 2 : ℕ) : ℝ) := by
  have harg : ∀ s ≤ 2 * T, empiricalArgmax g X s = 0 := fun s hs ↦ by
    rcases Nat.eq_zero_or_pos s with rfl | hs_pos; · exact empiricalArgmax_zero g X
    rw [empiricalArgmax_def, empiricalLabelArgmax_def]
    refine smallestArgmax_eq_iff.mpr ⟨fun m ↦ ?_, fun m hm ↦ absurd hm (Fin.not_lt_zero m)⟩
    rcases eq_or_ne m 0 with rfl | hm0; · exact le_rfl
    rw [empiricalFreq_of_ne_zero _ hs_pos.ne', empiricalFreq_of_ne_zero _ hs_pos.ne']
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    let k := min s T; have hsk_le : s - k ≤ k := by dsimp [k]; omega
    have hsplit (j : Fin (L + 1)) : (∑ i ∈ Finset.range s, if g (X i) = j then (1 : ℝ) else 0) =
        (∑ i ∈ Finset.range k, if g (X i) = j then (1 : ℝ) else 0) +
          ∑ i ∈ Finset.range (s - k), if g (X (k + i)) = j then (1 : ℝ) else 0 := by
      conv_lhs => rw [show s = k + (s - k) by dsimp [k]; omega, Finset.sum_range_add]
    have hm_sum : (∑ i ∈ Finset.range s, if g (X i) = m then (1 : ℝ) else 0) ≤ (k : ℝ) := by
      rw [hsplit m, Finset.sum_eq_zero fun i hi ↦ ite_eq_right_iff.mpr fun hgi ↦ absurd
        ((hX i ((Finset.mem_range.mp hi).trans_le (Nat.min_le_right s T))).symm.trans hgi)
        hm0.symm, zero_add]
      have h1 : (∑ _i ∈ Finset.range (s - k), (1 : ℝ)) = ((s - k : ℕ) : ℝ) := by simp
      have hle1 : ∀ i ∈ Finset.range (s - k),
          (if g (X (k + i)) = m then (1 : ℝ) else 0) ≤ 1 := fun _ _ ↦ by
        split_ifs <;> norm_num
      exact (Finset.sum_le_sum hle1).trans (h1.symm ▸ Nat.cast_le.mpr hsk_le)
    have h0_sum : (k : ℝ) ≤ ∑ i ∈ Finset.range s, if g (X i) = 0 then (1 : ℝ) else 0 := by
      rw [hsplit 0, Finset.sum_congr rfl fun i hi ↦ ite_eq_left_iff.mpr fun hne ↦ absurd
        (hX i ((Finset.mem_range.mp hi).trans_le (Nat.min_le_right s T))) hne,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.range (s - k)) ↦
        (by split_ifs <;> norm_num : (0 : ℝ) ≤ if g (X (k + i)) = 0 then 1 else 0)]
    exact hm_sum.trans h0_sum
  have hpay : ∀ s ≤ 2 * T, classifierBetPayoff g X s = 0 := fun s hs ↦ by
    rw [classifierBetPayoff_def, labelBetPayoff_def, ← empiricalArgmax_def, harg s hs, sub_self]
  have hcand : ∀ k, ∀ n ≤ 2 * T + 1, candidateGlobalWealthProcess g k n X = 1 := fun k n hn ↦ by
    rw [candidateGlobalWealthProcess_def]
    have hprod : ∀ lam : ℝ, (∏ s ∈ Finset.Ico k n, (1 + lam * classifierBetPayoff g X s)) = 1 :=
      fun lam ↦ Finset.prod_eq_one fun s hs ↦ by
        rw [hpay s (by linarith [(Finset.mem_Ico.mp hs).2]), mul_zero, add_zero]
    simp [hprod]
  have hlt_tau : ((2 * T + 1 : ℕ) : WithTop ℕ) < scdGlobalStoppingTime g α X := by
    rw [scdGlobalStoppingTime_def, lt_wealthStoppingTime_iff]; intro n hn1 hn_le
    rw [scdEDetector_eq_sup' _ hn1, show (fun k ↦ candidateGlobalWealthProcess g k n X) =
      fun _ ↦ 1 from funext fun k ↦ hcand k n hn_le, Finset.sup'_const]
    exact one_lt_one_div hα.1 hα.2
  have hdelay_ge : ((T + 2 : ℕ) : ℝ≥0∞) ≤ postChangeDelay (scdGlobalStoppingTime g α) T X := by
    cases hτ : scdGlobalStoppingTime g α X with
    | top => rw [postChangeDelay_of_eq_top hτ]; exact le_top
    | coe m =>
      rw [hτ] at hlt_tau; rw [postChangeDelay_of_eq_coe hτ]
      exact Nat.cast_le.mpr (by have hm : 2 * T + 1 < m := WithTop.coe_lt_coe.mp hlt_tau; omega)
  rw [truncatedPostChangeDelay_def, min_eq_right hdelay_ge, ENNReal.toReal_natCast]

/-- For every change-point `T`, separable classifier `g` (`1 ≤ L`), and filtration `ℱ` refining
`classifierFiltration g hg`, the essential supremum of the conditional post-change delay of
`scdGlobalStoppingTime g α` is at least `T + 2`. -/
theorem essSup_condPostChangeDelay_scdGlobalStoppingTime_ge [MeasurableSpace 𝒳] (hL : 1 ≤ L)
    (P : Fin (L + 1) → Measure 𝒳) [∀ m, IsProbabilityMeasure (P m)] {g : 𝒳 → Fin (L + 1)}
    (hg : Measurable g) (hsep : IsSeparableClassifier P g) (θ : Fin (L + 1)) {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (T : ℕ)
    {ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → 𝒳))}
    (hℱ : classifierFiltration g hg ≤ ℱ) :
    ((T + 2 : ℕ) : ℝ≥0∞) ≤
      essSup (condPostChangeDelay (changePointMeasure P T θ) (ℱ T) (scdGlobalStoppingTime g α) T)
        (changePointMeasure P T θ) := by
  let μT := changePointMeasure P T θ
  let A : Set (ℕ → 𝒳) := {X | ∀ s < T, g (X s) = 0}
  let proj : (ℕ → 𝒳) → (Fin T → Fin (L + 1)) := fun X i ↦ g (X (i : ℕ))
  have hA_pre : A = proj ⁻¹' Set.univ.pi (fun _ : Fin T ↦ {(0 : Fin (L + 1))}) := by
    ext X; simp [A, proj, Fin.forall_iff]
  have hmA : MeasurableSet[ℱ T] A := hℱ T A (by
    rw [classifierFiltration_eq_comap hg T, hA_pre]
    exact ⟨_, MeasurableSet.univ_pi fun _ ↦ measurableSet_singleton 0, rfl⟩)
  have hA_meas : MeasurableSet A := ℱ.le T A hmA
  have hA_pos : 0 < μT.real A := by
    let idx1 : Fin (L + 1) := ⟨1, by omega⟩
    have hp0_pos : 0 < confusionProb P g 0 0 := (confusionProb_nonneg P g 0 idx1).trans_lt
      (isSeparableClassifier_iff.mp hsep 0 idx1 (by simp [idx1, Fin.ext_iff]))
    have hproj_meas : Measurable proj :=
      Measurable.of_eval fun i ↦ hg.comp (measurable_pi_apply (i : ℕ))
    have : ∀ s : ℕ,
        IsProbabilityMeasure (if (s : WithTop ℕ) < (T : WithTop ℕ) then P 0 else P θ) :=
      fun _ ↦ by split_ifs <;> infer_instance
    have hmap : μT.map proj = Measure.pi (fun _ : Fin T ↦ confusionMeasure P g 0) := by
      let rawProj : (ℕ → 𝒳) → (Fin T → 𝒳) := fun X i ↦ X (i : ℕ)
      have hraw : Measurable rawProj := Measurable.of_eval fun i ↦ measurable_pi_apply (i : ℕ)
      let gFin : (Fin T → 𝒳) → (Fin T → Fin (L + 1)) := fun u i ↦ g (u i)
      have hgFin : Measurable gFin := Measurable.of_eval fun i ↦ hg.comp (measurable_pi_apply i)
      have hproj_eq : proj = gFin ∘ rawProj := rfl
      rw [hproj_eq, ← Measure.map_map hgFin hraw]
      dsimp [μT]; rw [changePointMeasure_def, map_infinitePi_fin _ T]
      have hfn_eq : (fun i : Fin T ↦
          if ((i : ℕ) : WithTop ℕ) < (T : WithTop ℕ) then P 0 else P θ) =
          (fun _ : Fin T ↦ P 0) :=
        funext fun i ↦ (ite_eq_left_iff (x := P 0) (y := P θ)).mpr fun h ↦
          absurd (WithTop.coe_lt_coe.mpr i.isLt) h
      have hmap_pi : (Measure.pi (fun _ : Fin T ↦ P 0)).map (fun u (i : Fin T) ↦ g (u i)) =
          Measure.pi fun _ : Fin T ↦ (P 0).map g :=
        Measure.pi_map_pi (f := fun _ : Fin T ↦ g) (fun _ ↦ hg.aemeasurable)
      rw [hfn_eq]; exact hmap_pi
    rw [hA_pre, ← map_measureReal_apply hproj_meas
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_singleton 0), hmap, measureReal_def,
      Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow,
      ← measureReal_def, confusionMeasure_real_singleton P hg 0 0]
    exact pow_pos hp0_pos T
  by_contra! hlt
  set E := essSup (condPostChangeDelay μT (ℱ T) (scdGlobalStoppingTime g α) T) μT
  have hE_top : E ≠ ⊤ := ne_top_of_lt hlt
  have hE_lt : E.toReal < ((T + 2 : ℕ) : ℝ) := by
    simpa only [ENNReal.toReal_natCast] using
      ENNReal.toReal_strict_mono (ENNReal.natCast_ne_top (T + 2)) hlt
  have htrunc_int : Integrable (truncatedPostChangeDelay (scdGlobalStoppingTime g α) T (T + 2))
      μT := integrable_truncatedPostChangeDelay
        (isStoppingTime_scdGlobalStoppingTime hg α).measurable' T (T + 2)
  have hce_le : ∀ᵐ X ∂μT,
      (μT[truncatedPostChangeDelay (scdGlobalStoppingTime g α) T (T + 2) | ℱ T]) X ≤ E.toReal :=
    (ENNReal.ae_le_essSup (condPostChangeDelay μT (ℱ T) (scdGlobalStoppingTime g α) T)
      (μ := μT)).mono fun _ hX ↦
        (ENNReal.ofReal_le_iff_le_toReal hE_top).mp ((le_iSup _ (T + 2)).trans hX)
  have hint_eq : ((T + 2 : ℕ) : ℝ) * μT.real A ≤ E.toReal * μT.real A := by
    calc ((T + 2 : ℕ) : ℝ) * μT.real A
        = ∫ _X in A, ((T + 2 : ℕ) : ℝ) ∂μT := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ = ∫ X in A, truncatedPostChangeDelay (scdGlobalStoppingTime g α) T (T + 2) X ∂μT :=
          setIntegral_congr_fun hA_meas fun X hX ↦
            (scdGlobal_truncatedDelay_eq_on_allZeroPrefix g hα hX).symm
      _ = ∫ X in A,
            (μT[truncatedPostChangeDelay (scdGlobalStoppingTime g α) T (T + 2) | ℱ T]) X ∂μT :=
          (setIntegral_condExp (ℱ.le T) htrunc_int hmA).symm
      _ ≤ ∫ _X in A, E.toReal ∂μT := setIntegral_mono_ae integrable_condExp.integrableOn
            (integrableOn_const (measure_ne_top μT A)) hce_le
      _ = E.toReal * μT.real A := by rw [setIntegral_const, smul_eq_mul, mul_comm]
  exact not_lt_of_ge (le_of_mul_le_mul_right hint_eq hA_pos) hE_lt

/-- For every `1 ≤ L`, probability-measure tuple `P`, measurable separable classifier `g`,
post-change class `θ`, and threshold parameter `α ∈ (0, 1)`, the global-argmax change-point rule
`scdGlobalStoppingTime g α` has infinite Lorden delay under `classifierFiltration g hg`. -/
theorem lordenDetectionDelay_scdGlobalStoppingTime_eq_top [MeasurableSpace 𝒳] (hL : 1 ≤ L)
    (P : Fin (L + 1) → Measure 𝒳) [∀ m, IsProbabilityMeasure (P m)] {g : 𝒳 → Fin (L + 1)}
    (hg : Measurable g) (hsep : IsSeparableClassifier P g) (θ : Fin (L + 1)) {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    lordenDetectionDelay P (classifierFiltration g hg) θ (scdGlobalStoppingTime g α) = ⊤ := by
  rw [eq_top_iff, ← ENNReal.iSup_natCast, lordenDetectionDelay_def]
  refine iSup_le fun k : ℕ ↦ (Nat.cast_le.mpr (by omega : k ≤ k + 2)).trans
    ((essSup_condPostChangeDelay_scdGlobalStoppingTime_ge hL P hg hsep θ hα k le_rfl).trans
      (le_iSup (fun t : ℕ ↦ essSup (condPostChangeDelay (changePointMeasure P t θ)
        (classifierFiltration g hg t) (scdGlobalStoppingTime g α) t)
        (changePointMeasure P t θ)) k))

/-- Infinite Lorden detection delay of `scdGlobalStoppingTime g α` with respect to the full
observation filtration `onlineFiltration 𝒳`. -/
theorem lordenDetectionDelay_onlineFiltration_scdGlobalStoppingTime_eq_top [MeasurableSpace 𝒳]
    (hL : 1 ≤ L) (P : Fin (L + 1) → Measure 𝒳) [∀ m, IsProbabilityMeasure (P m)]
    {g : 𝒳 → Fin (L + 1)} (hg : Measurable g) (hsep : IsSeparableClassifier P g)
    (θ : Fin (L + 1)) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    lordenDetectionDelay P (onlineFiltration 𝒳) θ (scdGlobalStoppingTime g α) = ⊤ := by
  rw [eq_top_iff, ← ENNReal.iSup_natCast, lordenDetectionDelay_def]
  refine iSup_le fun k : ℕ ↦ (Nat.cast_le.mpr (by omega : k ≤ k + 2)).trans
    ((essSup_condPostChangeDelay_scdGlobalStoppingTime_ge hL P hg hsep θ hα k
      (classifierFiltration_le_onlineFiltration g hg)).trans (le_iSup (fun t : ℕ ↦ essSup
        (condPostChangeDelay (changePointMeasure P t θ) (onlineFiltration 𝒳 t)
          (scdGlobalStoppingTime g α) t) (changePointMeasure P t θ)) k))

end GlobalSCDInfiniteDelay

/-! ### 5. Uncountable VC-1 ERM failure without countable approximation -/

section OfflineVCErrata

/-- First uncountable ordinal interval `[0, ω₁]` equipped with the countable-cocountable
measurable space `MeasurableSpace.countableCocountable`. -/
def CocountableOmegaOne : Type 1 := ↑(Set.Iic (Ordinal.omega.{0} 1))

/-- Canonical linear order on `CocountableOmegaOne`. -/
noncomputable instance instLinearOrderCocountableOmegaOne : LinearOrder CocountableOmegaOne :=
  inferInstanceAs (LinearOrder ↑(Set.Iic (Ordinal.omega.{0} 1)))

/-- Canonical top element `ω₁` on `CocountableOmegaOne`. -/
noncomputable instance instOrderTopCocountableOmegaOne : OrderTop CocountableOmegaOne :=
  inferInstanceAs (OrderTop ↑(Set.Iic (Ordinal.omega.{0} 1)))

/-- Uncountability of `CocountableOmegaOne`. -/
instance instUncountableCocountableOmegaOne : Uncountable CocountableOmegaOne :=
  inferInstanceAs (Uncountable ↑(Set.Iic (Ordinal.omega.{0} 1)))

/-- Countable-cocountable measurable space on `CocountableOmegaOne`. -/
instance instMeasurableSpaceCocountableOmegaOne : MeasurableSpace CocountableOmegaOne :=
  MeasurableSpace.countableCocountable CocountableOmegaOne

/-- Singleton measurability on `CocountableOmegaOne`. -/
instance instMeasurableSingletonClassCocountableOmegaOne :
    MeasurableSingletonClass CocountableOmegaOne :=
  MeasurableSpace.measurableSingletonClass_countableCocountable CocountableOmegaOne

/-- Separable ground-truth classifier on `CocountableOmegaOne` mapping `⊤ ↦ 0` and `β < ⊤ ↦ 1`. -/
noncomputable def omegaOneTrueClassifier : CocountableOmegaOne → Fin 2 :=
  ({⊤}ᶜ : Set CocountableOmegaOne).indicator 1

theorem omegaOneTrueClassifier_def :
    omegaOneTrueClassifier = ({⊤}ᶜ : Set CocountableOmegaOne).indicator 1 := rfl

/-- Initial-segment classifier on `CocountableOmegaOne` mapping `β ≤ α ↦ 1` and `β > α ↦ 0`. -/
noncomputable def omegaOneSegClassifier (α : CocountableOmegaOne) : CocountableOmegaOne → Fin 2 :=
  (Set.Iic α).indicator 1

theorem omegaOneSegClassifier_def (α : CocountableOmegaOne) :
    omegaOneSegClassifier α = (Set.Iic α).indicator 1 := rfl

/-- Uncountable family of measurable binary classifiers on `CocountableOmegaOne` consisting of
`omegaOneTrueClassifier` together with all proper initial-segment indicators `α < ⊤`. -/
noncomputable def omegaOneVCClass : Set (CocountableOmegaOne → Fin 2) :=
  insert omegaOneTrueClassifier
    {g | ∃ α : CocountableOmegaOne, α < ⊤ ∧ omegaOneSegClassifier α = g}

theorem omegaOneVCClass_def : omegaOneVCClass =
    insert omegaOneTrueClassifier
      {g | ∃ α : CocountableOmegaOne, α < ⊤ ∧ omegaOneSegClassifier α = g} := rfl

/-- Probability-measure pair `![δ_⊤, cocountableMeasure]` on `CocountableOmegaOne`. -/
noncomputable def omegaOneTuple : Fin 2 → Measure CocountableOmegaOne :=
  ![Measure.dirac ⊤, cocountableMeasure CocountableOmegaOne]

theorem omegaOneTuple_def : omegaOneTuple =
    ![Measure.dirac ⊤, cocountableMeasure CocountableOmegaOne] := rfl

/-- Both coordinates of `omegaOneTuple` are probability measures. -/
instance instIsProbabilityMeasureOmegaOneTuple (θ : Fin 2) :
    IsProbabilityMeasure (omegaOneTuple θ) := by
  fin_cases θ
  · dsimp [omegaOneTuple]; infer_instance
  · dsimp [omegaOneTuple]
    exact instIsProbabilityMeasureCocountableMeasure (α := CocountableOmegaOne)

/-- Every classifier in `omegaOneVCClass` is measurable with respect to the countable-cocountable
σ-algebra on `CocountableOmegaOne`. -/
theorem measurable_of_mem_omegaOneVCClass {g : CocountableOmegaOne → Fin 2}
    (hg : g ∈ omegaOneVCClass) : Measurable g := by
  rcases hg with rfl | ⟨α, hα, rfl⟩
  · refine measurable_one.indicator ?_
    exact MeasurableSpace.measurableSet_countableCocountable_of_countable_compl (by simp)
  · refine measurable_one.indicator ?_
    have hcnt : (Set.Iic (α : ↑(Set.Iic (Ordinal.omega.{0} 1)))).Countable :=
      Ordinal.countable_Iic_of_lt_top.{0} hα
    exact MeasurableSpace.measurableSet_countableCocountable_of_countable hcnt

private lemma hasVCDimLe_one_of_isChain {𝒳 : Type*} {𝒞 : Set (Set 𝒳)}
    (hchain : ∀ A ∈ 𝒞, ∀ B ∈ 𝒞, A ⊆ B ∨ B ⊆ A) : HasVCDimLe 𝒞 1 := by
  classical
  intro S hS hshat
  obtain ⟨a, b, hab, hSab⟩ := Finset.card_eq_two.mp hS
  rw [hSab] at hshat
  have hpair : ShattersSet 𝒞 ({a, b} : Set 𝒳) := by simpa using hshat
  obtain ⟨A, hA, hAa⟩ := hpair (show ({a} : Set 𝒳) ⊆ {a, b} by simp)
  obtain ⟨B, hB, hBb⟩ := hpair (show ({b} : Set 𝒳) ⊆ {a, b} by simp)
  have haA : a ∈ A := (hAa.symm ▸ Set.mem_singleton a).2
  have hbA : b ∉ A := fun hb ↦ hab ((Set.mem_singleton_iff.mp (hAa ▸ ⟨by simp, hb⟩)).symm)
  have hbB : b ∈ B := (hBb.symm ▸ Set.mem_singleton b).2
  have haB : a ∉ B := fun ha ↦ hab (Set.mem_singleton_iff.mp (hBb ▸ ⟨by simp, ha⟩))
  rcases hchain A hA B hB with hAB | hBA
  · exact haB (hAB haA)
  · exact hbA (hBA hbB)

private lemma preimage_indicator_fin2_one {𝒳 : Type*} (s : Set 𝒳) :
    {x : 𝒳 | s.indicator (1 : 𝒳 → Fin 2) x = 1} = s := by
  ext x; by_cases hx : x ∈ s <;> simp [hx]

private lemma preimage_indicator_fin2_zero {𝒳 : Type*} (s : Set 𝒳) :
    {x : 𝒳 | s.indicator (1 : 𝒳 → Fin 2) x = 0} = sᶜ := by
  ext x; by_cases hx : x ∈ s <;> simp [hx]

private lemma iic_subset_compl_top {α : CocountableOmegaOne} (hα : α < ⊤) :
    Set.Iic α ⊆ ({⊤}ᶜ : Set CocountableOmegaOne) :=
  fun _ hx htop ↦ (htop ▸ hx).not_gt hα

/-- Both label-preimage families of `omegaOneVCClass` are nested chains and hence have VC dimension
at most `1`. -/
theorem hasVCDimLe_labelPreimageFamily_omegaOneVCClass (m : Fin 2) :
    HasVCDimLe (labelPreimageFamily omegaOneVCClass m) 1 := by
  have hchain1 : ∀ A ∈ labelPreimageFamily omegaOneVCClass 1,
      ∀ B ∈ labelPreimageFamily omegaOneVCClass 1, A ⊆ B ∨ B ⊆ A := by
    rintro _ ⟨g₁, rfl | ⟨α, hα, rfl⟩, rfl⟩ _ ⟨g₂, rfl | ⟨β, hβ, rfl⟩, rfl⟩
    · left; exact Subset.rfl
    · right; dsimp only
      rw [omegaOneTrueClassifier_def, omegaOneSegClassifier_def, preimage_indicator_fin2_one,
        preimage_indicator_fin2_one]
      exact iic_subset_compl_top hβ
    · left; dsimp only
      rw [omegaOneTrueClassifier_def, omegaOneSegClassifier_def, preimage_indicator_fin2_one,
        preimage_indicator_fin2_one]
      exact iic_subset_compl_top hα
    · dsimp only
      rw [omegaOneSegClassifier_def, omegaOneSegClassifier_def, preimage_indicator_fin2_one,
        preimage_indicator_fin2_one]
      exact (le_total α β).imp Set.Iic_subset_Iic.mpr Set.Iic_subset_Iic.mpr
  fin_cases m
  · refine hasVCDimLe_one_of_isChain ?_
    rintro _ ⟨g₁, hg₁, rfl⟩ _ ⟨g₂, hg₂, rfl⟩
    have h1 := hchain1 {x | g₁ x = 1} ⟨g₁, hg₁, rfl⟩ {x | g₂ x = 1} ⟨g₂, hg₂, rfl⟩
    have hc (g : CocountableOmegaOne → Fin 2) : {x | g x = 0} = {x | g x = 1}ᶜ := by
      ext x
      have hx := Fin.isLt (g x)
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Fin.ext_iff, Fin.val_zero, Fin.val_one]
      omega
    dsimp only
    change {x | g₁ x = 0} ⊆ {x | g₂ x = 0} ∨ {x | g₂ x = 0} ⊆ {x | g₁ x = 0}
    rw [hc g₁, hc g₂]
    exact h1.symm.imp Set.compl_subset_compl.mpr Set.compl_subset_compl.mpr
  · exact hasVCDimLe_one_of_isChain hchain1

/-- `omegaOneTrueClassifier` separates `omegaOneTuple` with unit margin `minSeparabilityGap = 1`,
placing `omegaOneTuple` in `distinguishableSet omegaOneVCClass`. -/
theorem isSeparableClassifier_and_gap_omegaOneTuple :
    IsSeparableClassifier omegaOneTuple omegaOneTrueClassifier ∧
      minSeparabilityGap omegaOneTuple omegaOneTrueClassifier = 1 ∧
      omegaOneTuple ∈ distinguishableSet omegaOneVCClass := by
  have hp00 : confusionProb omegaOneTuple omegaOneTrueClassifier 0 0 = 1 := by
    rw [confusionProb_def, omegaOneTrueClassifier_def, preimage_indicator_fin2_zero, compl_compl]
    simp [omegaOneTuple]
  have hp01 : confusionProb omegaOneTuple omegaOneTrueClassifier 0 1 = 0 := by
    rw [confusionProb_def, omegaOneTrueClassifier_def, preimage_indicator_fin2_one]
    simp [omegaOneTuple]
  have hp11 : confusionProb omegaOneTuple omegaOneTrueClassifier 1 1 = 1 := by
    rw [confusionProb_def, omegaOneTrueClassifier_def, preimage_indicator_fin2_one,
      omegaOneTuple_def, Matrix.cons_val_one, Matrix.cons_val_zero, measureReal_def,
      cocountableMeasure_apply_of_compl_countable (by simp), ENNReal.toReal_one]
  have hp10 : confusionProb omegaOneTuple omegaOneTrueClassifier 1 0 = 0 := by
    rw [confusionProb_def, omegaOneTrueClassifier_def, preimage_indicator_fin2_zero, compl_compl,
      omegaOneTuple_def, Matrix.cons_val_one, Matrix.cons_val_zero, measureReal_def,
      cocountableMeasure_apply_of_countable (countable_singleton (⊤ : CocountableOmegaOne)),
      ENNReal.toReal_zero]
  have hsep : IsSeparableClassifier omegaOneTuple omegaOneTrueClassifier := by
    rw [isSeparableClassifier_iff]
    intro θ m hm
    fin_cases θ <;> fin_cases m
    · exact (hm rfl).elim
    · change confusionProb omegaOneTuple omegaOneTrueClassifier 0 1 <
        confusionProb omegaOneTuple omegaOneTrueClassifier 0 0
      linarith
    · change confusionProb omegaOneTuple omegaOneTrueClassifier 1 0 <
        confusionProb omegaOneTuple omegaOneTrueClassifier 1 1
      linarith
    · exact (hm rfl).elim
  have hgap : minSeparabilityGap omegaOneTuple omegaOneTrueClassifier = 1 := by
    refine le_antisymm ?_ ((le_minSeparabilityGap_iff (L := 1) le_rfl).mpr fun θ m hm ↦ ?_)
    · have hle := minSeparabilityGap_le_confusionPairGap omegaOneTuple omegaOneTrueClassifier
        (θ := 0) (m := 1) (by decide)
      rw [confusionPairGap_def, hp00, hp01] at hle; linarith
    · fin_cases θ <;> fin_cases m
      · exact (hm rfl).elim
      · change 1 ≤ confusionPairGap omegaOneTuple omegaOneTrueClassifier 0 1
        rw [confusionPairGap_def, hp00, hp01]; norm_num
      · change 1 ≤ confusionPairGap omegaOneTuple omegaOneTrueClassifier 1 0
        rw [confusionPairGap_def, hp11, hp10]; norm_num
      · exact (hm rfl).elim
  exact ⟨hsep, hgap, ⟨instIsProbabilityMeasureOmegaOneTuple, omegaOneTrueClassifier,
    Set.mem_insert _ _, measurable_of_mem_omegaOneVCClass (Set.mem_insert _ _), hsep⟩⟩

private lemma offlineMeasure_omegaOneGoodSamples_eq_one (N : ℕ) :
    let E : Set (Fin 2 → Fin N → CocountableOmegaOne) :=
      {T | (∀ i : Fin N, T 0 i = ⊤) ∧ ∀ i : Fin N, T 1 i < ⊤}
    MeasurableSet E ∧ (offlineMeasure omegaOneTuple N).real E = 1 ∧
      (offlineMeasure omegaOneTuple N).real Eᶜ = 0 := by
  intro E
  let S : Fin 2 → Set (Fin N → CocountableOmegaOne) := fun θ ↦
    if θ = 0 then Set.univ.pi (fun _ : Fin N ↦ ({⊤} : Set CocountableOmegaOne))
    else Set.univ.pi (fun _ : Fin N ↦ ({⊤}ᶜ : Set CocountableOmegaOne))
  have hE_eq : E = Set.univ.pi S := by
    ext T
    simp only [E, S, Set.mem_ofPred_eq, Set.mem_univ_pi, Fin.forall_fin_two, ↓reduceIte,
      Fin.isValue, one_ne_zero, Set.mem_singleton_iff, Set.mem_compl_iff]
    exact and_congr_right' (forall_congr' fun i ↦ lt_top_iff_ne_top)
  have hS_meas : ∀ θ : Fin 2, MeasurableSet (S θ) := fun θ ↦ by
    fin_cases θ <;> simp [S, MeasurableSet.univ_pi]
  have hE_meas : MeasurableSet E := hE_eq ▸ MeasurableSet.univ_pi hS_meas
  have hμE : offlineMeasure omegaOneTuple N E = 1 := by
    rw [hE_eq, offlineMeasure_def, Measure.pi_pi, Fin.prod_univ_two]
    dsimp only [S]
    simp only [Fin.isValue, ↓reduceIte, one_ne_zero, Measure.pi_pi]
    have h0 : omegaOneTuple 0 {⊤} = 1 := by simp [omegaOneTuple]
    have h1 : omegaOneTuple 1 ({⊤}ᶜ) = 1 := by
      dsimp [omegaOneTuple]
      exact cocountableMeasure_apply_of_compl_countable (by simp)
    simp [h0, h1]
  have hrealE : (offlineMeasure omegaOneTuple N).real E = 1 := by
    simp [measureReal_def, hμE]
  have hsum : (offlineMeasure omegaOneTuple N).real E +
      (offlineMeasure omegaOneTuple N).real Eᶜ = 1 := by
    rw [← measureReal_union disjoint_compl_right hE_meas.compl, Set.union_compl_self, probReal_univ]
  exact ⟨hE_meas, hrealE, by linarith⟩

/-- Uniform VC concentration fails with probability `1` for `omegaOneVCClass` at every sample size
`1 ≤ N` and every threshold `γ ∈ (0, 1)`. -/
theorem offlineMeasure_omegaOneVCClass_sup_dev_eq_one {N : ℕ} (hN : 1 ≤ N) {γ : ℝ}
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    (offlineMeasure omegaOneTuple N).real
      {T : Fin 2 → Fin N → CocountableOmegaOne |
        ∃ g ∈ omegaOneVCClass,
          γ < |empiricalConfusionProb T g 1 1 - confusionProb omegaOneTuple g 1 1|} = 1 := by
  obtain ⟨_, hE1, _⟩ := offlineMeasure_omegaOneGoodSamples_eq_one N
  refine le_antisymm ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ) ?_
  rw [← hE1]
  refine measureReal_mono fun T ⟨_, hT1⟩ ↦ ?_
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  obtain ⟨α, hα, hlt⟩ : ∃ α : CocountableOmegaOne, α < ⊤ ∧ ∀ i : Fin N, T 1 i < α :=
    Ordinal.exists_lt_top_forall_gt.{0} (α := fun i : Fin N ↦ (T 1 i : ↑(Set.Iic _))) hT1
  refine ⟨omegaOneSegClassifier α, Or.inr ⟨α, hα, rfl⟩, ?_⟩
  have hemp : empiricalConfusionProb T (omegaOneSegClassifier α) 1 1 = 1 := by
    rw [empiricalConfusionProb_def]
    have hsum : (∑ i : Fin N, if omegaOneSegClassifier α (T 1 i) = 1 then (1 : ℝ) else 0) = N := by
      have hall : ∀ i : Fin N, omegaOneSegClassifier α (T 1 i) = 1 := fun i ↦ by
        simp [omegaOneSegClassifier, (hlt i).le]
      simp [hall]
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hsum, inv_mul_cancel₀ hN0]
  have hcnt : (Set.Iic α).Countable := Ordinal.countable_Iic_of_lt_top.{0} hα
  have hpop : confusionProb omegaOneTuple (omegaOneSegClassifier α) 1 1 = 0 := by
    rw [confusionProb_def, omegaOneSegClassifier_def, preimage_indicator_fin2_one,
      omegaOneTuple_def, Matrix.cons_val_one, Matrix.cons_val_zero, measureReal_def,
      cocountableMeasure_apply_of_countable hcnt, ENNReal.toReal_zero]
  rw [hemp, hpop, sub_zero, abs_one]
  exact hγ.2

/-- Every sample `T` in the probability-`1` event admits an ERM classifier in `omegaOneVCClass`
that fails population separability, so the ERM-separability event has probability `0` for all
`1 ≤ N`. -/
theorem offlineMeasure_omegaOneVCClass_erm_separable_eq_zero {N : ℕ} (hN : 1 ≤ N) :
    (offlineMeasure omegaOneTuple N).real
      {T : Fin 2 → Fin N → CocountableOmegaOne |
        ∀ ghat : CocountableOmegaOne → Fin 2,
          IsERMClassifier omegaOneVCClass T ghat → IsSeparableClassifier omegaOneTuple ghat} = 0 :=
  by
  obtain ⟨_, _, hEc0⟩ := offlineMeasure_omegaOneGoodSamples_eq_one N
  refine le_antisymm ((measureReal_mono ?_).trans_eq hEc0) measureReal_nonneg
  intro T hT ⟨hT0, hT1⟩
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨α, hα, hlt⟩ : ∃ α : CocountableOmegaOne, α < ⊤ ∧ ∀ i : Fin N, T 1 i < α :=
    Ordinal.exists_lt_top_forall_gt.{0} (α := fun i : Fin N ↦ (T 1 i : ↑(Set.Iic _))) hT1
  have hg_mem : omegaOneSegClassifier α ∈ omegaOneVCClass := Or.inr ⟨α, hα, rfl⟩
  have hg00 : empiricalConfusionProb T (omegaOneSegClassifier α) 0 0 = 1 := by
    rw [empiricalConfusionProb_def]
    have hall : ∀ i : Fin N, omegaOneSegClassifier α (T 0 i) = 0 := fun i ↦ by
      rw [hT0 i, omegaOneSegClassifier_def]; exact Set.indicator_of_notMem (not_le.mpr hα) 1
    simp [hall, inv_mul_cancel₀ hN0]
  have hg01 : empiricalConfusionProb T (omegaOneSegClassifier α) 0 1 = 0 := by
    rw [empiricalConfusionProb_def]
    have hall : ∀ i : Fin N, omegaOneSegClassifier α (T 0 i) ≠ 1 := fun i ↦ by
      rw [hT0 i, omegaOneSegClassifier_def, Set.indicator_of_notMem (not_le.mpr hα) 1]; decide
    simp [hall]
  have hg11 : empiricalConfusionProb T (omegaOneSegClassifier α) 1 1 = 1 := by
    rw [empiricalConfusionProb_def]
    have hall : ∀ i : Fin N, omegaOneSegClassifier α (T 1 i) = 1 := fun i ↦ by
      rw [omegaOneSegClassifier_def]; exact Set.indicator_of_mem (hlt i).le 1
    simp [hall, inv_mul_cancel₀ hN0]
  have hg10 : empiricalConfusionProb T (omegaOneSegClassifier α) 1 0 = 0 := by
    rw [empiricalConfusionProb_def]
    have hall : ∀ i : Fin N, omegaOneSegClassifier α (T 1 i) ≠ 0 := fun i ↦ by
      rw [omegaOneSegClassifier_def, Set.indicator_of_mem (hlt i).le 1, Pi.one_apply]
      exact one_ne_zero
    simp [hall]
  have hgap_one : empiricalSeparabilityGap T (omegaOneSegClassifier α) = 1 := by
    refine le_antisymm ?_ ?_
    · have hle := empiricalSeparabilityGap_le_sub T (omegaOneSegClassifier α)
        (θ := 0) (m := 1) (by decide)
      linarith
    · rw [empiricalSeparabilityGap_eq_inf' (L := 1) le_rfl, Finset.le_inf'_iff]
      rintro ⟨θ, m⟩ hmem
      have hm : m ≠ θ := (Finset.mem_offDiag.mp hmem).2.2.symm
      fin_cases θ <;> fin_cases m
      · exact (hm rfl).elim
      · change 1 ≤ empiricalConfusionProb T (omegaOneSegClassifier α) 0 0 -
          empiricalConfusionProb T (omegaOneSegClassifier α) 0 1; linarith
      · change 1 ≤ empiricalConfusionProb T (omegaOneSegClassifier α) 1 1 -
          empiricalConfusionProb T (omegaOneSegClassifier α) 1 0; linarith
      · exact (hm rfl).elim
  have herm : IsERMClassifier omegaOneVCClass T (omegaOneSegClassifier α) := by
    refine ⟨hg_mem, fun h _ ↦ ?_⟩
    have hle := empiricalSeparabilityGap_le_sub T h (θ := 0) (m := 1) (by decide)
    have hbdd1 : empiricalConfusionProb T h 0 0 ≤ 1 := by
      rw [empiricalConfusionProb_def]
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (g := fun _ : Fin N ↦ (1 : ℝ))
        fun i _ ↦ ?_) (by positivity)).trans_eq ?_
      · split_ifs <;> norm_num
      · rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hN0]
    have hbdd2 : 0 ≤ empiricalConfusionProb T h 0 1 := empiricalConfusionProb_nonneg T h 0 1
    linarith
  have hsep := hT (omegaOneSegClassifier α) herm
  have hcnt : (Set.Iic α).Countable := Ordinal.countable_Iic_of_lt_top.{0} hα
  have hpop11 : confusionProb omegaOneTuple (omegaOneSegClassifier α) 1 1 = 0 := by
    rw [confusionProb_def, omegaOneSegClassifier_def, preimage_indicator_fin2_one,
      omegaOneTuple_def, Matrix.cons_val_one, Matrix.cons_val_zero, measureReal_def,
      cocountableMeasure_apply_of_countable hcnt, ENNReal.toReal_zero]
  have hpop10 : confusionProb omegaOneTuple (omegaOneSegClassifier α) 1 0 = 1 := by
    rw [confusionProb_def, omegaOneSegClassifier_def, preimage_indicator_fin2_zero,
      omegaOneTuple_def, Matrix.cons_val_one, Matrix.cons_val_zero, measureReal_def,
      cocountableMeasure_apply_of_compl_countable (by simpa using hcnt), ENNReal.toReal_one]
  have hgt := isSeparableClassifier_iff.mp hsep 1 0 (by decide)
  linarith

/-- Without `IsCountablyApproximatedClass`, for every `δ ∈ (0, 1)` there exists `N ≥ 1` satisfying
both the explicit and implicit VC sample bounds on `(omegaOneTuple, omegaOneVCClass)` (`L = 1`,
`d = 1`, `minSeparabilityGap = 1`) while the ERM-separability probability is `0 < 1 - δ`. -/
theorem exists_uncountable_vc_one_erm_not_separable {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    (∀ g ∈ omegaOneVCClass, Measurable g) ∧
      (∀ m : Fin 2, HasVCDimLe (labelPreimageFamily omegaOneVCClass m) 1) ∧
      omegaOneTuple ∈ distinguishableSet omegaOneVCClass ∧
      ∃ N : ℕ, 1 ≤ N ∧
        max ((1 : ℕ) : ℝ)
          ((16 * ((1 : ℕ) : ℝ) /
              (minSeparabilityGap omegaOneTuple omegaOneTrueClassifier / 8) ^ 2) *
              Real.log (16 * Real.exp 1 /
                (minSeparabilityGap omegaOneTuple omegaOneTrueClassifier / 8) ^ 2) +
            (16 / (minSeparabilityGap omegaOneTuple omegaOneTrueClassifier / 8) ^ 2) *
              Real.log (4 * (((1 : ℕ) : ℝ) + 1) ^ 2 / δ)) ≤ (N : ℝ) ∧
        max ((1 : ℕ) : ℝ)
          ((8 / (minSeparabilityGap omegaOneTuple omegaOneTrueClassifier / 8) ^ 2) *
            Real.log ((((1 : ℕ) : ℝ) + 1) ^ 2 * 4 *
              (2 * Real.exp 1 * (N : ℝ) / ((1 : ℕ) : ℝ)) ^ (1 : ℕ) / δ)) ≤ (N : ℝ) ∧
        (offlineMeasure omegaOneTuple N).real
          {T : Fin 2 → Fin N → CocountableOmegaOne |
            ∀ ghat : CocountableOmegaOne → Fin 2,
              IsERMClassifier omegaOneVCClass T ghat →
                IsSeparableClassifier omegaOneTuple ghat} = 0 ∧
        (offlineMeasure omegaOneTuple N).real
          {T : Fin 2 → Fin N → CocountableOmegaOne |
            ∀ ghat : CocountableOmegaOne → Fin 2,
              IsERMClassifier omegaOneVCClass T ghat →
                IsSeparableClassifier omegaOneTuple ghat} < 1 - δ := by
  obtain ⟨_, hgap, hmem⟩ := isSeparableClassifier_and_gap_omegaOneTuple
  let γ : ℝ := minSeparabilityGap omegaOneTuple omegaOneTrueClassifier / 8
  let B : ℝ := (16 * (1 : ℝ) / γ ^ 2) * Real.log (16 * Real.exp 1 / γ ^ 2) +
    (16 / γ ^ 2) * Real.log (4 * ((1 : ℝ) + 1) ^ 2 / δ)
  let N : ℕ := max 1 ⌈B⌉₊
  have hN1 : 1 ≤ N := le_max_left 1 _
  have hN_exp : max ((1 : ℕ) : ℝ)
      ((16 * ((1 : ℕ) : ℝ) /
          (minSeparabilityGap omegaOneTuple omegaOneTrueClassifier / 8) ^ 2) *
          Real.log (16 * Real.exp 1 /
            (minSeparabilityGap omegaOneTuple omegaOneTrueClassifier / 8) ^ 2) +
        (16 / (minSeparabilityGap omegaOneTuple omegaOneTrueClassifier / 8) ^ 2) *
          Real.log (4 * (((1 : ℕ) : ℝ) + 1) ^ 2 / δ)) ≤ (N : ℝ) := by
    have h1 : B ≤ (N : ℝ) := (Nat.le_ceil B).trans (by exact_mod_cast le_max_right 1 ⌈B⌉₊)
    refine max_le (by exact_mod_cast le_max_left 1 ⌈B⌉₊) ?_
    simpa only [Nat.cast_one] using h1
  have hN_imp : max ((1 : ℕ) : ℝ)
      ((8 / (minSeparabilityGap omegaOneTuple omegaOneTrueClassifier / 8) ^ 2) *
        Real.log ((((1 : ℕ) : ℝ) + 1) ^ 2 * 4 *
          (2 * Real.exp 1 * (N : ℝ) / ((1 : ℕ) : ℝ)) ^ (1 : ℕ) / δ)) ≤ (N : ℝ) :=
    vc_sample_bound_of_explicit_bound (L := 1) (d := 1) le_rfl (by rw [hgap]; norm_num) hδ.1 hN_exp
  have hzero := offlineMeasure_omegaOneVCClass_erm_separable_eq_zero hN1
  exact ⟨fun _ hg ↦ measurable_of_mem_omegaOneVCClass hg,
    hasVCDimLe_labelPreimageFamily_omegaOneVCClass, hmem, N, hN1, hN_exp, hN_imp, hzero,
    by linarith [hzero, hδ.2]⟩

/-- `omegaOneVCClass` is not countably approximated (`¬ IsCountablyApproximatedClass`). -/
theorem not_isCountablyApproximatedClass_omegaOneVCClass :
    ¬ IsCountablyApproximatedClass omegaOneVCClass := by
  intro happr
  obtain ⟨hsep, _, hmem⟩ := isSeparableClassifier_and_gap_omegaOneTuple
  have hδ : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  obtain ⟨hmeas, hvc, _, N, _, hN_exp, _, _, hlt⟩ :=
    exists_uncountable_vc_one_erm_not_separable hδ
  have hge := erm_separable_of_explicit_vc_sample_bound (L := 1) (d := 1) le_rfl le_rfl happr
    hmeas hvc hmem (Set.mem_insert _ _) hsep hδ hN_exp
  linarith

end OfflineVCErrata

/-! ### 6. Finite-sample permutation-invariant exact power-one impossibility -/

section SampleSizePowerOneVacuity

/-- When distinct components `P m` and `P θ` have finite mutual KL divergences, no finite-sample
measurable stopping rule `τ` can satisfy exact power `1` (`β = 0`) and level `α < 1` simultaneously
across all permutations of `P`, because `offlineOnlineMeasure` under the swapped alternative is
mutually absolutely continuous with the null law. -/
theorem not_exists_perm_levelAlphaPowerOne_of_klDiv_ne_top {𝒳 : Type*} [MeasurableSpace 𝒳]
    {L N : ℕ} (hL : 1 ≤ L) {P : Fin (L + 1) → Measure 𝒳} [hprob : ∀ θ, IsProbabilityMeasure (P θ)]
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {θ m : Fin (L + 1)} (hm : m ≠ θ)
    (hkl₁ : klDiv (P m) (P θ) ≠ ⊤) (hkl₂ : klDiv (P θ) (P m) ≠ ⊤) :
    ¬ ∃ τ : ((Fin (L + 1) → Fin N → 𝒳) × (ℕ → 𝒳)) → WithTop ℕ, Measurable τ ∧
      ∀ σ : Equiv.Perm (Fin (L + 1)), IsLevelAlphaPowerOne (N := N) (permuteTuple σ P) α τ := by
  rintro ⟨τ, hτ, hperm⟩
  obtain ⟨σ₀, σ₁, idx1, h10, _, hkl01_eq⟩ := exists_perm_pair_offlineOnlineMeasure_klDiv_eq
    (N := N) hL P hm
  have : ∀ r, IsProbabilityMeasure (permuteTuple σ₀ P r) := fun r ↦ hprob (σ₀ r)
  have : ∀ r, IsProbabilityMeasure (permuteTuple σ₁ P r) := fun r ↦ hprob (σ₁ r)
  let μ₀ := offlineOnlineMeasure (permuteTuple σ₀ P) N 0
  let μ₁ := offlineOnlineMeasure (permuteTuple σ₁ P) N idx1
  have hkl01 : klDiv μ₀ μ₁ ≠ ⊤ := hkl01_eq ▸
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top N) (ENNReal.add_ne_top.mpr ⟨hkl₁, hkl₂⟩)
  have hac : μ₀ ≪ μ₁ := fun _ hs ↦ by_contra fun hns ↦ hkl01 (klDiv_of_not_ac fun h ↦ hns (h hs))
  let A : Set ((Fin (L + 1) → Fin N → 𝒳) × (ℕ → 𝒳)) := {ω | τ ω < ⊤}
  have hA_meas : MeasurableSet A := by
    rw [show A = (τ ⁻¹' {(⊤ : WithTop ℕ)})ᶜ by ext ω; simp [A, lt_top_iff_ne_top]]
    exact (hτ (measurableSet_singleton ⊤)).compl
  have hμ₁A : μ₁.real A = 1 := (isLevelAlphaPowerOne_iff.mp (hperm σ₁)).2 idx1 h10
  have hsum (ρ : Measure ((Fin (L + 1) → Fin N → 𝒳) × (ℕ → 𝒳))) [IsProbabilityMeasure ρ] :
      ρ.real A + ρ.real Aᶜ = 1 := by
    rw [← measureReal_union disjoint_compl_right hA_meas.compl, Set.union_compl_self, probReal_univ]
  have hμ₁Ac : μ₁ Aᶜ = 0 := ((ENNReal.toReal_eq_zero_iff _).mp
    (by linarith [hsum μ₁] : μ₁.real Aᶜ = 0)).resolve_right (measure_ne_top _ _)
  have hμ₀Ac : μ₀.real Aᶜ = 0 := by simp [measureReal_def, hac hμ₁Ac]
  linarith [hsum μ₀, (isLevelAlphaPowerOne_iff.mp (hperm σ₀)).1, hα.2]

end SampleSizePowerOneVacuity

end Papers.arxiv_2603_20135
