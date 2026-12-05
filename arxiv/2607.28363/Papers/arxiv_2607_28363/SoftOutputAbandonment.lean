module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Behrooz Razeghi, "Low-Pathwidth GRAND:
   Exact Likelihood-Ordered Enumeration for BPSK Transmission over Correlated Gaussian Noise",
   arXiv:2607.28363, https://arxiv.org/abs/2607.28363v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.GoodnessOfFit.BrierScore
public import Mathlib.Probability.Kernel.CondDistrib
public import Papers.arxiv_2607_28363.SoftOutputWeights

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


/-!
# Soft-Output Abandonment Bounds and First-Hit Calibration

Formalizes cumulative full-space mass and excess error probability bounds under query abandonment
with `ProbabilityTheory.condDistrib` and the scope counterexample for proper codebooks
(`prop:abandonment_tail_loss`, `rem:abandonment_bound_scope`), together with the Brier score,
extended-real binary log loss, and expected calibration error (`ssec:first_hit_calibration`) from
`arXiv:2607.28363v1` under standard Lean axioms.

## Main declarations
- `queriedPrefix`, `queriedCumulativeMass`, `fullSpaceTail`, `auxNoiseEffect`,
  `fullSpaceWeightKernel`, `condDistrib_auxNoiseEffect_ae_eq`, `codebookCondTail`,
  `abandonment_tail_loss`, `abandonment_tail_loss_channel`, `abandonment_bound_scope_counterexample`
- `firstHitErrorPred`, `calibrationBrierScore`, `binaryTermLogLoss`, `calibrationLogLoss`,
  `binMeanPred`, `binMeanErr`, `expectedCalibrationError`, `expectedCalibrationError_eq_zero_iff`

## Source correspondence
- Abandonment bounds and scope (`arXiv:2607.28363v1`): `eq:queried_prefix`, `eq:prefix_coverage`,
  `eq:fullspace_tail`, `eq:auxiliary_noise_effect_pattern`, `eq:auxiliary_posterior_identity`,
  `eq:auxiliary_tail_probability`, `prop:abandonment_tail_loss`, `eq:general_abandonment_bound`,
  `eq:codebook_conditioned_tail`, `eq:codebook_tail_abandonment_bound`,
  `eq:matched_flip_posterior`, `eq:posterior_tail_abandonment_bound`,
  `eq:uniform_tail_abandonment_bound`, `app:proof_prop_abandonment_tail_loss`,
  `rem:abandonment_bound_scope`
- First-hit calibration (`ssec:first_hit_calibration`): `eq:calibration_predictions`,
  `eq:calibration_brier`, `eq:calibration_logloss`, `eq:calibration_bin_means`,
  `eq:calibration_ece`

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2607_28363

open scoped BigOperators ENNReal Matrix ProbabilityTheory
open MeasureTheory ProbabilityTheory TauCeti.Probability

section AbandonmentBounds

/-- Queried prefix `A_τ(r) = {seq r q | q < τ}` of noise-effect patterns (`eq:queried_prefix`). -/
def queriedPrefix {n : ℕ} (seq : EuclideanSpace ℝ (Fin n) → Fin (2 ^ n) → (Fin n → ZMod 2))
    (r : EuclideanSpace ℝ (Fin n)) (τ : ℕ) : Finset (Fin n → ZMod 2) :=
  (Finset.univ.filter (fun q : Fin (2 ^ n) ↦ (q : ℕ) < τ)).image (seq r)
theorem queriedPrefix_def {n : ℕ}
    (seq : EuclideanSpace ℝ (Fin n) → Fin (2 ^ n) → (Fin n → ZMod 2))
    (r : EuclideanSpace ℝ (Fin n)) (τ : ℕ) : queriedPrefix seq r τ =
      (Finset.univ.filter (fun q : Fin (2 ^ n) ↦ (q : ℕ) < τ)).image (seq r) := by rfl
@[simp] theorem mem_queriedPrefix {n : ℕ}
    (seq : EuclideanSpace ℝ (Fin n) → Fin (2 ^ n) → (Fin n → ZMod 2))
    (r : EuclideanSpace ℝ (Fin n)) (τ : ℕ) (z : Fin n → ZMod 2) :
    z ∈ queriedPrefix seq r τ ↔ ∃ q : Fin (2 ^ n), (q : ℕ) < τ ∧ seq r q = z := by
  simp [queriedPrefix_def]
@[simp] theorem queriedPrefix_zero {n : ℕ}
    (seq : EuclideanSpace ℝ (Fin n) → Fin (2 ^ n) → (Fin n → ZMod 2))
    (r : EuclideanSpace ℝ (Fin n)) : queriedPrefix seq r 0 = ∅ := by ext z; simp
theorem queriedPrefix_of_ge {n : ℕ}
    {seq : EuclideanSpace ℝ (Fin n) → Fin (2 ^ n) → (Fin n → ZMod 2)}
    {r : EuclideanSpace ℝ (Fin n)} (hsurj : Function.Surjective (seq r))
    {τ : ℕ} (hτ : 2 ^ n ≤ τ) : queriedPrefix seq r τ = Finset.univ := by
  ext z; simp only [mem_queriedPrefix, Finset.mem_univ, iff_true]
  rcases hsurj z with ⟨q, hq⟩; exact ⟨q, lt_of_lt_of_le q.isLt hτ, hq⟩

/-- Normalized full-space cumulative mass `C_τ(r)` (`eq:prefix_coverage`) via `Finset.softmax`. -/
noncomputable def queriedCumulativeMass {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (seq : EuclideanSpace ℝ (Fin n) → Fin (2 ^ n) → (Fin n → ZMod 2))
    (r : EuclideanSpace ℝ (Fin n)) (τ : ℕ) : ℝ :=
  ∑ z ∈ queriedPrefix seq r τ, Finset.univ.softmax (fun u ↦ - quadMetric Q r u) z
theorem queriedCumulativeMass_def {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (seq : EuclideanSpace ℝ (Fin n) → Fin (2 ^ n) → (Fin n → ZMod 2))
    (r : EuclideanSpace ℝ (Fin n)) (τ : ℕ) :
    queriedCumulativeMass Q seq r τ =
      ∑ z ∈ queriedPrefix seq r τ, Finset.univ.softmax (fun u ↦ - quadMetric Q r u) z := by rfl
theorem queriedCumulativeMass_eq_sum_index {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    {seq : EuclideanSpace ℝ (Fin n) → Fin (2 ^ n) → (Fin n → ZMod 2)}
    {r : EuclideanSpace ℝ (Fin n)} (hinj : Function.Injective (seq r)) (τ : ℕ) :
    queriedCumulativeMass Q seq r τ =
      ∑ q ∈ Finset.univ.filter (fun q : Fin (2 ^ n) ↦ (q : ℕ) < τ),
        Finset.univ.softmax (fun u ↦ - quadMetric Q r u) (seq r q) := by
  rw [queriedCumulativeMass_def, queriedPrefix_def, Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
@[simp] theorem queriedCumulativeMass_zero {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (seq : EuclideanSpace ℝ (Fin n) → Fin (2 ^ n) → (Fin n → ZMod 2))
    (r : EuclideanSpace ℝ (Fin n)) : queriedCumulativeMass Q seq r 0 = 0 := by
  simp [queriedCumulativeMass_def]
theorem queriedCumulativeMass_of_ge {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    {seq : EuclideanSpace ℝ (Fin n) → Fin (2 ^ n) → (Fin n → ZMod 2)}
    {r : EuclideanSpace ℝ (Fin n)} (hsurj : Function.Surjective (seq r))
    {τ : ℕ} (hτ : 2 ^ n ≤ τ) : queriedCumulativeMass Q seq r τ = 1 := by
  rw [queriedCumulativeMass_def, queriedPrefix_of_ge hsurj hτ,
    Finset.sum_softmax Finset.univ_nonempty]

/-- Remaining full-space tail mass `T_τ(r) = 1 - C_τ(r)` (`eq:fullspace_tail`). -/
noncomputable def fullSpaceTail {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (seq : EuclideanSpace ℝ (Fin n) → Fin (2 ^ n) → (Fin n → ZMod 2))
    (r : EuclideanSpace ℝ (Fin n)) (τ : ℕ) : ℝ := 1 - queriedCumulativeMass Q seq r τ
theorem fullSpaceTail_def {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (seq : EuclideanSpace ℝ (Fin n) → Fin (2 ^ n) → (Fin n → ZMod 2))
    (r : EuclideanSpace ℝ (Fin n)) (τ : ℕ) :
    fullSpaceTail Q seq r τ = 1 - queriedCumulativeMass Q seq r τ := by rfl
theorem fullSpaceTail_eq_sum_compl {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (seq : EuclideanSpace ℝ (Fin n) → Fin (2 ^ n) → (Fin n → ZMod 2))
    (r : EuclideanSpace ℝ (Fin n)) (τ : ℕ) :
    fullSpaceTail Q seq r τ =
      ∑ z ∈ (queriedPrefix seq r τ)ᶜ, Finset.univ.softmax (fun u ↦ - quadMetric Q r u) z := by
  rw [fullSpaceTail_def, queriedCumulativeMass_def]
  have hsum := Finset.sum_add_sum_compl (queriedPrefix seq r τ)
    (Finset.univ.softmax (fun u ↦ - quadMetric Q r u))
  rw [Finset.sum_softmax Finset.univ_nonempty] at hsum; linarith
theorem fullSpaceTail_nonneg {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (seq : EuclideanSpace ℝ (Fin n) → Fin (2 ^ n) → (Fin n → ZMod 2))
    (r : EuclideanSpace ℝ (Fin n)) (τ : ℕ) : 0 ≤ fullSpaceTail Q seq r τ := by
  rw [fullSpaceTail_eq_sum_compl]
  exact Finset.sum_nonneg fun z _ ↦ Finset.softmax_nonneg _ _ z
theorem fullSpaceTail_le_one {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (seq : EuclideanSpace ℝ (Fin n) → Fin (2 ^ n) → (Fin n → ZMod 2))
    (r : EuclideanSpace ℝ (Fin n)) (τ : ℕ) : fullSpaceTail Q seq r τ ≤ 1 := by
  rw [fullSpaceTail_def, queriedCumulativeMass_def]
  exact sub_le_self 1 (Finset.sum_nonneg fun z _ ↦ Finset.softmax_nonneg _ _ z)
@[simp] theorem fullSpaceTail_zero {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (seq : EuclideanSpace ℝ (Fin n) → Fin (2 ^ n) → (Fin n → ZMod 2))
    (r : EuclideanSpace ℝ (Fin n)) : fullSpaceTail Q seq r 0 = 1 := by simp [fullSpaceTail_def]
theorem fullSpaceTail_of_ge {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    {seq : EuclideanSpace ℝ (Fin n) → Fin (2 ^ n) → (Fin n → ZMod 2)}
    {r : EuclideanSpace ℝ (Fin n)} (hsurj : Function.Surjective (seq r))
    {τ : ℕ} (hτ : 2 ^ n ≤ τ) : fullSpaceTail Q seq r τ = 0 := by
  rw [fullSpaceTail_def, queriedCumulativeMass_of_ge Q hsurj hτ, sub_self]

theorem measurable_hardDecision {n : ℕ} : Measurable (hardDecision (n := n)) := by
  refine Measurable.of_eval fun i ↦ ?_; rw [funext fun r ↦ hardDecision_apply r i]
  exact Measurable.ite (measurableSet_le measurable_const
    (EuclideanSpace.proj i).continuous.measurable) measurable_const measurable_const
private theorem measurable_candidateWord_comp {n : ℕ} {α : Type*} [MeasurableSpace α]
    {f g : α → (Fin n → ZMod 2)} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x ↦ candidateWord (f x) (g x)) := by
  rw [funext fun x ↦ candidateWord_def (f x) (g x)]; exact hf.add hg
private theorem measurable_softmax_neg_quadMetric {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (z : Fin n → ZMod 2) :
    Measurable (fun r ↦ Finset.univ.softmax (fun u ↦ - quadMetric Q r u) z) := by
  have hhd : Measurable (hardDecisionRef (n := n)) :=
    (funext hardDecisionRef_def).symm ▸
      (Measurable.of_discrete (f := bpskMod)).comp measurable_hardDecision
  have hres : Measurable (residualRef (n := n)) :=
    (funext residualRef_def).symm ▸ measurable_id.sub hhd
  have hu_m : ∀ i : Fin n, Measurable (fun r ↦ unaryCoeff Q r i) := fun i ↦
    (funext fun r ↦ unaryCoeff_def Q r i).symm ▸
      ((measurable_const.mul ((EuclideanSpace.proj i).continuous.measurable.comp hhd)).mul
        (Finset.measurable_sum Finset.univ fun j _ ↦ measurable_const.mul
          ((EuclideanSpace.proj j).continuous.measurable.comp hres))).add measurable_const
  have hp_m : ∀ i j : Fin n, Measurable (fun r ↦ pairwiseCoeff Q r i j) := fun i j ↦
    (funext fun r ↦ pairwiseCoeff_def Q r i j).symm ▸
      ((measurable_const.mul ((EuclideanSpace.proj i).continuous.measurable.comp hhd)).mul
        ((EuclideanSpace.proj j).continuous.measurable.comp hhd)).mul measurable_const
  have hquad : ∀ u : Fin n → ZMod 2, Measurable (fun r ↦ quadMetric Q r u) := fun u ↦
    (funext fun r ↦ quadMetric_def Q r u).symm ▸
      (Finset.measurable_sum Finset.univ fun i _ ↦ (hu_m i).mul measurable_const).add
        (Finset.measurable_sum Finset.univ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
          ((hp_m i j).mul measurable_const).mul measurable_const)
  simp_rw [Finset.softmax_apply]
  exact (Real.measurable_exp.comp (hquad z).neg).div
    (Finset.measurable_sum Finset.univ fun u _ ↦ Real.measurable_exp.comp (hquad u).neg)

/-- Auxiliary full-space noise-effect random variable `Z_aux(c, r) = y(r) + c`
(`eq:auxiliary_noise_effect_pattern`). -/
noncomputable def auxNoiseEffect {n : ℕ}
    (p : (Fin n → ZMod 2) × EuclideanSpace ℝ (Fin n)) : Fin n → ZMod 2 :=
  candidateWord (hardDecision p.2) p.1
theorem auxNoiseEffect_def {n : ℕ} (p : (Fin n → ZMod 2) × EuclideanSpace ℝ (Fin n)) :
    auxNoiseEffect p = candidateWord (hardDecision p.2) p.1 := by rfl
theorem measurable_auxNoiseEffect {n : ℕ} : Measurable (auxNoiseEffect (n := n)) :=
  measurable_candidateWord_comp (measurable_hardDecision.comp measurable_snd) measurable_fst

/-- Explicit Markov kernel assigning canonical `Finset.softmax` full-space weight to `{z}`. -/
noncomputable def fullSpaceWeightKernel {n : ℕ} (cov : Matrix (Fin n) (Fin n) ℝ) :
    Kernel (EuclideanSpace ℝ (Fin n)) (Fin n → ZMod 2) where
  toFun r := ∑ z : Fin n → ZMod 2,
    ENNReal.ofReal (Finset.univ.softmax (fun u ↦ - quadMetric cov⁻¹ r u) z) • Measure.dirac z
  measurable' := Measure.measurable_of_measurable_coe _ fun s _ ↦ by
    rw [show (fun r ↦ (∑ z : Fin n → ZMod 2,
        ENNReal.ofReal (Finset.univ.softmax (fun u ↦ - quadMetric cov⁻¹ r u) z) •
          Measure.dirac z) s) = fun r ↦ ∑ z : Fin n → ZMod 2,
        ENNReal.ofReal (Finset.univ.softmax (fun u ↦ - quadMetric cov⁻¹ r u) z) *
          Measure.dirac z s from funext fun _ ↦ by simp [sum_apply, smul_eq_mul]]
    exact Finset.measurable_sum Finset.univ fun z _ ↦
      (ENNReal.measurable_ofReal.comp
        (measurable_softmax_neg_quadMetric cov⁻¹ z)).mul measurable_const
theorem fullSpaceWeightKernel_def {n : ℕ} (cov : Matrix (Fin n) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) : fullSpaceWeightKernel cov r =
      ∑ z : Fin n → ZMod 2,
        ENNReal.ofReal (Finset.univ.softmax (fun u ↦ - quadMetric cov⁻¹ r u) z) •
          Measure.dirac z := by rfl
instance instIsMarkovKernelFullSpaceWeightKernel {n : ℕ} (cov : Matrix (Fin n) (Fin n) ℝ) :
    IsMarkovKernel (fullSpaceWeightKernel cov) := by
  refine ⟨fun r ↦ ⟨?_⟩⟩; rw [fullSpaceWeightKernel_def, sum_apply]
  simp_rw [show ∀ z : Fin n → ZMod 2,
    (ENNReal.ofReal (Finset.univ.softmax (fun u ↦ - quadMetric cov⁻¹ r u) z) •
      Measure.dirac z) Set.univ =
      ENNReal.ofReal (Finset.univ.softmax (fun u ↦ - quadMetric cov⁻¹ r u) z) from
    fun _ ↦ by simp [smul_eq_mul]]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ ↦ Finset.softmax_nonneg _ _ z),
    Finset.sum_softmax Finset.univ_nonempty, ENNReal.ofReal_one]

private theorem measure_finset_toReal {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsFiniteMeasure μ] (s : Finset α) :
    (μ s).toReal = ∑ x ∈ s, (μ {x}).toReal := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t hat ih =>
    rw [Finset.coe_cons, Set.insert_eq, measure_union (Set.disjoint_singleton_left.mpr hat)
      t.measurableSet, ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _), ih,
      Finset.sum_cons]

/-- Exact auxiliary full-space conditional distribution (`eq:auxiliary_posterior_identity`,
`eq:auxiliary_tail_probability`). -/
theorem condDistrib_auxNoiseEffect_ae_eq {n : ℕ} {cov : Matrix (Fin n) (Fin n) ℝ}
    (hcov : cov.PosDef) (seq : EuclideanSpace ℝ (Fin n) → Fin (2 ^ n) → (Fin n → ZMod 2)) :
    let μ := channelJointMeasure (Finset.univ : Finset (Fin n → ZMod 2)) cov
    (condDistrib auxNoiseEffect Prod.snd μ =ᵐ[μ.map Prod.snd] fullSpaceWeightKernel cov) ∧
      (∀ᵐ r ∂(μ.map Prod.snd), ∀ z : Fin n → ZMod 2,
        (condDistrib auxNoiseEffect Prod.snd μ r {z}).toReal =
          Finset.univ.softmax (fun u ↦ - quadMetric cov⁻¹ r u) z) ∧
      (∀ᵐ r ∂(μ.map Prod.snd), ∀ τ : ℕ, (condDistrib auxNoiseEffect Prod.snd μ r
        ((queriedPrefix seq r τ : Set (Fin n → ZMod 2))ᶜ)).toReal =
          fullSpaceTail cov⁻¹ seq r τ) := by
  intro μ
  have hdisint : μ.map (fun p ↦ (p.2, auxNoiseEffect p)) =
      (μ.map Prod.snd) ⊗ₘ fullSpaceWeightKernel cov := by
    let φ : EuclideanSpace ℝ (Fin n) × (Fin n → ZMod 2) →
        EuclideanSpace ℝ (Fin n) × (Fin n → ZMod 2) :=
      fun p ↦ (p.1, candidateWord (hardDecision p.1) p.2)
    have hφ : Measurable φ := measurable_fst.prodMk
      (measurable_candidateWord_comp (measurable_hardDecision.comp measurable_fst) measurable_snd)
    rw [show μ.map (fun p ↦ (p.2, auxNoiseEffect p)) = (μ.map Prod.swap).map φ by
      rw [Measure.map_map hφ measurable_swap]; rfl,
      ← compProd_channelPosteriorKernel_eq hcov Finset.univ_nonempty]
    refine Measure.ext_prod fun {s t} hs ht ↦ ?_
    rw [Measure.map_apply hφ (hs.prod ht), Measure.compProd_apply (hφ (hs.prod ht)),
      Measure.compProd_apply_prod hs ht, ← lintegral_indicator hs]
    refine lintegral_congr fun r ↦ ?_
    classical
    rw [channelPosteriorKernel_def, sum_apply, show Prod.mk r ⁻¹' (φ ⁻¹' (s ×ˢ t)) =
      if r ∈ s then candidateWord (hardDecision r) ⁻¹' t else ∅ by
        ext c; by_cases hr : r ∈ s <;> simp [φ, hr]]
    by_cases hr : r ∈ s
    · simp only [hr, ↓reduceIte, Set.indicator_of_mem, fullSpaceWeightKernel_def, sum_apply]
      refine Finset.sum_bij (fun c _ ↦ candidateWord (hardDecision r) c)
        (fun _ _ ↦ Finset.mem_univ _) (fun c₁ _ c₂ _ heq ↦ ?_)
        (fun z _ ↦ ⟨candidateWord (hardDecision r) z, Finset.mem_univ _,
          candidateWord_involutive (hardDecision r) z⟩) (fun c _ ↦ ?_)
      · have := congrArg (candidateWord (hardDecision r)) heq
        rwa [candidateWord_involutive (hardDecision r) c₁,
          candidateWord_involutive (hardDecision r) c₂] at this
      · simp only [smul_apply, smul_eq_mul]
        rw [softmax_eq_uniformPosterior_univ hcov r,
          candidateWord_involutive (hardDecision r) c]; congr 1
        rw [Measure.dirac_apply' c MeasurableSet.of_discrete,
          Measure.dirac_apply' (candidateWord (hardDecision r) c) ht]
        by_cases hct : candidateWord (hardDecision r) c ∈ t <;> simp [hct]
    · simp [hr]
  have hae := condDistrib_ae_eq_of_measure_eq_compProd_of_measurable
    measurable_snd measurable_auxNoiseEffect hdisint
  have hsing : ∀ (r : EuclideanSpace ℝ (Fin n)) (z : Fin n → ZMod 2),
      (fullSpaceWeightKernel cov r {z}).toReal =
        Finset.univ.softmax (fun u ↦ - quadMetric cov⁻¹ r u) z := fun r z ↦ by
    rw [fullSpaceWeightKernel_def, sum_apply, Finset.sum_eq_single z
      (fun u _ huz ↦ by simp [Measure.dirac_apply' u (MeasurableSet.singleton z), Ne.symm huz])
      (fun hnot ↦ False.elim (hnot (Finset.mem_univ z)))]
    simp [smul_eq_mul, ENNReal.toReal_ofReal (Finset.softmax_nonneg _ _ z)]
  refine ⟨hae, ?_, ?_⟩
  · filter_upwards [hae] with r hr z; rw [hr, hsing]
  · filter_upwards [hae] with r hr τ
    rw [hr, ← Finset.coe_compl, measure_finset_toReal, fullSpaceTail_eq_sum_compl]
    exact Finset.sum_congr rfl fun z _ ↦ hsing r z

/-- Codebook-conditioned posterior tail `T_τ^C(r) = Pr{Z ∉ A_τ(r) | R = r}`
(`eq:codebook_conditioned_tail`). -/
noncomputable def codebookCondTail {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (Z_rv : Ω → (Fin n → ZMod 2)) (R_rv : Ω → EuclideanSpace ℝ (Fin n))
    (seq : EuclideanSpace ℝ (Fin n) → Fin (2 ^ n) → (Fin n → ZMod 2))
    (r : EuclideanSpace ℝ (Fin n)) (t : ℕ) : ℝ :=
  (condDistrib Z_rv R_rv P r ((queriedPrefix seq r t : Set (Fin n → ZMod 2))ᶜ)).toReal
theorem codebookCondTail_def {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (Z_rv : Ω → (Fin n → ZMod 2)) (R_rv : Ω → EuclideanSpace ℝ (Fin n))
    (seq : EuclideanSpace ℝ (Fin n) → Fin (2 ^ n) → (Fin n → ZMod 2))
    (r : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    codebookCondTail P Z_rv R_rv seq r t =
      (condDistrib Z_rv R_rv P r
        ((queriedPrefix seq r t : Set (Fin n → ZMod 2))ᶜ)).toReal := by
  rfl

private theorem measurable_set_notMem_queriedPrefix {n : ℕ}
    {seq : EuclideanSpace ℝ (Fin n) → Fin (2 ^ n) → (Fin n → ZMod 2)} (hseq_m : Measurable seq)
    {τ : EuclideanSpace ℝ (Fin n) → ℕ} (hτ_m : Measurable τ) :
    MeasurableSet {p : EuclideanSpace ℝ (Fin n) × (Fin n → ZMod 2) |
      p.2 ∉ queriedPrefix seq p.1 (τ p.1)} := by
  rw [show {p : EuclideanSpace ℝ (Fin n) × (Fin n → ZMod 2) |
      p.2 ∉ queriedPrefix seq p.1 (τ p.1)} =
      ⋂ q : Fin (2 ^ n), ({p | ¬ (q : ℕ) < τ p.1} ∪ {p | seq p.1 q ≠ p.2}) by
    ext ⟨r, z⟩; simp only [Set.mem_ofPred, mem_queriedPrefix, not_exists, not_and, Set.mem_iInter,
      Set.mem_union]; exact forall_congr' fun _ ↦ by tauto]
  exact MeasurableSet.iInter fun q ↦ MeasurableSet.union
    (measurableSet_lt measurable_const (hτ_m.comp measurable_fst)).compl
    (measurableSet_eq_fun ((measurable_pi_apply q).comp (hseq_m.comp measurable_fst))
      measurable_snd).compl

private theorem measurable_lpGrandDecode_ne {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {C_rv : Ω → (Fin n → ZMod 2)} (hC_m : Measurable C_rv)
    {R_rv : Ω → EuclideanSpace ℝ (Fin n)} (hR_m : Measurable R_rv) (C : Finset (Fin n → ZMod 2))
    {seq : EuclideanSpace ℝ (Fin n) → Fin (2 ^ n) → (Fin n → ZMod 2)} (hseq_m : Measurable seq)
    {τ : EuclideanSpace ℝ (Fin n) → ℕ} (hτ_m : Measurable τ) :
    MeasurableSet
      {ω | lpGrandDecode (R_rv ω) C (seq (R_rv ω)) (τ (R_rv ω)) ≠ some (C_rv ω)} := by
  suffices h : MeasurableSet {ω | lpGrandDecode (R_rv ω) C (seq (R_rv ω)) (τ (R_rv ω)) =
      some (C_rv ω)} from h.compl
  rw [show {ω | lpGrandDecode (R_rv ω) C (seq (R_rv ω)) (τ (R_rv ω)) = some (C_rv ω)} =
      ⋃ qStar : Fin (2 ^ n), ({ω | (qStar : ℕ) < τ (R_rv ω)} ∩
        {ω | candidateWord (hardDecision (R_rv ω)) (seq (R_rv ω) qStar) ∈ C} ∩
        (⋂ q : Fin (2 ^ n),
          {ω | q < qStar → candidateWord (hardDecision (R_rv ω)) (seq (R_rv ω) q) ∉ C}) ∩
        {ω | C_rv ω = candidateWord (hardDecision (R_rv ω)) (seq (R_rv ω) qStar)}) by
    ext ω; simp only [Set.mem_ofPred, lpGrandDecode_eq_some_iff, Set.mem_iUnion,
      Set.mem_inter_iff, Set.mem_iInter]; exact exists_congr fun _ ↦ by tauto]
  have hcw : ∀ q : Fin (2 ^ n),
      Measurable (fun ω ↦ candidateWord (hardDecision (R_rv ω)) (seq (R_rv ω) q)) := fun q ↦
    measurable_candidateWord_comp (measurable_hardDecision.comp hR_m)
      ((measurable_pi_apply q).comp (hseq_m.comp hR_m))
  refine MeasurableSet.iUnion fun qStar ↦ ((MeasurableSet.inter (MeasurableSet.inter
    (measurableSet_lt measurable_const (hτ_m.comp hR_m))
    ((hcw qStar) (MeasurableSet.of_discrete (s := (C : Set (Fin n → ZMod 2))))))
    (MeasurableSet.iInter fun q ↦ ?_)).inter (measurableSet_eq_fun hC_m (hcw qStar)))
  by_cases hq : q < qStar
  · simp only [hq, true_implies]
    exact (hcw q) (MeasurableSet.of_discrete (s := (C : Set (Fin n → ZMod 2))ᶜ))
  · simp [hq]

/-- Proposition (`prop:abandonment_tail_loss`): excess error probability under query abandonment
at full probability-space generality, establishing all four inequalities. -/
theorem abandonment_tail_loss {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {C_rv : Ω → (Fin n → ZMod 2)} (hC_m : Measurable C_rv)
    {R_rv : Ω → EuclideanSpace ℝ (Fin n)} (hR_m : Measurable R_rv)
    (C : Finset (Fin n → ZMod 2)) (hC_mem : ∀ ω, C_rv ω ∈ C)
    {seq : EuclideanSpace ℝ (Fin n) → Fin (2 ^ n) → (Fin n → ZMod 2)}
    (hseq_m : Measurable seq)
    {τ : EuclideanSpace ℝ (Fin n) → ℕ} (hτ_le : ∀ r, τ r ≤ 2 ^ n) (hτ_m : Measurable τ) :
    let Z_rv : Ω → (Fin n → ZMod 2) := fun ω ↦ candidateWord (hardDecision (R_rv ω)) (C_rv ω)
    let errFull : ℝ :=
      P.real {ω | lpGrandDecode (R_rv ω) C (seq (R_rv ω)) (2 ^ n) ≠ some (C_rv ω)}
    let errAb : ℝ :=
      P.real {ω | lpGrandDecode (R_rv ω) C (seq (R_rv ω)) (τ (R_rv ω)) ≠ some (C_rv ω)}
    (0 ≤ errAb - errFull ∧
      errAb - errFull ≤ P.real {ω | Z_rv ω ∉ queriedPrefix seq (R_rv ω) (τ (R_rv ω))}) ∧
    (errAb ≤ errFull + ∫ r, codebookCondTail P Z_rv R_rv seq r (τ r) ∂(P.map R_rv)) ∧
    (∀ Q : Matrix (Fin n) (Fin n) ℝ,
      (∀ᵐ r ∂(P.map R_rv), ∀ z : Fin n → ZMod 2,
        (condDistrib Z_rv R_rv P r {z}).toReal =
          Finset.univ.softmax (fun u ↦ - quadMetric Q r u) z) →
      (∀ᵐ r ∂(P.map R_rv),
        codebookCondTail P Z_rv R_rv seq r (τ r) = fullSpaceTail Q seq r (τ r)) ∧
      (errAb ≤ errFull + ∫ r, fullSpaceTail Q seq r (τ r) ∂(P.map R_rv)) ∧
      (∀ ε : ℝ,
        (∀ᵐ r ∂(P.map R_rv), fullSpaceTail Q seq r (τ r) ≤ ε) → errAb ≤ errFull + ε)) := by
  intro Z_rv errFull errAb
  have hZ_m : Measurable Z_rv :=
    measurable_candidateWord_comp (measurable_hardDecision.comp hR_m) hC_m
  let E_full : Set Ω := {ω | lpGrandDecode (R_rv ω) C (seq (R_rv ω)) (2 ^ n) ≠ some (C_rv ω)}
  let E_ab : Set Ω := {ω | lpGrandDecode (R_rv ω) C (seq (R_rv ω)) (τ (R_rv ω)) ≠ some (C_rv ω)}
  let E_miss : Set Ω := {ω | Z_rv ω ∉ queriedPrefix seq (R_rv ω) (τ (R_rv ω))}
  have hS_m := measurable_set_notMem_queriedPrefix hseq_m hτ_m
  have hsub : E_full ⊆ E_ab := fun ω hfull ↦ by
    by_contra hab
    change ¬ lpGrandDecode (R_rv ω) C (seq (R_rv ω)) (τ (R_rv ω)) ≠ some (C_rv ω) at hab
    rcases (lpGrandDecode_eq_some_iff _ _ _ _ _).mp (not_not.mp hab) with
      ⟨qStar, hlt, hmem, hmin, heq⟩
    exact hfull ((lpGrandDecode_eq_some_iff _ _ _ _ _).mpr
      ⟨qStar, lt_of_lt_of_le hlt (hτ_le (R_rv ω)), hmem, hmin, heq⟩)
  have hdiff_sub : E_ab \ E_full ⊆ E_miss := fun ω ⟨hab, hnotfull⟩ ↦ by
    change ¬ lpGrandDecode (R_rv ω) C (seq (R_rv ω)) (2 ^ n) ≠ some (C_rv ω) at hnotfull
    by_contra hnotmiss; change ¬ Z_rv ω ∉ queriedPrefix seq (R_rv ω) (τ (R_rv ω)) at hnotmiss
    rcases (mem_queriedPrefix seq (R_rv ω) (τ (R_rv ω)) (Z_rv ω)).mp (not_not.mp hnotmiss) with
      ⟨q₀, hq₀_lt, hq₀_eq⟩
    rcases (lpGrandDecode_eq_some_iff _ _ _ _ _).mp (not_not.mp hnotfull) with
      ⟨qStar, _, hmem, hmin, heq⟩
    have hq₀_mem : candidateWord (hardDecision (R_rv ω)) (seq (R_rv ω) q₀) ∈ C := by
      rw [hq₀_eq, candidateWord_involutive (hardDecision (R_rv ω)) (C_rv ω)]; exact hC_mem ω
    have hle : qStar ≤ q₀ := by by_contra hgt; exact hmin q₀ (lt_of_not_ge hgt) hq₀_mem
    exact hab ((lpGrandDecode_eq_some_iff _ _ _ _ _).mpr
      ⟨qStar, lt_of_le_of_lt hle hq₀_lt, hmem, hmin, heq⟩)
  have hbound1 : 0 ≤ errAb - errFull ∧ errAb - errFull ≤ P.real E_miss := by
    rw [(measureReal_sdiff hsub
      (measurable_lpGrandDecode_ne hC_m hR_m C hseq_m measurable_const)).symm]
    exact ⟨measureReal_nonneg, measureReal_mono hdiff_sub⟩
  have hmiss_eq_int : P.real E_miss =
      ∫ r, codebookCondTail P Z_rv R_rv seq r (τ r) ∂(P.map R_rv) := by
    let S : Set (EuclideanSpace ℝ (Fin n) × (Fin n → ZMod 2)) :=
      {p | p.2 ∉ queriedPrefix seq p.1 (τ p.1)}
    have hmeas_S : P E_miss =
        ∫⁻ r, condDistrib Z_rv R_rv P r (Prod.mk r ⁻¹' S) ∂(P.map R_rv) := by
      change P ((fun ω ↦ (R_rv ω, Z_rv ω)) ⁻¹' S) = _
      rw [← Measure.map_apply (hR_m.prodMk hZ_m) hS_m,
        ← compProd_map_condDistrib hR_m.aemeasurable hZ_m.aemeasurable,
        Measure.compProd_apply hS_m]
    rw [Measure.real, hmeas_S, ← integral_toReal
      (Kernel.measurable_kernel_prodMk_left hS_m).aemeasurable
      (Filter.Eventually.of_forall fun _ ↦ measure_lt_top _ _)]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun r ↦ ?_)
    dsimp only; rw [codebookCondTail_def]; congr 2
  have hbound2 :
      errAb ≤ errFull + ∫ r, codebookCondTail P Z_rv R_rv seq r (τ r) ∂(P.map R_rv) := by
    linarith [hbound1.2, hmiss_eq_int]
  refine ⟨hbound1, hbound2, fun Q hmatched ↦ ?_⟩
  have hae_tail : ∀ᵐ r ∂(P.map R_rv),
      codebookCondTail P Z_rv R_rv seq r (τ r) = fullSpaceTail Q seq r (τ r) := by
    filter_upwards [hmatched] with r hr
    rw [codebookCondTail_def, fullSpaceTail_eq_sum_compl,
      ← Finset.coe_compl, measure_finset_toReal]
    exact Finset.sum_congr rfl fun z _ ↦ hr z
  have hbound3 : errAb ≤ errFull + ∫ r, fullSpaceTail Q seq r (τ r) ∂(P.map R_rv) := by
    linarith [hbound2, MeasureTheory.integral_congr_ae hae_tail]
  refine ⟨hae_tail, hbound3, fun ε hε ↦ ?_⟩
  have _ : IsProbabilityMeasure (P.map R_rv) :=
    (Measure.isProbabilityMeasure_map_iff hR_m.aemeasurable).mpr inferInstance
  have hint_tail : Integrable (fun r ↦ fullSpaceTail Q seq r (τ r)) (P.map R_rv) :=
    Integrable.of_bound ((ENNReal.measurable_toReal.comp
      (Kernel.measurable_kernel_prodMk_left hS_m)).aestronglyMeasurable.congr hae_tail) 1
      (Filter.Eventually.of_forall fun r ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (fullSpaceTail_nonneg Q seq r (τ r))]
        exact fullSpaceTail_le_one Q seq r (τ r))
  linarith [hbound3, (show (∫ _r, ε ∂(P.map R_rv)) = ε by simp) ▸
    integral_mono_ae hint_tail (integrable_const ε) hε]

/-- Instantiation of `abandonment_tail_loss` on `channelJointMeasure Finset.univ cov`. -/
theorem abandonment_tail_loss_channel {n : ℕ} {cov : Matrix (Fin n) (Fin n) ℝ} (hcov : cov.PosDef)
    {seq : EuclideanSpace ℝ (Fin n) → Fin (2 ^ n) → (Fin n → ZMod 2)}
    (hseq_m : Measurable seq)
    {τ : EuclideanSpace ℝ (Fin n) → ℕ} (hτ_le : ∀ r, τ r ≤ 2 ^ n) (hτ_m : Measurable τ)
    {ε : ℝ} (hε : ∀ᵐ r ∂((channelJointMeasure Finset.univ cov).map Prod.snd),
      fullSpaceTail cov⁻¹ seq r (τ r) ≤ ε) :
    let P := channelJointMeasure (Finset.univ : Finset (Fin n → ZMod 2)) cov
    let errFull : ℝ := P.real {p | lpGrandDecode p.2 Finset.univ (seq p.2) (2 ^ n) ≠ some p.1}
    let errAb : ℝ := P.real {p | lpGrandDecode p.2 Finset.univ (seq p.2) (τ p.2) ≠ some p.1}
    errAb ≤ errFull + ∫ r, fullSpaceTail cov⁻¹ seq r (τ r) ∂(P.map Prod.snd) ∧
      errAb ≤ errFull + ε := by
  let P0 := channelJointMeasure (Finset.univ : Finset (Fin n → ZMod 2)) cov
  have _ : IsProbabilityMeasure P0 :=
    isProbabilityMeasure_channelJointMeasure Finset.univ_nonempty cov
  obtain ⟨_, _, hpart3⟩ := abandonment_tail_loss P0 measurable_fst measurable_snd
    Finset.univ (fun _ ↦ Finset.mem_univ _) hseq_m hτ_le hτ_m
  obtain ⟨_, h3, h4⟩ := hpart3 cov⁻¹ (condDistrib_auxNoiseEffect_ae_eq hcov seq).2.1
  exact ⟨h3, h4 ε hε⟩

private theorem quadMetric_one_fin1 (r : EuclideanSpace ℝ (Fin 1)) :
    quadMetric (1 : Matrix (Fin 1) (Fin 1) ℝ) r (fun _ ↦ 1) = 2 * |r 0| := by
  rw [quadMetric_def, Fin.sum_univ_one, Fin.sum_univ_one, Finset.sum_eq_zero fun j hj ↦ False.elim
    (lt_irrefl 0 (Subsingleton.elim j 0 ▸ (Finset.mem_filter.mp hj).2)),
    add_zero, bitToReal_one, mul_one, unaryCoeff_def, Matrix.one_mulVec]
  change 2 * hardDecisionRef r 0 * residualRef r 0 +
    2 * (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 = 2 * |r 0|
  rw [residualRef_apply, Matrix.one_apply_eq]
  have hsr := hardDecisionRef_mul_self r 0
  have hs2 : hardDecisionRef r 0 * hardDecisionRef r 0 = 1 := by rw [← sq, hardDecisionRef_sq]
  linear_combination 2 * hsr - 2 * hs2

/-- Counterexample for Remark (`rem:abandonment_bound_scope`): when `C` is a proper subset of
`{0,1}^n` (`n = 1`, `C = {0}`, `cov = 1`), `errAb > errFull + E[T_{τ(R)}(R)]` strictly occurs. -/
theorem abandonment_bound_scope_counterexample :
    ∃ (cov : Matrix (Fin 1) (Fin 1) ℝ) (C : Finset (Fin 1 → ZMod 2))
      (seq : EuclideanSpace ℝ (Fin 1) → Fin (2 ^ 1) → (Fin 1 → ZMod 2))
      (τ : EuclideanSpace ℝ (Fin 1) → ℕ), cov.PosDef ∧ C.Nonempty ∧
      (∀ r, IsMetricOrderedEnumeration (quadMetric cov⁻¹ r) (seq r)) ∧
      Measurable seq ∧ (∀ r, τ r ≤ 2 ^ 1) ∧ Measurable τ ∧
      let P := channelJointMeasure C cov
      let errFull : ℝ := P.real {p | lpGrandDecode p.2 C (seq p.2) (2 ^ 1) ≠ some p.1}
      let errAb : ℝ := P.real {p | lpGrandDecode p.2 C (seq p.2) (τ p.2) ≠ some p.1}
      errFull + ∫ r, fullSpaceTail cov⁻¹ seq r (τ r) ∂(P.map Prod.snd) < errAb := by
  let cov : Matrix (Fin 1) (Fin 1) ℝ := 1
  let C : Finset (Fin 1 → ZMod 2) := {0}
  let seq : EuclideanSpace ℝ (Fin 1) → Fin 2 → (Fin 1 → ZMod 2) :=
    fun _ q ↦ if q = 0 then 0 else (fun _ ↦ 1)
  let τ : EuclideanSpace ℝ (Fin 1) → ℕ := fun r ↦ if r 0 < 0 then 1 else 2
  have hcov : cov.PosDef := Matrix.PosDef.one
  have hC : C.Nonempty := Finset.singleton_nonempty 0
  have hcovinv : cov⁻¹ = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by simp [cov]
  have hseq_ord : ∀ r, IsMetricOrderedEnumeration (quadMetric cov⁻¹ r) (seq r) := fun r ↦ by
    rw [isMetricOrderedEnumeration_iff]
    refine ⟨(Fintype.bijective_iff_injective_and_card (seq r)).mpr ⟨?_, by decide⟩, ?_⟩
    · intro q₁ q₂ h; have h0 := congrFun h 0; fin_cases q₁ <;> fin_cases q₂ <;> simp [seq] at h0 ⊢
    · intro q₁ q₂ hq; change quadMetric cov⁻¹ r (seq r q₁) ≤ quadMetric cov⁻¹ r (seq r q₂)
      fin_cases q₁ <;> fin_cases q₂
      · exact le_rfl
      · change quadMetric cov⁻¹ r 0 ≤ quadMetric cov⁻¹ r (fun _ ↦ 1)
        rw [quadMetric_zero, hcovinv, quadMetric_one_fin1]
        exact mul_nonneg (by norm_num) (abs_nonneg _)
      · exact False.elim (not_le_of_gt (by decide : (0 : Fin 2) < 1) hq)
      · exact le_rfl
  have hτ_le : ∀ r, τ r ≤ 2 ^ 1 := fun r ↦ by dsimp only [τ]; split_ifs <;> omega
  have hneg_m : MeasurableSet ({r : EuclideanSpace ℝ (Fin 1) | r 0 < 0}) :=
    measurableSet_lt (EuclideanSpace.proj 0).continuous.measurable measurable_const
  have hτ_m : Measurable τ := Measurable.ite hneg_m measurable_const measurable_const
  refine ⟨cov, C, seq, τ, hcov, hC, hseq_ord, measurable_const, hτ_le, hτ_m, ?_⟩
  let P0 := channelJointMeasure C cov
  let negSet : Set (EuclideanSpace ℝ (Fin 1)) := {r | r 0 < 0}
  have _ : IsProbabilityMeasure P0 := isProbabilityMeasure_channelJointMeasure hC cov
  have herrFull0 : P0.real {p | lpGrandDecode p.2 C (seq p.2) (2 ^ 1) ≠ some p.1} = 0 := by
    rw [Measure.real, show P0 {p | lpGrandDecode p.2 C (seq p.2) (2 ^ 1) ≠ some p.1} = 0 from ?_,
      ENNReal.toReal_zero]
    dsimp only [P0, C]; rw [channelJointMeasure_def]
    simp only [Finset.card_singleton, Nat.cast_one, inv_one, one_smul, Finset.sum_singleton]
    refine measure_mono_null (t := ({0} : Set (Fin 1 → ZMod 2))ᶜ ×ˢ Set.univ) ?_ ?_
    · rintro ⟨c, r⟩ hne; refine ⟨fun hc0 ↦ hne ?_, trivial⟩; subst hc0
      rw [lpGrandDecode_of_budget_ge r {0} hC (seq r) (hseq_ord r).bijective le_rfl,
        Finset.mem_singleton.mp
          (candidateWord_firstHitQueryIndex_mem r {0} hC (seq r) (hseq_ord r).bijective)]
    · rw [Measure.prod_prod]
      simp [Measure.dirac_apply' (0 : Fin 1 → ZMod 2) (MeasurableSet.singleton 0).compl]
  have htail_val : ∀ r : EuclideanSpace ℝ (Fin 1), fullSpaceTail cov⁻¹ seq r (τ r) =
      if r 0 < 0 then 1 / (1 + Real.exp (2 * |r 0|)) else 0 := fun r ↦ by
    by_cases hr : r 0 < 0
    · simp only [τ, hr, ↓reduceIte]
      have hpre : queriedPrefix seq r 1 = {0} := by
        ext z; simp only [mem_queriedPrefix, Finset.mem_singleton]
        refine ⟨fun ⟨q, hq, h⟩ ↦ ?_, fun h ↦ ⟨0, by decide, by simp [seq, h]⟩⟩
        fin_cases q; exacts [h.symm, by simp at hq]
      have huniv : (Finset.univ : Finset (Fin 1 → ZMod 2)) = {0, fun _ ↦ 1} := by
        ext z; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        have := ZMod.val_lt (z 0)
        rcases (by omega : (z 0).val = 0 ∨ (z 0).val = 1) with h0 | h1
        · left; ext i; rw [Subsingleton.elim i 0]; exact ZMod.val_injective 2 h0
        · right; ext i; rw [Subsingleton.elim i 0]; exact ZMod.val_injective 2 h1
      rw [fullSpaceTail_def, queriedCumulativeMass_def, hpre, Finset.sum_singleton,
        Finset.softmax_apply, quadMetric_zero, neg_zero, Real.exp_zero, huniv,
        Finset.sum_pair (fun h ↦ zero_ne_one (congrFun h 0)), quadMetric_zero, neg_zero,
        Real.exp_zero, hcovinv, quadMetric_one_fin1, Real.exp_neg]
      have hexp : 0 < Real.exp (2 * |r 0|) := Real.exp_pos _; field_simp [hexp.ne']; ring
    · simp only [τ, hr, ↓reduceIte]
      exact fullSpaceTail_of_ge cov⁻¹ (hseq_ord r).bijective.surjective le_rfl
  have hP_snd : P0.map Prod.snd = multivariateGaussian (bpskMod 0) cov := by
    ext s hs; dsimp only [P0, C]
    rw [Measure.map_apply measurable_snd hs, channelJointMeasure_def]
    simp only [Finset.card_singleton, Nat.cast_one, inv_one, one_smul, Finset.sum_singleton]
    rw [show Prod.snd ⁻¹' s = (Set.univ : Set (Fin 1 → ZMod 2)) ×ˢ s by ext ⟨a, b⟩; simp,
      Measure.prod_prod, measure_univ, one_mul]
  have hneg_pos : 0 < (P0.map Prod.snd).real negSet := by
    rw [hP_snd, Measure.real, multivariateGaussian_eq_withDensity hcov (bpskMod 0),
      withDensity_apply _ hneg_m]
    let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (-1 : ℝ))
    have hball_sub : Metric.ball x₀ (1 / 2) ⊆ negSet := fun r hr ↦ by
      rw [Metric.mem_ball, dist_eq_norm] at hr
      have hsq : ‖r - x₀‖ ^ 2 = (r 0 + 1) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
        change (r 0 - (-1)) ^ 2 = (r 0 + 1) ^ 2; ring
      change r 0 < 0; nlinarith [norm_nonneg (r - x₀)]
    have hvol_pos : (0 : ℝ≥0∞) < volume negSet :=
      lt_of_lt_of_le (Metric.measure_ball_pos volume x₀ (by norm_num)) (measure_mono hball_sub)
    have hlint_pos : 0 < ∫⁻ r in negSet, multivariateGaussianPDF (bpskMod 0) cov r := by
      rw [lintegral_pos_iff_support (measurable_multivariateGaussianPDF _ _),
        show Function.support (multivariateGaussianPDF (bpskMod 0) cov) = Set.univ from Set.ext
          fun r ↦ by simp only [Function.mem_support, Set.mem_univ, iff_true,
            congrFun (multivariateGaussianPDF_def (bpskMod 0) cov) r]
                     exact (ENNReal.ofReal_pos.mpr
                       (multivariateGaussianPDFReal_pos hcov.det_pos _ r)).ne',
        Measure.restrict_apply_univ]; exact hvol_pos
    exact ENNReal.toReal_pos hlint_pos.ne' (by
      rw [← withDensity_apply _ hneg_m, ← multivariateGaussian_eq_withDensity hcov (bpskMod 0)]
      exact (measure_lt_top _ _).ne)
  have herrAb_eq : P0.real {p | lpGrandDecode p.2 C (seq p.2) (τ p.2) ≠ some p.1} =
      (P0.map Prod.snd).real negSet := by
    rw [Measure.real, Measure.real]; congr 1; dsimp only [P0, C]
    rw [Measure.map_apply measurable_snd hneg_m, channelJointMeasure_def]
    simp only [Finset.card_singleton, Nat.cast_one, inv_one, one_smul, Finset.sum_singleton]
    rw [Measure.prod_apply (measurable_lpGrandDecode_ne (C_rv := Prod.fst) measurable_fst
      (R_rv := Prod.snd) measurable_snd {0} (seq := seq) measurable_const hτ_m),
      Measure.prod_apply (measurable_snd hneg_m), lintegral_dirac, lintegral_dirac]
    congr 1; ext r; simp only [Set.mem_preimage, Set.mem_ofPred]
    by_cases hr : r 0 < 0
    · have hhd : hardDecision r = fun _ ↦ 1 := by
        ext i; rw [Subsingleton.elim i 0, hardDecision_apply]
        exact ite_eq_right_iff.mpr fun h ↦ False.elim (not_le_of_gt hr h)
      have hnone : lpGrandDecode r {0} (seq r) (τ r) = none := by
        rw [lpGrandDecode_eq_none_iff]; intro q hq
        rw [show q = 0 by fin_cases q <;> simp_all [τ]]
        simp only [seq, ↓reduceIte, candidateWord_zero, hhd, Finset.mem_singleton]
        exact fun h10 ↦ one_ne_zero (congrFun h10 0)
      exact ⟨fun _ ↦ hr, fun _ h ↦ nomatch hnone.symm.trans h⟩
    · simp only [τ, hr, ↓reduceIte]
      rw [lpGrandDecode_of_budget_ge r {0} hC (seq r) (hseq_ord r).bijective
        (by norm_num : 2 ^ 1 ≤ 2), Finset.mem_singleton.mp
          (candidateWord_firstHitQueryIndex_mem r {0} hC (seq r) (hseq_ord r).bijective)]
      exact ⟨fun h ↦ h rfl, False.elim⟩
  have hint_le_half : (∫ r, fullSpaceTail cov⁻¹ seq r (τ r) ∂(P0.map Prod.snd)) ≤
      (1 / 2 : ℝ) * (P0.map Prod.snd).real negSet := by
    have _ : IsProbabilityMeasure (P0.map Prod.snd) :=
      (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr inferInstance
    have hm : Measurable (fun r ↦ fullSpaceTail cov⁻¹ seq r (τ r)) := by
      rw [funext htail_val]
      exact Measurable.ite hneg_m (measurable_const.div (measurable_const.add
        (Real.measurable_exp.comp (measurable_const.mul
          (continuous_abs.measurable.comp (EuclideanSpace.proj 0).continuous.measurable)))))
        measurable_const
    have hint_lhs : Integrable (fun r ↦ fullSpaceTail cov⁻¹ seq r (τ r)) (P0.map Prod.snd) :=
      Integrable.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun r ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (fullSpaceTail_nonneg cov⁻¹ seq r (τ r))]
        exact fullSpaceTail_le_one cov⁻¹ seq r (τ r))
    calc (∫ r, fullSpaceTail cov⁻¹ seq r (τ r) ∂(P0.map Prod.snd))
        ≤ ∫ r, negSet.indicator (fun _ ↦ (1 / 2 : ℝ)) r ∂(P0.map Prod.snd) :=
          integral_mono hint_lhs ((integrable_const (1 / 2 : ℝ)).indicator hneg_m) fun r ↦ by
            rw [htail_val r]; by_cases hr : r 0 < 0
            · have hmem : r ∈ negSet := hr
              rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hr), Set.indicator_of_mem hmem]
              have h1 : (1 : ℝ) ≤ Real.exp (2 * |r 0|) := Real.one_le_exp (by positivity)
              rw [div_le_div_iff₀ (by linarith) two_pos]; linarith
            · have hnot : r ∉ negSet := hr
              rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hr h), Set.indicator_of_notMem hnot]
      _ = (1 / 2 : ℝ) * (P0.map Prod.snd).real negSet := by
          rw [integral_indicator_const _ hneg_m, smul_eq_mul, mul_comm]
  change P0.real {p | lpGrandDecode p.2 C (seq p.2) (2 ^ 1) ≠ some p.1} +
      ∫ r, fullSpaceTail cov⁻¹ seq r (τ r) ∂(P0.map Prod.snd) <
      P0.real {p | lpGrandDecode p.2 C (seq p.2) (τ p.2) ≠ some p.1}
  rw [herrFull0, zero_add, herrAb_eq]; linarith [hint_le_half, hneg_pos]

end AbandonmentBounds

section FirstHitCalibration

/-- Predicted first-hit error probability `pHat = 1 - P_cor(q | r)`
(`eq:calibration_predictions`). -/
noncomputable def firstHitErrorPred {L : ℕ} (w : Fin L → ℝ) (M : ℕ) (q : Fin L) : ℝ :=
  1 - firstHitTermA w M q / (firstHitTermA w M q + firstHitTermB w M q)
theorem firstHitErrorPred_def {L : ℕ} (w : Fin L → ℝ) (M : ℕ) (q : Fin L) :
    firstHitErrorPred w M q =
      1 - firstHitTermA w M q / (firstHitTermA w M q + firstHitTermB w M q) := by rfl
theorem firstHitErrorPred_mem_Icc {L M : ℕ} {w : Fin L → ℝ} {q : Fin L}
    (hM1 : 1 ≤ M) (hq : (q : ℕ) + M ≤ L) (hw : ∀ t, 0 < w t) :
    firstHitErrorPred w M q ∈ Set.Icc (0 : ℝ) 1 := by
  have hden := firstHitTermA_add_B_pos hM1 hq hw
  have hA : 0 ≤ firstHitTermA w M q := by
    rw [firstHitTermA_def]; exact mul_nonneg (hw q).le (Nat.cast_nonneg _)
  have hB : 0 ≤ firstHitTermB w M q := by
    rw [firstHitTermB_def]
    exact mul_nonneg (queryTailMass_nonneg (fun t ↦ (hw t).le) q) (Nat.cast_nonneg _)
  rw [firstHitErrorPred_def]
  exact ⟨sub_nonneg.mpr ((div_le_one hden).mpr (by linarith)),
    sub_le_self 1 (div_nonneg hA hden.le)⟩

/-- Empirical Brier score `BS = (1 / N) ∑_i (pHat i - e i)^2` (`eq:calibration_brier`). -/
noncomputable def calibrationBrierScore {N : ℕ} (pHat e : Fin N → ℝ) : ℝ :=
  Statistics.brierScore Finset.univ e pHat
theorem calibrationBrierScore_def {N : ℕ} (pHat e : Fin N → ℝ) :
    calibrationBrierScore pHat e = Statistics.brierScore Finset.univ e pHat := by rfl
theorem calibrationBrierScore_eq {N : ℕ} (pHat e : Fin N → ℝ) :
    calibrationBrierScore pHat e = (1 / (N : ℝ)) * ∑ i : Fin N, (pHat i - e i) ^ 2 := by
  rw [calibrationBrierScore_def, Statistics.brierScore_symm, Statistics.brierScore_def,
    Finset.card_fin, one_div, div_eq_inv_mul]
theorem calibrationBrierScore_nonneg {N : ℕ} (pHat e : Fin N → ℝ) :
    0 ≤ calibrationBrierScore pHat e := Statistics.brierScore_nonneg Finset.univ e pHat
theorem calibrationBrierScore_le_one {N : ℕ} {pHat e : Fin N → ℝ}
    (hp : ∀ i, pHat i ∈ Set.Icc (0 : ℝ) 1) (he : ∀ i, e i ∈ Set.Icc (0 : ℝ) 1) :
    calibrationBrierScore pHat e ≤ 1 :=
  Statistics.brierScore_le_one (fun i _ ↦ he i) (fun i _ ↦ hp i)

/-- Single-frame extended-real binary log loss implementing `0 * log 0 = 0` and `- log 0 = +∞`. -/
noncomputable def binaryTermLogLoss (pHat : ℝ) (e : Bool) : ℝ≥0∞ :=
  let prob : ℝ := if e then pHat else 1 - pHat
  if 0 < prob then ENNReal.ofReal (- Real.log prob) else ⊤
theorem binaryTermLogLoss_def (pHat : ℝ) (e : Bool) : binaryTermLogLoss pHat e =
    let prob : ℝ := if e then pHat else 1 - pHat
    if 0 < prob then ENNReal.ofReal (- Real.log prob) else ⊤ := by rfl
@[simp] theorem binaryTermLogLoss_one_true : binaryTermLogLoss 1 true = 0 := by
  simp [binaryTermLogLoss_def]
@[simp] theorem binaryTermLogLoss_zero_false : binaryTermLogLoss 0 false = 0 := by
  simp [binaryTermLogLoss_def]
@[simp] theorem binaryTermLogLoss_zero_true : binaryTermLogLoss 0 true = ⊤ := by
  simp [binaryTermLogLoss_def]
@[simp] theorem binaryTermLogLoss_one_false : binaryTermLogLoss 1 false = ⊤ := by
  simp [binaryTermLogLoss_def]

/-- Empirical extended-real binary log loss across `N` frames (`eq:calibration_logloss`). -/
noncomputable def calibrationLogLoss {N : ℕ} (pHat : Fin N → ℝ) (e : Fin N → Bool) : ℝ≥0∞ :=
  (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N, binaryTermLogLoss (pHat i) (e i)
theorem calibrationLogLoss_def {N : ℕ} (pHat : Fin N → ℝ) (e : Fin N → Bool) :
    calibrationLogLoss pHat e =
      (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N, binaryTermLogLoss (pHat i) (e i) := by rfl

/-- Interior formula for `calibrationLogLoss` on `(0, 1)` (`eq:calibration_logloss`). -/
theorem calibrationLogLoss_eq_ofReal {N : ℕ} (hN : 0 < N) {pHat : Fin N → ℝ}
    (hp : ∀ i, pHat i ∈ Set.Ioo (0 : ℝ) 1) (e : Fin N → Bool) :
    calibrationLogLoss pHat e = ENNReal.ofReal (- (1 / (N : ℝ)) * ∑ i : Fin N,
      ((if e i then (1 : ℝ) else 0) * Real.log (pHat i) +
        (1 - (if e i then (1 : ℝ) else 0)) * Real.log (1 - pHat i))) := by
  rw [calibrationLogLoss_def]
  simp_rw [show ∀ i : Fin N, binaryTermLogLoss (pHat i) (e i) =
      ENNReal.ofReal (- ((if e i then (1 : ℝ) else 0) * Real.log (pHat i) +
        (1 - (if e i then (1 : ℝ) else 0)) * Real.log (1 - pHat i))) from fun i ↦ by
    rw [binaryTermLogLoss_def]; cases e i <;> simp [(hp i).1, sub_pos.mpr (hp i).2]]
  have hnonneg : ∀ i : Fin N, 0 ≤ - ((if e i then (1 : ℝ) else 0) * Real.log (pHat i) +
      (1 - (if e i then (1 : ℝ) else 0)) * Real.log (1 - pHat i)) := fun i ↦ by
    have h0 := (hp i).1; have h1 := (hp i).2
    cases e i <;> simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, sub_zero, one_mul,
      zero_add, sub_self, add_zero, neg_nonneg]
    exacts [Real.log_nonpos (by linarith) (by linarith), Real.log_nonpos h0.le h1.le]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hnonneg i), ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr hN),
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg N))]
  congr 1; rw [Finset.sum_neg_distrib]; ring

/-- Mean predicted error probability in bin `bin` (`eq:calibration_bin_means`). -/
noncomputable def binMeanPred {N : ℕ} (bin : Finset (Fin N)) (pHat : Fin N → ℝ) : ℝ :=
  (1 / (bin.card : ℝ)) * ∑ i ∈ bin, pHat i
theorem binMeanPred_def {N : ℕ} (bin : Finset (Fin N)) (pHat : Fin N → ℝ) :
    binMeanPred bin pHat = (1 / (bin.card : ℝ)) * ∑ i ∈ bin, pHat i := by rfl

/-- Empirical error rate in bin `bin` (`eq:calibration_bin_means`). -/
noncomputable def binMeanErr {N : ℕ} (bin : Finset (Fin N)) (e : Fin N → ℝ) : ℝ :=
  (1 / (bin.card : ℝ)) * ∑ i ∈ bin, e i
theorem binMeanErr_def {N : ℕ} (bin : Finset (Fin N)) (e : Fin N → ℝ) :
    binMeanErr bin e = (1 / (bin.card : ℝ)) * ∑ i ∈ bin, e i := by rfl

/-- Expected calibration error `ECE = ∑_{b : |I_b| > 0} (|I_b| / N) * |ē_b - p̄_b|`
(`eq:calibration_ece`). -/
noncomputable def expectedCalibrationError {N B : ℕ} (bins : Fin B → Finset (Fin N))
    (pHat e : Fin N → ℝ) : ℝ :=
  ∑ b ∈ Finset.univ.filter (fun b : Fin B ↦ (bins b).Nonempty),
    ((bins b).card : ℝ) / (N : ℝ) * |binMeanErr (bins b) e - binMeanPred (bins b) pHat|
theorem expectedCalibrationError_def {N B : ℕ} (bins : Fin B → Finset (Fin N))
    (pHat e : Fin N → ℝ) :
    expectedCalibrationError bins pHat e =
      ∑ b ∈ Finset.univ.filter (fun b : Fin B ↦ (bins b).Nonempty),
        ((bins b).card : ℝ) / (N : ℝ) *
          |binMeanErr (bins b) e - binMeanPred (bins b) pHat| := by
  rfl
theorem expectedCalibrationError_nonneg {N B : ℕ} (bins : Fin B → Finset (Fin N))
    (pHat e : Fin N → ℝ) : 0 ≤ expectedCalibrationError bins pHat e := by
  rw [expectedCalibrationError_def]
  exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity) (abs_nonneg _)
theorem expectedCalibrationError_le_one {N B : ℕ} (bins : Fin B → Finset (Fin N))
    {pHat e : Fin N → ℝ} (hp : ∀ i, pHat i ∈ Set.Icc (0 : ℝ) 1)
    (he : ∀ i, e i ∈ Set.Icc (0 : ℝ) 1) (hpart : ∑ b : Fin B, (bins b).card ≤ N) :
    expectedCalibrationError bins pHat e ≤ 1 := by
  rw [expectedCalibrationError_def]
  have hmean : ∀ (s : Finset (Fin N)) (f : Fin N → ℝ), s.Nonempty →
      (∀ i, f i ∈ Set.Icc (0 : ℝ) 1) →
      (1 / (s.card : ℝ)) * ∑ i ∈ s, f i ∈ Set.Icc (0 : ℝ) 1 := fun s f hs hf ↦ by
    have hc : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
    exact ⟨mul_nonneg (one_div_nonneg.mpr hc.le) (Finset.sum_nonneg fun i _ ↦ (hf i).1),
      by rw [one_div, inv_mul_le_iff₀ hc, mul_one]
         exact (Finset.sum_le_sum fun i _ ↦ (hf i).2).trans (by simp)⟩
  calc (∑ b ∈ Finset.univ.filter (fun b : Fin B ↦ (bins b).Nonempty),
        ((bins b).card : ℝ) / (N : ℝ) * |binMeanErr (bins b) e - binMeanPred (bins b) pHat|)
      ≤ ∑ b ∈ Finset.univ.filter (fun b : Fin B ↦ (bins b).Nonempty),
          ((bins b).card : ℝ) / (N : ℝ) * 1 := Finset.sum_le_sum fun b hb ↦ by
        have hb' := (Finset.mem_filter.mp hb).2
        have he' := hmean (bins b) e hb' he; have hp' := hmean (bins b) pHat hb' hp
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [binMeanErr_def, binMeanPred_def, abs_le]
        constructor <;> linarith [he'.1, he'.2, hp'.1, hp'.2]
    _ ≤ ∑ b : Fin B, ((bins b).card : ℝ) / (N : ℝ) := by
        simp_rw [mul_one]; exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by positivity
    _ = ((∑ b : Fin B, (bins b).card : ℕ) : ℝ) / (N : ℝ) := by rw [← Finset.sum_div, Nat.cast_sum]
    _ ≤ 1 := (Nat.eq_zero_or_pos N).elim (fun h ↦ by simp [h]) fun hN ↦ by
        rw [div_le_one (Nat.cast_pos.mpr hN)]; exact_mod_cast hpart

/-- Perfect calibration characterization (`eq:calibration_ece`). -/
theorem expectedCalibrationError_eq_zero_iff {N B : ℕ} (hN : 0 < N)
    (bins : Fin B → Finset (Fin N)) (pHat e : Fin N → ℝ) :
    expectedCalibrationError bins pHat e = 0 ↔
      ∀ b : Fin B, (bins b).Nonempty → binMeanErr (bins b) e = binMeanPred (bins b) pHat := by
  rw [expectedCalibrationError_def,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ mul_nonneg (by positivity) (abs_nonneg _))]
  refine ⟨fun h b hb ↦ ?_, fun h b hb ↦ by
    rw [h b (Finset.mem_filter.mp hb).2, sub_self, abs_zero, mul_zero]⟩
  have hpos : (0 : ℝ) < ((bins b).card : ℝ) / (N : ℝ) :=
    div_pos (Nat.cast_pos.mpr hb.card_pos) (Nat.cast_pos.mpr hN)
  have hb_mem : b ∈ Finset.univ.filter (fun b : Fin B ↦ (bins b).Nonempty) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩
  exact sub_eq_zero.mp (abs_eq_zero.mp ((mul_eq_zero.mp (h b hb_mem)).resolve_left hpos.ne'))

end FirstHitCalibration

end Papers.arxiv_2607_28363
