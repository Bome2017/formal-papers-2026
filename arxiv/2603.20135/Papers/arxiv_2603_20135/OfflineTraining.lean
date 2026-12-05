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

public import PaperLib.Statistics.Sequential.InformationBound
public import Papers.arxiv_2603_20135.VCSymmetrization

import PaperLib.InformationTheory.KullbackLeibler.BinaryJeffreys
import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
import PaperLib.Statistics.CoinBetting.BinaryInverse
import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# Offline Training Sample Complexity: VC Empirical Attainability and Necessary Lower Bound

High-probability separability of empirical margin-maximizing classifiers (`IsERMClassifier`) for
countably approximated (`IsCountablyApproximatedClass`) and countable measurable classifier families
under bounded-VC indicator preimage families (both the implicit growth-function sample condition and
the closed-form sample bound via `VCSymmetrization`), together with the permutation-invariant
information-theoretic training sample-size lower bound in terms of pairwise symmetrized
Kullback–Leibler (Jeffreys) divergence from Section 3.2.1 and Appendices D and E of Chia-Yu Hsu and
Shubhanshu Shekhar, *Classifier-Based Nonparametric Sequential Hypothesis Testing*
(`arXiv:2603.20135v1`), formalized under standard Lean axioms.

## Main declarations

* Offline ERM separability under implicit and explicit VC sample-size bounds:
  `Papers.arxiv_2603_20135.isSeparableClassifier_of_isERMClassifier_of_uniform_approx`,
  `Papers.arxiv_2603_20135.erm_separable_of_vc_sample_bound`,
  `Papers.arxiv_2603_20135.erm_separable_of_vc_sample_bound_of_countable`,
  `Papers.arxiv_2603_20135.erm_selector_separable_of_vc_sample_bound`,
  `Papers.arxiv_2603_20135.vc_sample_bound_of_explicit_bound`,
  `Papers.arxiv_2603_20135.erm_separable_of_explicit_vc_sample_bound`,
  `Papers.arxiv_2603_20135.erm_separable_of_explicit_vc_sample_bound_of_countable`,
  `Papers.arxiv_2603_20135.erm_selector_separable_of_explicit_vc_sample_bound`.
* Necessary training sample-size lower bound under permutation-invariant validity:
  `Papers.arxiv_2603_20135.exists_perm_pair_offlineOnlineMeasure_klDiv_eq`,
  `Papers.arxiv_2603_20135.sample_size_mul_symmKL_ge_binaryKLDiv`,
  `Papers.arxiv_2603_20135.training_sample_size_ge_binaryKLDiv_div_min_jeffreys`,
  `IsClassifierSeqTest.training_sample_size_ge_binaryKLDiv_div_min_jeffreys`,
  `Papers.arxiv_2603_20135.tendsto_binaryKLDiv_one_sub_zero_nhdsWithin`,
  `Papers.arxiv_2603_20135.tendsto_binaryKLDiv_div_min_jeffreys_nhdsWithin`.

## Source correspondence

* Section 3.2.1, Proposition 3.9 and Appendix D, Proposition D.1:
  `isSeparableClassifier_of_isERMClassifier_of_uniform_approx`,
  `erm_separable_of_vc_sample_bound`, `erm_separable_of_vc_sample_bound_of_countable`,
  `erm_selector_separable_of_vc_sample_bound`, `vc_sample_bound_of_explicit_bound`,
  `erm_separable_of_explicit_vc_sample_bound`,
  `erm_separable_of_explicit_vc_sample_bound_of_countable`,
  `erm_selector_separable_of_explicit_vc_sample_bound`.
* Section 3.2.1, Proposition 3.10 and Appendix E: `exists_perm_pair_offlineOnlineMeasure_klDiv_eq`,
  `sample_size_mul_symmKL_ge_binaryKLDiv`,
  `training_sample_size_ge_binaryKLDiv_div_min_jeffreys`,
  `IsClassifierSeqTest.training_sample_size_ge_binaryKLDiv_div_min_jeffreys`,
  `tendsto_binaryKLDiv_one_sub_zero_nhdsWithin`,
  `tendsto_binaryKLDiv_div_min_jeffreys_nhdsWithin`.

## Formalization Notes

* In Appendix D, Proposition D.1 (`\label{proof:assumption}`, `arXiv:2603.20135v1`), uniform VC
  concentration over arbitrary uncountable measurable families $\mathcal{G}$ requires a
  pointwise-measurability (`IsCountablyApproximatedClass 𝒢`) regularity condition; see
  `README.md#formalization-notes`
  and `Papers/arxiv_2603_20135/ErrataAndWitnesses.lean` for an uncountable VC-1 counterexample.
* In Section 3.2.1, Proposition 3.10 and Appendix E
  (`arXiv:2603.20135v1`), when $N$ is finite and $D_{\mathrm{KL}}(P_m \Vert P_\theta)$,
  $D_{\mathrm{KL}}(P_\theta \Vert P_m) < \infty$, exact power-one validity ($\beta = 0$) across all
  label permutations is impossible at finite $N$ because it contradicts level $\alpha < 1$ by
  mutual absolute continuity of the swapped offline-online product laws
  (`not_exists_perm_levelAlphaPowerOne_of_klDiv_ne_top`). The sharp non-vacuous finite-sample lower
  bound holds for level-$\alpha$, power-$(1 - \beta)$ tests ($0 < \alpha$, $0 < \beta$,
  $\alpha + \beta < 1$) via `training_sample_size_ge_binaryKLDiv_div_min_jeffreys` and
  `IsClassifierSeqTest.training_sample_size_ge_binaryKLDiv_div_min_jeffreys`, and Proposition 3.10's
  formula $\log(1 / \alpha) / \min_{m \neq \theta} \mathrm{J}(P_m, P_\theta)$ (matching both
  line 331's unhalved $\mathrm{J}$ and lines 1206, 1214's halved $2 \mathrm{J}$) is recovered in
  the $\beta \to 0^+$ limit (`tendsto_binaryKLDiv_one_sub_zero_nhdsWithin` and
  `tendsto_binaryKLDiv_div_min_jeffreys_nhdsWithin`).
-/

@[expose] public section

namespace Papers.arxiv_2603_20135

open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

/-! ### 1. Empirical Attainability of Separable Classifiers via ERM -/

section EmpiricalAttainability

/-- Deterministic margin-preservation transfer: when every empirical confusion probability over
`g ∈ 𝒢` lies within `minSeparabilityGap P gstar / 8` of its population counterpart for a separable
`gstar ∈ 𝒢`, every empirical margin maximizer `ghat` (`IsERMClassifier 𝒢 T ghat`) is separable. -/
theorem isSeparableClassifier_of_isERMClassifier_of_uniform_approx {𝒳 : Type*} [MeasurableSpace 𝒳]
    {L N : ℕ} (hL : 1 ≤ L) {𝒢 : Set (𝒳 → Fin (L + 1))} {P : Fin (L + 1) → Measure 𝒳}
    {gstar : 𝒳 → Fin (L + 1)} (hgstar_mem : gstar ∈ 𝒢) (hgstar_sep : IsSeparableClassifier P gstar)
    {T : Fin (L + 1) → Fin N → 𝒳}
    (happrox : ∀ θ m : Fin (L + 1), ∀ g ∈ 𝒢,
      |empiricalConfusionProb T g θ m - confusionProb P g θ m| ≤ minSeparabilityGap P gstar / 8)
    {ghat : 𝒳 → Fin (L + 1)} (hghat : IsERMClassifier 𝒢 T ghat) :
    IsSeparableClassifier P ghat := by
  let γ : ℝ := minSeparabilityGap P gstar / 8
  have hΔ_pos : 0 < minSeparabilityGap P gstar :=
    (isSeparableClassifier_iff_minSeparabilityGap_pos hL P gstar).mp hgstar_sep
  have hγ_pos : 0 < γ := by dsimp [γ]; linarith
  have hgstar_emp : 2 * γ < empiricalSeparabilityGap T gstar := by
    rw [lt_empiricalSeparabilityGap_iff hL]
    intro θ m hm
    have hgap := minSeparabilityGap_le_confusionPairGap P gstar hm
    rw [confusionPairGap_def] at hgap
    have h1 := abs_le.mp (happrox θ θ gstar hgstar_mem)
    have h2 := abs_le.mp (happrox θ m gstar hgstar_mem)
    dsimp [γ] at h1 h2 ⊢
    linarith
  obtain ⟨hghat_mem, hghat_opt⟩ := isERMClassifier_iff.mp hghat
  have hghat_emp : 2 * γ < empiricalSeparabilityGap T ghat :=
    hgstar_emp.trans_le (hghat_opt gstar hgstar_mem)
  rw [isSeparableClassifier_iff]
  intro θ m hm
  have hsub := empiricalSeparabilityGap_le_sub T ghat hm
  have h1 := abs_le.mp (happrox θ θ ghat hghat_mem)
  have h2 := abs_le.mp (happrox θ m ghat hghat_mem)
  dsimp [γ] at hghat_emp
  linarith [h1.1, h1.2, h2.1, h2.2]

/-- **Empirical attainability of separable classifiers (implicit VC sample condition)**: for any
countably approximated measurable classifier family `𝒢`, if `P ∈ distinguishableSet 𝒢` with
separable `gstar ∈ 𝒢`, `γ = minSeparabilityGap P gstar / 8`, each binary preimage family
`labelPreimageFamily 𝒢 m` has VC dimension at most `d ≥ 1`, and
`N ≥ max d ((8 / γ^2) * log (((L + 1)^2 * 4 * (2 * e * N / d)^d) / δ))`, then with `offlineMeasure`
probability at least `1 - δ`, every ERM solution `ghat` is a separable classifier for `P`. -/
theorem erm_separable_of_vc_sample_bound {𝒳 : Type*} [MeasurableSpace 𝒳] {L N d : ℕ}
    (hL : 1 ≤ L) (hd : 1 ≤ d) {𝒢 : Set (𝒳 → Fin (L + 1))}
    (h𝒢_approx : IsCountablyApproximatedClass 𝒢) (h𝒢_meas : ∀ g ∈ 𝒢, Measurable g)
    (hvc : ∀ m : Fin (L + 1), HasVCDimLe (labelPreimageFamily 𝒢 m) d)
    {P : Fin (L + 1) → Measure 𝒳} (hP : P ∈ distinguishableSet 𝒢)
    {gstar : 𝒳 → Fin (L + 1)} (hgstar_mem : gstar ∈ 𝒢) (hgstar_sep : IsSeparableClassifier P gstar)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1)
    (hN_bound : max (d : ℝ) ((8 / (minSeparabilityGap P gstar / 8) ^ 2) *
      Real.log ((((L : ℝ) + 1) ^ 2 * 4 * (2 * Real.exp 1 * (N : ℝ) / (d : ℝ)) ^ d) / δ)) ≤
      (N : ℝ)) :
    1 - δ ≤ (offlineMeasure P N).real
      {T : Fin (L + 1) → Fin N → 𝒳 |
        ∀ ghat : 𝒳 → Fin (L + 1), IsERMClassifier 𝒢 T ghat → IsSeparableClassifier P ghat} := by
  classical
  have hprob : ∀ θ, IsProbabilityMeasure (P θ) := (mem_distinguishableSet_iff.mp hP).1
  have hdN : d ≤ N := Nat.cast_le.mp ((le_max_left _ _).trans hN_bound)
  have hN1 : 1 ≤ N := hd.trans hdN
  have hd2N : d ≤ 2 * N := by omega
  let γ : ℝ := minSeparabilityGap P gstar / 8
  have hΔ_pos : 0 < minSeparabilityGap P gstar :=
    (isSeparableClassifier_iff_minSeparabilityGap_pos hL P gstar).mp hgstar_sep
  have hγ_pos : 0 < γ := by dsimp [γ]; linarith
  have hlog_bound : (8 / γ ^ 2) * Real.log
      ((((L : ℝ) + 1) ^ 2 * 4 * (2 * Real.exp 1 * (N : ℝ) / (d : ℝ)) ^ d) / δ) ≤ (N : ℝ) :=
    (le_max_right _ _).trans hN_bound
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hL1_pos : (0 : ℝ) < (L : ℝ) + 1 := by positivity
  let Bpow : ℝ := (2 * Real.exp 1 * (N : ℝ) / (d : ℝ)) ^ d
  have hBpow_pos : 0 < Bpow := pow_pos (by positivity) d
  let M : ℝ := (((L : ℝ) + 1) ^ 2 * 4 * Bpow) / δ
  have hM_pos : 0 < M := div_pos (by positivity) hδ.1
  have hexp_le : Real.exp (-(N : ℝ) * γ ^ 2 / 8) ≤
      δ / (((L : ℝ) + 1) ^ 2 * 4 * Bpow) := by
    have hlog_le : Real.log M ≤ (N : ℝ) * γ ^ 2 / 8 := by
      have hmul := mul_le_mul_of_nonneg_left hlog_bound (by positivity : 0 ≤ γ ^ 2 / 8)
      have hγ_ne : γ ^ 2 ≠ 0 := (sq_pos_of_pos hγ_pos).ne'
      have hlhs : γ ^ 2 / 8 * ((8 / γ ^ 2) * Real.log M) = Real.log M := by field_simp
      linarith
    calc Real.exp (-(N : ℝ) * γ ^ 2 / 8)
        ≤ Real.exp (-Real.log M) := Real.exp_le_exp.mpr (by linarith)
      _ = M⁻¹ := by rw [Real.exp_neg, Real.exp_log hM_pos]
      _ = δ / (((L : ℝ) + 1) ^ 2 * 4 * Bpow) := inv_div _ _
  have hcell_le : ∀ θ m : Fin (L + 1),
      (offlineMeasure P N).real {T : Fin (L + 1) → Fin N → 𝒳 |
        ∃ g ∈ 𝒢, γ < |empiricalConfusionProb T g θ m - confusionProb P g θ m|} ≤
      δ / ((L : ℝ) + 1) ^ 2 := fun θ m ↦ by
    have hgf : (growthFunction (labelPreimageFamily 𝒢 m) (2 * N) : ℝ) ≤ Bpow := by
      refine ((hvc m).growthFunction_le_exp_mul_div_pow hd hd2N).trans_eq ?_
      dsimp [Bpow]; push_cast; ring_nf
    calc (offlineMeasure P N).real {T | ∃ g ∈ 𝒢,
            γ < |empiricalConfusionProb T g θ m - confusionProb P g θ m|}
        ≤ 4 * (growthFunction (labelPreimageFamily 𝒢 m) (2 * N) : ℝ) *
            Real.exp (-(N : ℝ) * γ ^ 2 / 8) :=
          offlineMeasure_exists_abs_empiricalConfusionProb_sub_gt_le_of_approximated hN1
            h𝒢_approx ⟨gstar, hgstar_mem⟩ h𝒢_meas P θ m hγ_pos
      _ ≤ 4 * Bpow * (δ / (((L : ℝ) + 1) ^ 2 * 4 * Bpow)) := by
          gcongr
      _ = δ / ((L : ℝ) + 1) ^ 2 := by
          have hB_ne : Bpow ≠ 0 := hBpow_pos.ne'
          have hL_ne : ((L : ℝ) + 1) ^ 2 ≠ 0 := (sq_pos_of_pos hL1_pos).ne'
          field_simp
  let Bad (p : Fin (L + 1) × Fin (L + 1)) : Set (Fin (L + 1) → Fin N → 𝒳) :=
    {T | ∃ g ∈ 𝒢, γ < |empiricalConfusionProb T g p.1 p.2 - confusionProb P g p.1 p.2|}
  let 𝒜 : Set (Fin (L + 1) → Fin N → 𝒳) :=
    {T | ∀ θ m : Fin (L + 1), ∀ g ∈ 𝒢,
      |empiricalConfusionProb T g θ m - confusionProb P g θ m| ≤ γ}
  have huniv_sub : (Set.univ : Set (Fin (L + 1) → Fin N → 𝒳)) ⊆
      𝒜 ∪ ⋃ p ∈ (Finset.univ : Finset (Fin (L + 1) × Fin (L + 1))), Bad p := by
    intro T _
    by_cases hT : T ∈ 𝒜
    · exact Or.inl hT
    · refine Or.inr ?_
      simp only [𝒜, mem_ofPred_eq, not_forall, not_le] at hT
      obtain ⟨θ, m, g, hg, hgt⟩ := hT
      exact mem_biUnion (Finset.mem_univ (θ, m)) ⟨g, hg, hgt⟩
  have hunion_le : (offlineMeasure P N).real
      (⋃ p ∈ (Finset.univ : Finset (Fin (L + 1) × Fin (L + 1))), Bad p) ≤ δ := by
    calc (offlineMeasure P N).real (⋃ p ∈ (Finset.univ : Finset _), Bad p)
        ≤ ∑ p ∈ (Finset.univ : Finset (Fin (L + 1) × Fin (L + 1))),
            (offlineMeasure P N).real (Bad p) := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _p ∈ (Finset.univ : Finset (Fin (L + 1) × Fin (L + 1))),
            (δ / ((L : ℝ) + 1) ^ 2) := Finset.sum_le_sum fun p _ ↦ hcell_le p.1 p.2
      _ = δ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
          have hL_ne : ((L : ℝ) + 1) ^ 2 ≠ 0 := (sq_pos_of_pos hL1_pos).ne'
          push_cast; field_simp
  have h𝒜_ge : 1 - δ ≤ (offlineMeasure P N).real 𝒜 := by
    have h1 : 1 ≤ (offlineMeasure P N).real 𝒜 +
        (offlineMeasure P N).real (⋃ p ∈ (Finset.univ : Finset _), Bad p) :=
      (probReal_univ (μ := offlineMeasure P N)).symm.le.trans
        ((measureReal_mono huniv_sub).trans (measureReal_union_le _ _))
    linarith
  exact h𝒜_ge.trans (measureReal_mono fun T hT ghat hghat ↦
    isSeparableClassifier_of_isERMClassifier_of_uniform_approx hL hgstar_mem hgstar_sep hT hghat)

/-- Specialization of `erm_separable_of_vc_sample_bound` to countable measurable classifier
families `𝒢`. -/
theorem erm_separable_of_vc_sample_bound_of_countable {𝒳 : Type*} [MeasurableSpace 𝒳] {L N d : ℕ}
    (hL : 1 ≤ L) (hd : 1 ≤ d) {𝒢 : Set (𝒳 → Fin (L + 1))} (h𝒢_cnt : 𝒢.Countable)
    (h𝒢_meas : ∀ g ∈ 𝒢, Measurable g)
    (hvc : ∀ m : Fin (L + 1), HasVCDimLe (labelPreimageFamily 𝒢 m) d)
    {P : Fin (L + 1) → Measure 𝒳} (hP : P ∈ distinguishableSet 𝒢)
    {gstar : 𝒳 → Fin (L + 1)} (hgstar_mem : gstar ∈ 𝒢) (hgstar_sep : IsSeparableClassifier P gstar)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1)
    (hN_bound : max (d : ℝ) ((8 / (minSeparabilityGap P gstar / 8) ^ 2) *
      Real.log ((((L : ℝ) + 1) ^ 2 * 4 * (2 * Real.exp 1 * (N : ℝ) / (d : ℝ)) ^ d) / δ)) ≤
      (N : ℝ)) :
    1 - δ ≤ (offlineMeasure P N).real
      {T : Fin (L + 1) → Fin N → 𝒳 |
        ∀ ghat : 𝒳 → Fin (L + 1), IsERMClassifier 𝒢 T ghat → IsSeparableClassifier P ghat} :=
  erm_separable_of_vc_sample_bound hL hd (IsCountablyApproximatedClass.of_countable h𝒢_cnt)
    h𝒢_meas hvc hP hgstar_mem hgstar_sep hδ hN_bound

/-- Specialization of `erm_separable_of_vc_sample_bound` to any ERM selection policy `ghat`
satisfying `∀ T, IsERMClassifier 𝒢 T (ghat T)` (without requiring measurability of `ghat`). -/
theorem erm_selector_separable_of_vc_sample_bound {𝒳 : Type*} [MeasurableSpace 𝒳] {L N d : ℕ}
    (hL : 1 ≤ L) (hd : 1 ≤ d) {𝒢 : Set (𝒳 → Fin (L + 1))}
    (h𝒢_approx : IsCountablyApproximatedClass 𝒢) (h𝒢_meas : ∀ g ∈ 𝒢, Measurable g)
    (hvc : ∀ m : Fin (L + 1), HasVCDimLe (labelPreimageFamily 𝒢 m) d)
    {P : Fin (L + 1) → Measure 𝒳} (hP : P ∈ distinguishableSet 𝒢)
    {gstar : 𝒳 → Fin (L + 1)} (hgstar_mem : gstar ∈ 𝒢) (hgstar_sep : IsSeparableClassifier P gstar)
    {ghat : (Fin (L + 1) → Fin N → 𝒳) → 𝒳 → Fin (L + 1)}
    (hghat : ∀ T, IsERMClassifier 𝒢 T (ghat T)) {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1)
    (hN_bound : max (d : ℝ) ((8 / (minSeparabilityGap P gstar / 8) ^ 2) *
      Real.log ((((L : ℝ) + 1) ^ 2 * 4 * (2 * Real.exp 1 * (N : ℝ) / (d : ℝ)) ^ d) / δ)) ≤
      (N : ℝ)) :
    1 - δ ≤ (offlineMeasure P N).real
      {T : Fin (L + 1) → Fin N → 𝒳 | IsSeparableClassifier P (ghat T)} := by
  have hprob : ∀ θ, IsProbabilityMeasure (P θ) := (mem_distinguishableSet_iff.mp hP).1
  exact (erm_separable_of_vc_sample_bound hL hd h𝒢_approx h𝒢_meas hvc hP hgstar_mem hgstar_sep
    hδ hN_bound).trans (measureReal_mono fun T hT ↦ hT (ghat T) (hghat T))

/-- Closed-form logarithmic linearization: the explicit sample bound
`N ≥ max d ((16 * d / γ^2) * log (16 * e / γ^2) + (16 / γ^2) * log (4 * (L + 1)^2 / δ))`
implies the implicit growth-function sample condition
`N ≥ max d ((8 / γ^2) * log (((L + 1)^2 * 4 * (2 * e * N / d)^d) / δ))`. -/
theorem vc_sample_bound_of_explicit_bound {L N d : ℕ} (hd : 1 ≤ d) {γ δ : ℝ} (hγ : 0 < γ)
    (hδ : 0 < δ)
    (hN_exp : max (d : ℝ) ((16 * (d : ℝ) / γ ^ 2) * Real.log (16 * Real.exp 1 / γ ^ 2) +
      (16 / γ ^ 2) * Real.log (4 * ((L : ℝ) + 1) ^ 2 / δ)) ≤ (N : ℝ)) :
    max (d : ℝ) ((8 / γ ^ 2) *
      Real.log ((((L : ℝ) + 1) ^ 2 * 4 * (2 * Real.exp 1 * (N : ℝ) / (d : ℝ)) ^ d) / δ)) ≤
      (N : ℝ) := by
  have hd_le : (d : ℝ) ≤ (N : ℝ) := (le_max_left _ _).trans hN_exp
  have hrhs_le : (16 * (d : ℝ) / γ ^ 2) * Real.log (16 * Real.exp 1 / γ ^ 2) +
      (16 / γ ^ 2) * Real.log (4 * ((L : ℝ) + 1) ^ 2 / δ) ≤ (N : ℝ) :=
    (le_max_right _ _).trans hN_exp
  refine max_le hd_le ?_
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hN_pos : (0 : ℝ) < N := hd_pos.trans_le hd_le
  have hγ2_pos : 0 < γ ^ 2 := sq_pos_of_pos hγ
  let u : ℝ := (N : ℝ) * γ ^ 2 / (16 * (d : ℝ))
  have hu_pos : 0 < u := by positivity
  have hratio_eq : 2 * Real.exp 1 * (N : ℝ) / (d : ℝ) = u * ((32 / γ ^ 2) * Real.exp 1) := by
    dsimp [u]
    have hd_ne := hd_pos.ne'
    have hγ2_ne := hγ2_pos.ne'
    field_simp; ring
  have h2_le_e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlog32 : Real.log (32 / γ ^ 2) ≤ Real.log (16 * Real.exp 1 / γ ^ 2) :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by linarith) hγ2_pos.le)
  have hlog_ratio : Real.log (2 * Real.exp 1 * (N : ℝ) / (d : ℝ)) ≤
      u + Real.log (16 * Real.exp 1 / γ ^ 2) := by
    rw [hratio_eq, Real.log_mul hu_pos.ne' (by positivity),
      Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp]
    linarith [Real.log_le_sub_one_of_pos hu_pos]
  let A : ℝ := 4 * ((L : ℝ) + 1) ^ 2 / δ
  have hA_pos : 0 < A := by positivity
  let B : ℝ := 2 * Real.exp 1 * (N : ℝ) / (d : ℝ)
  have hB_pos : 0 < B := by positivity
  have hsplit : Real.log ((((L : ℝ) + 1) ^ 2 * 4 * B ^ d) / δ) =
      Real.log A + (d : ℝ) * Real.log B := by
    rw [show (((L : ℝ) + 1) ^ 2 * 4 * B ^ d) / δ = A * B ^ d by dsimp [A]; ring,
      Real.log_mul hA_pos.ne' (pow_pos hB_pos d).ne', Real.log_pow]
  rw [hsplit, mul_add]
  have hterm1 : (8 / γ ^ 2) * ((d : ℝ) * Real.log B) ≤
      (N : ℝ) / 2 + (8 * (d : ℝ) / γ ^ 2) * Real.log (16 * Real.exp 1 / γ ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left hlog_ratio (by positivity : 0 ≤ 8 * (d : ℝ) / γ ^ 2)
    have hu_simp : (8 * (d : ℝ) / γ ^ 2) * u = (N : ℝ) / 2 := by
      dsimp [u]
      have hd_ne := hd_pos.ne'
      have hγ2_ne := hγ2_pos.ne'
      field_simp; ring
    linarith [show (8 / γ ^ 2) * ((d : ℝ) * Real.log B) = (8 * (d : ℝ) / γ ^ 2) * Real.log B by
      ring, show (8 * (d : ℝ) / γ ^ 2) * (u + Real.log (16 * Real.exp 1 / γ ^ 2)) =
      (8 * (d : ℝ) / γ ^ 2) * u +
        (8 * (d : ℝ) / γ ^ 2) * Real.log (16 * Real.exp 1 / γ ^ 2) by ring]
  linarith [show (16 * (d : ℝ) / γ ^ 2) * Real.log (16 * Real.exp 1 / γ ^ 2) +
      (16 / γ ^ 2) * Real.log A =
    2 * ((8 * (d : ℝ) / γ ^ 2) * Real.log (16 * Real.exp 1 / γ ^ 2) +
      (8 / γ ^ 2) * Real.log A) by ring]

/-- **Empirical attainability of separable classifiers (explicit closed-form sample bound)**: for
any countably approximated measurable classifier family `𝒢`, if
`N ≥ max d ((16 * d / γ^2) * log (16 * e / γ^2) + (16 / γ^2) * log (4 * (L + 1)^2 / δ))` with
`γ = minSeparabilityGap P gstar / 8`, then with `offlineMeasure` probability at least `1 - δ`,
every ERM solution `ghat` is a separable classifier for `P`. -/
theorem erm_separable_of_explicit_vc_sample_bound {𝒳 : Type*} [MeasurableSpace 𝒳] {L N d : ℕ}
    (hL : 1 ≤ L) (hd : 1 ≤ d) {𝒢 : Set (𝒳 → Fin (L + 1))}
    (h𝒢_approx : IsCountablyApproximatedClass 𝒢) (h𝒢_meas : ∀ g ∈ 𝒢, Measurable g)
    (hvc : ∀ m : Fin (L + 1), HasVCDimLe (labelPreimageFamily 𝒢 m) d)
    {P : Fin (L + 1) → Measure 𝒳} (hP : P ∈ distinguishableSet 𝒢)
    {gstar : 𝒳 → Fin (L + 1)} (hgstar_mem : gstar ∈ 𝒢) (hgstar_sep : IsSeparableClassifier P gstar)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1)
    (hN_exp : max (d : ℝ)
      ((16 * (d : ℝ) / (minSeparabilityGap P gstar / 8) ^ 2) *
          Real.log (16 * Real.exp 1 / (minSeparabilityGap P gstar / 8) ^ 2) +
        (16 / (minSeparabilityGap P gstar / 8) ^ 2) * Real.log (4 * ((L : ℝ) + 1) ^ 2 / δ)) ≤
      (N : ℝ)) :
    1 - δ ≤ (offlineMeasure P N).real
      {T : Fin (L + 1) → Fin N → 𝒳 |
        ∀ ghat : 𝒳 → Fin (L + 1), IsERMClassifier 𝒢 T ghat → IsSeparableClassifier P ghat} := by
  have hΔ_pos : 0 < minSeparabilityGap P gstar :=
    (isSeparableClassifier_iff_minSeparabilityGap_pos hL P gstar).mp hgstar_sep
  exact erm_separable_of_vc_sample_bound hL hd h𝒢_approx h𝒢_meas hvc hP hgstar_mem hgstar_sep hδ
    (vc_sample_bound_of_explicit_bound hd (by linarith) hδ.1 hN_exp)

/-- Specialization of `erm_separable_of_explicit_vc_sample_bound` to countable measurable
classifier families `𝒢`. -/
theorem erm_separable_of_explicit_vc_sample_bound_of_countable {𝒳 : Type*} [MeasurableSpace 𝒳]
    {L N d : ℕ} (hL : 1 ≤ L) (hd : 1 ≤ d) {𝒢 : Set (𝒳 → Fin (L + 1))} (h𝒢_cnt : 𝒢.Countable)
    (h𝒢_meas : ∀ g ∈ 𝒢, Measurable g)
    (hvc : ∀ m : Fin (L + 1), HasVCDimLe (labelPreimageFamily 𝒢 m) d)
    {P : Fin (L + 1) → Measure 𝒳} (hP : P ∈ distinguishableSet 𝒢)
    {gstar : 𝒳 → Fin (L + 1)} (hgstar_mem : gstar ∈ 𝒢) (hgstar_sep : IsSeparableClassifier P gstar)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1)
    (hN_exp : max (d : ℝ)
      ((16 * (d : ℝ) / (minSeparabilityGap P gstar / 8) ^ 2) *
          Real.log (16 * Real.exp 1 / (minSeparabilityGap P gstar / 8) ^ 2) +
        (16 / (minSeparabilityGap P gstar / 8) ^ 2) * Real.log (4 * ((L : ℝ) + 1) ^ 2 / δ)) ≤
      (N : ℝ)) :
    1 - δ ≤ (offlineMeasure P N).real
      {T : Fin (L + 1) → Fin N → 𝒳 |
        ∀ ghat : 𝒳 → Fin (L + 1), IsERMClassifier 𝒢 T ghat → IsSeparableClassifier P ghat} :=
  erm_separable_of_explicit_vc_sample_bound hL hd
    (IsCountablyApproximatedClass.of_countable h𝒢_cnt) h𝒢_meas hvc hP hgstar_mem hgstar_sep hδ
    hN_exp

/-- Specialization of `erm_separable_of_explicit_vc_sample_bound` to any ERM selection policy
`ghat` satisfying `∀ T, IsERMClassifier 𝒢 T (ghat T)`. -/
theorem erm_selector_separable_of_explicit_vc_sample_bound {𝒳 : Type*} [MeasurableSpace 𝒳]
    {L N d : ℕ} (hL : 1 ≤ L) (hd : 1 ≤ d) {𝒢 : Set (𝒳 → Fin (L + 1))}
    (h𝒢_approx : IsCountablyApproximatedClass 𝒢) (h𝒢_meas : ∀ g ∈ 𝒢, Measurable g)
    (hvc : ∀ m : Fin (L + 1), HasVCDimLe (labelPreimageFamily 𝒢 m) d)
    {P : Fin (L + 1) → Measure 𝒳} (hP : P ∈ distinguishableSet 𝒢)
    {gstar : 𝒳 → Fin (L + 1)} (hgstar_mem : gstar ∈ 𝒢) (hgstar_sep : IsSeparableClassifier P gstar)
    {ghat : (Fin (L + 1) → Fin N → 𝒳) → 𝒳 → Fin (L + 1)}
    (hghat : ∀ T, IsERMClassifier 𝒢 T (ghat T)) {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1)
    (hN_exp : max (d : ℝ)
      ((16 * (d : ℝ) / (minSeparabilityGap P gstar / 8) ^ 2) *
          Real.log (16 * Real.exp 1 / (minSeparabilityGap P gstar / 8) ^ 2) +
        (16 / (minSeparabilityGap P gstar / 8) ^ 2) * Real.log (4 * ((L : ℝ) + 1) ^ 2 / δ)) ≤
      (N : ℝ)) :
    1 - δ ≤ (offlineMeasure P N).real
      {T : Fin (L + 1) → Fin N → 𝒳 | IsSeparableClassifier P (ghat T)} := by
  have hprob : ∀ θ, IsProbabilityMeasure (P θ) := (mem_distinguishableSet_iff.mp hP).1
  exact (erm_separable_of_explicit_vc_sample_bound hL hd h𝒢_approx h𝒢_meas hvc hP hgstar_mem
    hgstar_sep hδ hN_exp).trans (measureReal_mono fun T hT ↦ hT (ghat T) (hghat T))

end EmpiricalAttainability

/-! ### 2. Necessary Training Sample-Size Lower Bound under Permutation-Invariant Validity -/

section SampleSizeLowerBound

private lemma measurable_of_isStoppingTime {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {ℱ : Filtration ℕ mΩ} {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) : Measurable τ := by
  refine measurable_to_countable' fun a ↦ ?_
  cases a with
  | coe k => exact ℱ.le k _ (hτ.measurableSet_eq k)
  | top =>
    have heq : τ ⁻¹' {(⊤ : WithTop ℕ)} = (⋃ k : ℕ, {ω | τ ω ≤ (k : WithTop ℕ)})ᶜ := by
      ext ω; simp only [mem_preimage, mem_singleton_iff, mem_compl_iff, mem_iUnion, mem_ofPred_eq,
        not_exists]
      refine ⟨fun h k ↦ by rw [h]; exact not_le_of_gt (WithTop.coe_lt_top k), fun h ↦ ?_⟩
      cases hω : τ ω with
      | top => rfl
      | coe k => exact False.elim (h k (hω ▸ le_rfl))
    rw [heq]
    exact (MeasurableSet.iUnion fun k ↦ ℱ.le k _ (hτ k)).compl

/-- Two-world KL tensorization identity for swapped label permutations: for any `1 ≤ L`,
probability-measure tuple `P`, and distinct indices `m ≠ θ`, there exist permutations `σ₀, σ₁` and
`idx1 ≠ 0` whose online stream distributions under alternative `idx1` of `permuteTuple σ₁ P` and
null `0` of `permuteTuple σ₀ P` coincide (both i.i.d. `P m`), so both directional joint
offline-online KL divergences equal `N * (klDiv (P m) (P θ) + klDiv (P θ) (P m))`. -/
theorem exists_perm_pair_offlineOnlineMeasure_klDiv_eq {𝒳 : Type*} [MeasurableSpace 𝒳]
    {L N : ℕ} (hL : 1 ≤ L) (P : Fin (L + 1) → Measure 𝒳) [hprob : ∀ θ, IsProbabilityMeasure (P θ)]
    {θ m : Fin (L + 1)} (hm : m ≠ θ) :
    ∃ (σ₀ σ₁ : Equiv.Perm (Fin (L + 1))) (idx1 : Fin (L + 1)), idx1 ≠ 0 ∧
      klDiv (offlineOnlineMeasure (permuteTuple σ₁ P) N idx1)
          (offlineOnlineMeasure (permuteTuple σ₀ P) N 0) =
        (N : ℝ≥0∞) * (klDiv (P m) (P θ) + klDiv (P θ) (P m)) ∧
      klDiv (offlineOnlineMeasure (permuteTuple σ₀ P) N 0)
          (offlineOnlineMeasure (permuteTuple σ₁ P) N idx1) =
        (N : ℝ≥0∞) * (klDiv (P m) (P θ) + klDiv (P θ) (P m)) := by
  let idx1 : Fin (L + 1) := ⟨1, by omega⟩
  have h01 : (0 : Fin (L + 1)) ≠ idx1 := by simp [idx1, Fin.ext_iff]
  let τ₁ : Equiv.Perm (Fin (L + 1)) := Equiv.swap 0 m
  have hmu : m ≠ τ₁ idx1 := by
    rw [← Equiv.swap_apply_left (0 : Fin (L + 1)) m]; exact τ₁.injective.ne h01
  let σ₀ : Equiv.Perm (Fin (L + 1)) := τ₁.trans (Equiv.swap (τ₁ idx1) θ)
  have hσ₀_0 : σ₀ 0 = m := by
    dsimp [σ₀, τ₁]; rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hmu hm]
  have hσ₀_1 : σ₀ idx1 = θ := by dsimp [σ₀]; exact Equiv.swap_apply_left (τ₁ idx1) θ
  let σ₁ : Equiv.Perm (Fin (L + 1)) := (Equiv.swap 0 idx1).trans σ₀
  have hσ₁_0 : σ₁ 0 = θ := by dsimp [σ₁]; rw [Equiv.swap_apply_left, hσ₀_1]
  have hσ₁_1 : σ₁ idx1 = m := by dsimp [σ₁]; rw [Equiv.swap_apply_right, hσ₀_0]
  have hσ_other : ∀ r : Fin (L + 1), r ≠ 0 → r ≠ idx1 → σ₁ r = σ₀ r := fun r hr0 hr1 ↦ by
    dsimp [σ₁]; rw [Equiv.swap_apply_of_ne_of_ne hr0 hr1]
  have honline : onlineMeasure (permuteTuple σ₁ P) idx1 = onlineMeasure (permuteTuple σ₀ P) 0 := by
    simp [onlineMeasure_def, hσ₁_1, hσ₀_0]
  have hoff (σa σb : Equiv.Perm (Fin (L + 1))) {p q : Fin (L + 1)}
      (ha0 : σa 0 = p) (hb0 : σb 0 = q) (ha1 : σa idx1 = q) (hb1 : σb idx1 = p)
      (hoth : ∀ r, r ≠ 0 → r ≠ idx1 → σa r = σb r) :
      klDiv (offlineMeasure (permuteTuple σa P) N) (offlineMeasure (permuteTuple σb P) N) =
        (N : ℝ≥0∞) * (klDiv (P p) (P q) + klDiv (P q) (P p)) := by
    have : ∀ r, IsProbabilityMeasure (permuteTuple σa P r) := fun r ↦ hprob (σa r)
    have : ∀ r, IsProbabilityMeasure (permuteTuple σb P r) := fun r ↦ hprob (σb r)
    rw [offlineMeasure_def, offlineMeasure_def, klDiv_pi_eq_sum,
      ← Finset.sum_subset (Finset.subset_univ ({0, idx1} : Finset (Fin (L + 1)))) fun r _ hr ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
        rw [permuteTuple_apply, permuteTuple_apply, hoth r hr.1 hr.2, klDiv_self],
      Finset.sum_pair h01, permuteTuple_apply, permuteTuple_apply, permuteTuple_apply,
      permuteTuple_apply, ha0, hb0, ha1, hb1, klDiv_pi_const, klDiv_pi_const, Fintype.card_fin,
      ← mul_add]
  have : ∀ r, IsProbabilityMeasure (permuteTuple σ₀ P r) := fun r ↦ hprob (σ₀ r)
  have : ∀ r, IsProbabilityMeasure (permuteTuple σ₁ P r) := fun r ↦ hprob (σ₁ r)
  refine ⟨σ₀, σ₁, idx1, h01.symm, ?_, ?_⟩
  · rw [offlineOnlineMeasure_def, offlineOnlineMeasure_def, honline, TauCeti.klDiv_prod_prod,
      klDiv_self, add_zero, hoff σ₁ σ₀ hσ₁_0 hσ₀_0 hσ₁_1 hσ₀_1 hσ_other,
      add_comm (klDiv (P θ) (P m))]
  · rw [offlineOnlineMeasure_def, offlineOnlineMeasure_def, honline, TauCeti.klDiv_prod_prod,
      klDiv_self, add_zero, hoff σ₀ σ₁ hσ₀_0 hσ₁_0 hσ₀_1 hσ₁_1 fun r h0 h1 ↦
        (hσ_other r h0 h1).symm]

/-- Pairwise `(α, 1 - β)` information-theoretic lower bound on the training sample size `N`: if `τ`
has null stopping probability at most `α` and alternative stopping probability at least `1 - β`
(`0 < α`, `0 ≤ β`, `α + β < 1`) under all label permutations of `P`, then for every `m ≠ θ` with
finite mutual KL divergences,
`binaryKLDiv (1 - β) α ≤ N * ((klDiv (P m) (P θ)).toReal + (klDiv (P θ) (P m)).toReal)`. -/
theorem sample_size_mul_symmKL_ge_binaryKLDiv {𝒳 : Type*} [MeasurableSpace 𝒳] {L N : ℕ}
    (hL : 1 ≤ L) {P : Fin (L + 1) → Measure 𝒳} [hprob : ∀ θ, IsProbabilityMeasure (P θ)]
    {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hαβ : α + β < 1)
    {τ : ((Fin (L + 1) → Fin N → 𝒳) × (ℕ → 𝒳)) → WithTop ℕ} (hτ : Measurable τ)
    (hperm : ∀ σ : Equiv.Perm (Fin (L + 1)),
      (offlineOnlineMeasure (permuteTuple σ P) N 0).real {ω | τ ω < ⊤} ≤ α ∧
        ∀ θ : Fin (L + 1), θ ≠ 0 →
          1 - β ≤ (offlineOnlineMeasure (permuteTuple σ P) N θ).real {ω | τ ω < ⊤})
    {θ m : Fin (L + 1)} (hm : m ≠ θ) (hkl₁ : klDiv (P m) (P θ) ≠ ⊤)
    (hkl₂ : klDiv (P θ) (P m) ≠ ⊤) :
    binaryKLDiv (1 - β) α ≤
      (N : ℝ) * ((klDiv (P m) (P θ)).toReal + (klDiv (P θ) (P m)).toReal) := by
  obtain ⟨σ₀, σ₁, idx1, h10, hkl_eq, _⟩ :=
    exists_perm_pair_offlineOnlineMeasure_klDiv_eq (N := N) hL P hm
  have : ∀ r, IsProbabilityMeasure (permuteTuple σ₀ P r) := fun r ↦ hprob (σ₀ r)
  have : ∀ r, IsProbabilityMeasure (permuteTuple σ₁ P r) := fun r ↦ hprob (σ₁ r)
  let μ₁ := offlineOnlineMeasure (permuteTuple σ₁ P) N idx1
  let μ₀ := offlineOnlineMeasure (permuteTuple σ₀ P) N 0
  have hkl_ne_top : klDiv μ₁ μ₀ ≠ ⊤ := hkl_eq ▸
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top N) (ENNReal.add_ne_top.mpr ⟨hkl₁, hkl₂⟩)
  let A : Set ((Fin (L + 1) → Fin N → 𝒳) × (ℕ → 𝒳)) := {ω | τ ω < ⊤}
  have hA_meas : MeasurableSet A := by
    rw [show A = (τ ⁻¹' {(⊤ : WithTop ℕ)})ᶜ by ext ω; simp [A, lt_top_iff_ne_top]]
    exact (hτ (measurableSet_singleton ⊤)).compl
  let p₀ : unitInterval := ⟨1 - β, by linarith, by linarith⟩
  let q₀ : unitInterval := ⟨α, hα.le, by linarith⟩
  let pA : unitInterval := ⟨μ₁.real A, measureReal_nonneg,
    (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩
  let qA : unitInterval := ⟨μ₀.real A, measureReal_nonneg,
    (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩
  have hp_ge : p₀ ≤ pA := (hperm σ₁).2 idx1 h10
  have hq_le : qA ≤ q₀ := (hperm σ₀).1
  have hqp : q₀ ≤ p₀ := Subtype.mk_le_mk.mpr (by linarith)
  have hbkl : ENNReal.ofReal (binaryKLDiv (1 - β) α) ≤ klDiv μ₁ μ₀ := by
    have hb : binaryKL p₀ q₀ = ENNReal.ofReal (binaryKLDiv (1 - β) α) :=
      binaryKL_of_pos_of_lt_one p₀ hα (by linarith)
    exact hb ▸ (binaryKL_mono_left_of_le hqp hp_ge).trans ((binaryKL_anti_right_of_le hq_le
      (hqp.trans hp_ge)).trans (binaryKL_measureReal_le_klDiv μ₁ μ₀ hA_meas))
  refine ((ENNReal.ofReal_le_iff_le_toReal hkl_ne_top).mp hbkl).trans_eq ?_
  rw [hkl_eq, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_add hkl₁ hkl₂]

/-- **Necessary training sample-size lower bound (`(α, 1 - β)` finite-sample form)**: for any
`P ∈ distinguishableSet 𝒢` with pairwise finite KL divergences and any measurable stopping rule `τ`
achieving level `α` and power at least `1 - β` (`0 < α`, `0 ≤ β`, `α + β < 1`) across all label
permutations of `P`,
`binaryKLDiv (1 - β) α / min_{m ≠ θ} (D_KL(P_m ‖ P_θ) + D_KL(P_θ ‖ P_m)) ≤ N`. -/
theorem training_sample_size_ge_binaryKLDiv_div_min_jeffreys {𝒳 : Type*} [MeasurableSpace 𝒳]
    {L N : ℕ} (hL : 1 ≤ L) {𝒢 : Set (𝒳 → Fin (L + 1))} {P : Fin (L + 1) → Measure 𝒳}
    (hP : P ∈ distinguishableSet 𝒢) {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hαβ : α + β < 1)
    {τ : ((Fin (L + 1) → Fin N → 𝒳) × (ℕ → 𝒳)) → WithTop ℕ} (hτ : Measurable τ)
    (hperm : ∀ σ : Equiv.Perm (Fin (L + 1)),
      (offlineOnlineMeasure (permuteTuple σ P) N 0).real {ω | τ ω < ⊤} ≤ α ∧
        ∀ θ : Fin (L + 1), θ ≠ 0 →
          1 - β ≤ (offlineOnlineMeasure (permuteTuple σ P) N θ).real {ω | τ ω < ⊤})
    (hkl_fin : ∀ θ m : Fin (L + 1), m ≠ θ → klDiv (P m) (P θ) ≠ ⊤) :
    binaryKLDiv (1 - β) α /
        (Finset.univ : Finset (Fin (L + 1))).offDiag.inf' (offDiag_fin_nonempty hL)
          (fun p ↦ (klDiv (P p.1) (P p.2)).toReal + (klDiv (P p.2) (P p.1)).toReal) ≤
      (N : ℝ) := by
  have hprob : ∀ θ, IsProbabilityMeasure (P θ) := (mem_distinguishableSet_iff.mp hP).1
  obtain ⟨⟨m, θ⟩, hmem, heq⟩ := Finset.exists_mem_eq_inf' (offDiag_fin_nonempty hL)
    (fun p ↦ (klDiv (P p.1) (P p.2)).toReal + (klDiv (P p.2) (P p.1)).toReal)
  have hmθ : m ≠ θ := (Finset.mem_offDiag.mp hmem).2.2
  have hsym_pos : 0 < (klDiv (P m) (P θ)).toReal + (klDiv (P θ) (P m)).toReal :=
    add_pos_of_pos_of_nonneg (ENNReal.toReal_pos (fun h0 ↦ ne_of_mem_distinguishableSet hP hmθ
      (klDiv_eq_zero_iff.mp h0)) (hkl_fin θ m hmθ)) ENNReal.toReal_nonneg
  rw [heq, div_le_iff₀ hsym_pos]
  exact sample_size_mul_symmKL_ge_binaryKLDiv hL hα hβ hαβ hτ hperm hmθ
    (hkl_fin θ m hmθ) (hkl_fin m θ hmθ.symm)

/-- Specialization of `training_sample_size_ge_binaryKLDiv_div_min_jeffreys` to any overall
classifier-based sequential test `π = (φ, τ)` satisfying `IsClassifierSeqTest 𝒢 π`. -/
theorem IsClassifierSeqTest.training_sample_size_ge_binaryKLDiv_div_min_jeffreys {𝒳 : Type*}
    [MeasurableSpace 𝒳] {L N : ℕ} (hL : 1 ≤ L) {𝒢 : Set (𝒳 → Fin (L + 1))}
    {P : Fin (L + 1) → Measure 𝒳} (hP : P ∈ distinguishableSet 𝒢) {α β : ℝ} (hα : 0 < α)
    (hβ : 0 ≤ β) (hαβ : α + β < 1)
    {π : ((Fin (L + 1) → Fin N → 𝒳) → 𝒳 → Fin (L + 1)) ×
      (((Fin (L + 1) → Fin N → 𝒳) × (ℕ → 𝒳)) → WithTop ℕ)}
    (hπ : IsClassifierSeqTest (N := N) 𝒢 π)
    (hperm : ∀ σ : Equiv.Perm (Fin (L + 1)),
      (offlineOnlineMeasure (permuteTuple σ P) N 0).real {ω | π.2 ω < ⊤} ≤ α ∧
        ∀ θ : Fin (L + 1), θ ≠ 0 →
          1 - β ≤ (offlineOnlineMeasure (permuteTuple σ P) N θ).real {ω | π.2 ω < ⊤})
    (hkl_fin : ∀ θ m : Fin (L + 1), m ≠ θ → klDiv (P m) (P θ) ≠ ⊤) :
    binaryKLDiv (1 - β) α /
        (Finset.univ : Finset (Fin (L + 1))).offDiag.inf' (offDiag_fin_nonempty hL)
          (fun p ↦ (klDiv (P p.1) (P p.2)).toReal + (klDiv (P p.2) (P p.1)).toReal) ≤
      (N : ℝ) :=
  Papers.arxiv_2603_20135.training_sample_size_ge_binaryKLDiv_div_min_jeffreys hL hP hα hβ hαβ
    (measurable_of_isStoppingTime hπ.isStoppingTime_jointFiltration) hperm hkl_fin

/-- As the type-II failure allowance `β → 0⁺`, the sharp finite-sample numerator
`binaryKLDiv (1 - β) α` converges to `log (1 / α)` for every `α ∈ (0, 1)`. -/
theorem tendsto_binaryKLDiv_one_sub_zero_nhdsWithin {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun β : ℝ ↦ binaryKLDiv (1 - β) α) (𝓝[>] 0) (𝓝 (Real.log (1 / α))) := by
  have hsub : Tendsto (fun β : ℝ ↦ 1 - β) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa only [sub_zero, id_eq] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_id (x := 𝓝 (0 : ℝ)))).mono_left
        nhdsWithin_le_nhds
  have hlim := tendsto_binaryKLDiv hsub tendsto_const_nhds hα
  simpa only [binaryKLDiv_one_left, one_div, Real.log_inv] using hlim

/-- As `β → 0⁺`, the sharp finite-sample lower bound in
`training_sample_size_ge_binaryKLDiv_div_min_jeffreys` converges to
`log (1 / α) / min_{m ≠ θ} (D_KL(P_m ‖ P_θ) + D_KL(P_θ ‖ P_m))`. -/
theorem tendsto_binaryKLDiv_div_min_jeffreys_nhdsWithin {𝒳 : Type*} [MeasurableSpace 𝒳]
    {L : ℕ} (hL : 1 ≤ L) {𝒢 : Set (𝒳 → Fin (L + 1))} {P : Fin (L + 1) → Measure 𝒳}
    (hP : P ∈ distinguishableSet 𝒢) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hkl_fin : ∀ θ m : Fin (L + 1), m ≠ θ → klDiv (P m) (P θ) ≠ ⊤) :
    Tendsto (fun β : ℝ ↦ binaryKLDiv (1 - β) α /
        (Finset.univ : Finset (Fin (L + 1))).offDiag.inf' (offDiag_fin_nonempty hL)
          (fun p ↦ (klDiv (P p.1) (P p.2)).toReal + (klDiv (P p.2) (P p.1)).toReal))
      (𝓝[>] 0)
      (𝓝 (Real.log (1 / α) /
        (Finset.univ : Finset (Fin (L + 1))).offDiag.inf' (offDiag_fin_nonempty hL)
          (fun p ↦ (klDiv (P p.1) (P p.2)).toReal + (klDiv (P p.2) (P p.1)).toReal))) := by
  have hprob : ∀ θ, IsProbabilityMeasure (P θ) := (mem_distinguishableSet_iff.mp hP).1
  obtain ⟨⟨m, θ⟩, hmem, heq⟩ := Finset.exists_mem_eq_inf' (offDiag_fin_nonempty hL)
    (fun p ↦ (klDiv (P p.1) (P p.2)).toReal + (klDiv (P p.2) (P p.1)).toReal)
  have hmθ : m ≠ θ := (Finset.mem_offDiag.mp hmem).2.2
  have hmin_pos : 0 < (Finset.univ : Finset (Fin (L + 1))).offDiag.inf' (offDiag_fin_nonempty hL)
      (fun p ↦ (klDiv (P p.1) (P p.2)).toReal + (klDiv (P p.2) (P p.1)).toReal) := by
    rw [heq]
    exact add_pos_of_pos_of_nonneg (ENNReal.toReal_pos (fun h0 ↦ ne_of_mem_distinguishableSet hP
      hmθ (klDiv_eq_zero_iff.mp h0)) (hkl_fin θ m hmθ)) ENNReal.toReal_nonneg
  exact (tendsto_binaryKLDiv_one_sub_zero_nhdsWithin hα).div tendsto_const_nhds hmin_pos.ne'

end SampleSizeLowerBound

end Papers.arxiv_2603_20135
