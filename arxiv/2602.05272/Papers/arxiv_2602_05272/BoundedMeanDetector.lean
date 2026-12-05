module

/- Source paper attribution (adapted work):
Title: Asymptotically optimal sequential change detection for bounded means
Authors: Ashwin Ram, Aaditya Ramdas
Source: arXiv:2602.05272 (v1), https://arxiv.org/abs/2602.05272
Copyright: Copyright (c) 2026 Ashwin Ram, Aaditya Ramdas
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import PaperLib.Statistics.Sequential.ChangePoint
public import PaperLib.Statistics.Sequential.EDetector
public import Papers.arxiv_2602_05272.BoundedMeanDuality
public import Papers.arxiv_2602_05272.RandomWalkLemmas

import PaperLib.Probability.CoveringHittingTimes.MeanHitting

/-!
# Mixture Shiryaev–Roberts E-Detector, ARL Calibration, and Delay Domination

This module formalizes the mixture Shiryaev–Roberts (SR) bounded-mean sequential change detector of
Ashwin Ram and Aaditya Ramdas (`arXiv:2602.05272v1`), its identification as a canonical
`PaperLib` Shiryaev–Roberts process and e-detector, its average run length (ARL) calibration
under the composite bounded-mean pre-change family, and its pathwise and conditional delay
domination by positive-drift random-walk crossing times:

1. **Single-component and mixture Shiryaev–Roberts statistics**: `Papers.arxiv_2602_05272.srStat`
   (`R_n^{(λ)} = ∑_{k=1}^n ∏_{i=k}^n L_λ(X_i)`, with `R_0^{(λ)} = 0`), its identification with
   `ProbabilityTheory.shiryaevRobertsProcess` at zero head-start
   (`srStat_eq_shiryaevRobertsProcess`), its one-step multiplicative recursion `srStat_succ`,
   single-summand post-change product lower bound `prod_bettingFactor_le_srStat`, and the countable
   mixture statistic `Papers.arxiv_2602_05272.mixtureSRStat` (`M_n = ∑_{i} w_i R_n^{(λ_i)}`).
2. **Test supermartingale, e-detector bridge, and ARL calibration**: under `noChangeLaw P` for every
   `P ∈ preChangeBoundedMean m`, each shifted SR process `R_n^{(λ)} - n` and the mixture process
   `M_n - n` are `obsFiltration`-supermartingales (`supermartingale_mixtureSRStat_sub_natCast`).
   By bounded optional stopping and Fatou's lemma, `mixtureSRStat m lam w` is an e-detector
   (`isEDetector_mixtureSRStat`), and for `0 < γ` the first-hitting detector
   `Papers.arxiv_2602_05272.boundedMeanDetector` (`T_γ^{BM} = inf {n ≥ 1 : M_n ≥ γ}`) equals
   `eDetectorStoppingTime (mixtureSRStat m lam w) γ`
   (`boundedMeanDetector_eq_eDetectorStoppingTime`), yielding
   `ENNReal.ofReal γ ≤ worstCaseARL (preChangeBoundedMean m) (boundedMeanDetector m lam w γ)` for
   every `γ : ℝ` (`ofReal_le_worstCaseARL_boundedMeanDetector`).
3. **Pathwise and CADD delay domination**: for any active mixture component `i₀` with `0 < w i₀`,
   `boundedMeanDetector m lam w γ` is bounded pathwise by the single-component detector at
   threshold `γ / w i₀`, and its post-change delay from any change time `1 ≤ k` is bounded pathwise
   by the log-likelihood walk crossing time `walkCrossingTime` at level `log (γ / w i₀)`. By pre-
   and post-change independence and shift invariance, `compositeCADD (preChangeBoundedMean m) Q`
   is bounded above by the `noChangeLaw Q` expected crossing time
   (`compositeCADD_boundedMeanDetector_le_lintegral_walkCrossingTime`).

## Main declarations

* `Papers.arxiv_2602_05272.srStat`, `Papers.arxiv_2602_05272.srStat_def`,
  `Papers.arxiv_2602_05272.srStat_zero`, `Papers.arxiv_2602_05272.srStat_succ`,
  `Papers.arxiv_2602_05272.srStat_eq_shiryaevRobertsProcess`,
  `Papers.arxiv_2602_05272.srStat_nonneg`,
  `Papers.arxiv_2602_05272.prod_bettingFactor_le_srStat`,
  `Papers.arxiv_2602_05272.measurable_srStat`.
* `Papers.arxiv_2602_05272.mixtureSRStat`, `Papers.arxiv_2602_05272.mixtureSRStat_def`,
  `Papers.arxiv_2602_05272.mixtureSRStat_zero`, `Papers.arxiv_2602_05272.mixtureSRStat_nonneg`,
  `Papers.arxiv_2602_05272.mul_srStat_le_mixtureSRStat`,
  `Papers.arxiv_2602_05272.measurable_mixtureSRStat`,
  `Papers.arxiv_2602_05272.supermartingale_mixtureSRStat_sub_natCast`,
  `Papers.arxiv_2602_05272.isEDetector_mixtureSRStat`.
* `Papers.arxiv_2602_05272.boundedMeanDetector`,
  `Papers.arxiv_2602_05272.boundedMeanDetector_def`,
  `Papers.arxiv_2602_05272.boundedMeanDetector_eq_eDetectorStoppingTime`,
  `Papers.arxiv_2602_05272.one_le_boundedMeanDetector`,
  `Papers.arxiv_2602_05272.isStoppingTime_boundedMeanDetector`,
  `Papers.arxiv_2602_05272.ofReal_le_expectedRunLength_boundedMeanDetector`,
  `Papers.arxiv_2602_05272.ofReal_le_worstCaseARL_boundedMeanDetector`.
* `Papers.arxiv_2602_05272.singleSRDetector`,
  `Papers.arxiv_2602_05272.boundedMeanDetector_le_singleSRDetector`,
  `Papers.arxiv_2602_05272.postChangeDelay_boundedMeanDetector_le_walkCrossingTime`,
  `Papers.arxiv_2602_05272.compositeCADD_boundedMeanDetector_le_lintegral_walkCrossingTime`.

## Source correspondence

From `arXiv:2602.05272v1` (`miscellaneous/bounded_mean.tex` and
`colt_appendix/omitted_proofs.tex`):

* `\label{eq:bm-SR-rec}`: `Papers.arxiv_2602_05272.srStat`,
  `Papers.arxiv_2602_05272.srStat_zero`, `Papers.arxiv_2602_05272.srStat_succ`,
  `Papers.arxiv_2602_05272.srStat_eq_shiryaevRobertsProcess`,
  `Papers.arxiv_2602_05272.prod_bettingFactor_le_srStat`.
* `\label{eq:bm-Tgamma}`: `Papers.arxiv_2602_05272.mixtureSRStat`,
  `Papers.arxiv_2602_05272.isEDetector_mixtureSRStat`,
  `Papers.arxiv_2602_05272.boundedMeanDetector`,
  `Papers.arxiv_2602_05272.boundedMeanDetector_eq_eDetectorStoppingTime`,
  `Papers.arxiv_2602_05272.one_le_boundedMeanDetector`,
  `Papers.arxiv_2602_05272.isStoppingTime_boundedMeanDetector`.
* `\label{thm:bm-opt}` (Statement 1):
  `Papers.arxiv_2602_05272.supermartingale_srStat_sub_natCast`,
  `Papers.arxiv_2602_05272.supermartingale_mixtureSRStat_sub_natCast`,
  `Papers.arxiv_2602_05272.ofReal_le_expectedRunLength_boundedMeanDetector`,
  `Papers.arxiv_2602_05272.ofReal_le_worstCaseARL_boundedMeanDetector`.
* `\label{eq:bm-T-dom}`, `\label{eq:bm-CADD-upper}`:
  `Papers.arxiv_2602_05272.singleSRDetector`,
  `Papers.arxiv_2602_05272.boundedMeanDetector_le_singleSRDetector`,
  `Papers.arxiv_2602_05272.postChangeDelay_boundedMeanDetector_le_walkCrossingTime`,
  `Papers.arxiv_2602_05272.condDelay_boundedMeanDetector_le_lintegral_walkCrossingTime`,
  `Papers.arxiv_2602_05272.compositeCADD_boundedMeanDetector_le_lintegral_walkCrossingTime`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_05272

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

private lemma natCast_eq_some : ∀ m : ℕ, (m : WithTop ℕ) = WithTop.some m
  | 0 => rfl
  | m + 1 => by rw [Nat.cast_succ, natCast_eq_some m]; rfl

private lemma measurable_ENat_toENNReal :
    @Measurable (WithTop ℕ) ℝ≥0∞ inferInstance inferInstance (fun t ↦ ENat.toENNReal t) :=
  fun _ _ ↦ (Set.to_countable _).measurableSet

private lemma measurable_walkCrossingTime_log_betting (m lam_val u : ℝ) :
    Measurable (fun ω : ℕ → Set.Icc (0 : ℝ) 1 ↦
      ENat.toENNReal (walkCrossingTime
        (fun j (ω' : ℕ → Set.Icc (0 : ℝ) 1) ↦ Real.log (bettingFactor m lam_val (ω' j))) u ω)) :=
  Measurable.comp measurable_ENat_toENNReal
    (isStoppingTime_walkCrossingTime
      (fun j ↦ ((measurable_bettingFactor m lam_val).log).comp
        (measurable_pi_apply j)) u).measurable'

private lemma measurable_shift_walkCrossingTime_log_betting (m lam_val u : ℝ) (k : ℕ) :
    Measurable[postChangeTailSigma (Set.Icc (0 : ℝ) 1) k]
      (fun ω : ℕ → Set.Icc (0 : ℝ) 1 ↦
        ENat.toENNReal (walkCrossingTime
          (fun j (ω' : ℕ → Set.Icc (0 : ℝ) 1) ↦
            Real.log (bettingFactor m lam_val (ω' (k - 1 + j)))) u ω)) := by
  let _ : MeasurableSpace (ℕ → Set.Icc (0 : ℝ) 1) := postChangeTailSigma (Set.Icc (0 : ℝ) 1) k
  exact Measurable.comp measurable_ENat_toENNReal
    (isStoppingTime_walkCrossingTime
      (fun j ↦ ((measurable_bettingFactor m lam_val).log).comp (measurable_postChangeTailSigma k j))
      u).measurable'

private lemma lintegral_simpleFunc_mul_of_indep {Ω : Type*} {mΩ m₁ m₂ : MeasurableSpace Ω}
    (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ)
    {μ : @Measure Ω mΩ} (hind : @Indep Ω m₁ m₂ mΩ μ)
    (φ : @SimpleFunc Ω m₁ ℝ≥0∞) (ψ : @SimpleFunc Ω m₂ ℝ≥0∞) :
    ∫⁻ ω, (φ ω : ℝ≥0∞) * (ψ ω : ℝ≥0∞) ∂μ =
      (∫⁻ ω, (φ ω : ℝ≥0∞) ∂μ) * (∫⁻ ω, (ψ ω : ℝ≥0∞) ∂μ) := by
  classical
  let rφ : Finset ℝ≥0∞ := @SimpleFunc.range Ω ℝ≥0∞ m₁ φ
  let rψ : Finset ℝ≥0∞ := @SimpleFunc.range Ω ℝ≥0∞ m₂ ψ
  have hφ_pre : ∀ a, MeasurableSet[m₁] (φ ⁻¹' {a}) := fun a ↦
    @SimpleFunc.measurableSet_preimage Ω ℝ≥0∞ m₁ φ {a}
  have hψ_pre : ∀ b, MeasurableSet[m₂] (ψ ⁻¹' {b}) := fun b ↦
    @SimpleFunc.measurableSet_preimage Ω ℝ≥0∞ m₂ ψ {b}
  have hterm_meas : ∀ a b : ℝ≥0∞,
      Measurable[mΩ] ((φ ⁻¹' {a} ∩ ψ ⁻¹' {b}).indicator (fun _ ↦ a * b)) := fun a b ↦
    measurable_const.indicator ((hm₁ _ (hφ_pre a)).inter (hm₂ _ (hψ_pre b)))
  have hprod_eq : (fun ω ↦ (φ ω : ℝ≥0∞) * (ψ ω : ℝ≥0∞)) =
      fun ω ↦ ∑ a ∈ rφ, ∑ b ∈ rψ,
        ((φ ⁻¹' {a} ∩ ψ ⁻¹' {b}).indicator (fun _ ↦ a * b)) ω := by
    ext ω
    have hφ : (φ ω : ℝ≥0∞) = ∑ a ∈ rφ, if a = φ ω then a else 0 := by
      rw [Finset.sum_ite_eq']; exact (ite_eq_left (@SimpleFunc.mem_range_self Ω ℝ≥0∞ m₁ φ ω)).symm
    have hψ : (ψ ω : ℝ≥0∞) = ∑ b ∈ rψ, if b = ψ ω then b else 0 := by
      rw [Finset.sum_ite_eq']; exact (ite_eq_left (@SimpleFunc.mem_range_self Ω ℝ≥0∞ m₂ ψ ω)).symm
    rw [hφ, hψ, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases ha : a = φ ω <;> by_cases hb : b = ψ ω <;> simp [ha, hb, eq_comm]
  have hlint_sum : ∀ (s : Finset ℝ≥0∞) (f : ℝ≥0∞ → Ω → ℝ≥0∞),
      (∀ i ∈ s, Measurable[mΩ] (f i)) →
      ∫⁻ ω, ∑ i ∈ s, f i ω ∂μ = ∑ i ∈ s, ∫⁻ ω, f i ω ∂μ := by
    intro s f hf
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [lintegral_add_left (hf a (Finset.mem_insert_self a s)),
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]
  rw [hprod_eq, hlint_sum rφ _ fun a _ ↦ by
    let _ : MeasurableSpace Ω := mΩ
    exact Finset.measurable_sum rψ fun b _ ↦ hterm_meas a b]
  have hdouble :
      (∑ a ∈ rφ, ∫⁻ ω, ∑ b ∈ rψ,
        ((φ ⁻¹' {a} ∩ ψ ⁻¹' {b}).indicator (fun _ ↦ a * b)) ω ∂μ) =
        ∑ a ∈ rφ, ∑ b ∈ rψ, (a * μ (φ ⁻¹' {a})) * (b * μ (ψ ⁻¹' {b})) := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hlint_sum rψ _ fun b _ ↦ hterm_meas a b]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hmeas_ab : MeasurableSet[mΩ] (φ ⁻¹' {a} ∩ ψ ⁻¹' {b}) :=
      (hm₁ _ (hφ_pre a)).inter (hm₂ _ (hψ_pre b))
    rw [@lintegral_indicator_const Ω mΩ μ _ hmeas_ab]
    have hind_ab : @IndepSet Ω mΩ (φ ⁻¹' {a}) (ψ ⁻¹' {b}) μ :=
      (@indep_iff_forall_indepSet Ω m₁ m₂ mΩ μ).mp hind _ _ (hφ_pre a) (hψ_pre b)
    rw [hind_ab.measure_inter_eq_mul]
    ring
  rw [hdouble, ← Finset.sum_mul_sum]
  have hlint_one : ∀ {m : MeasurableSpace Ω} (hm : m ≤ mΩ) (θ : @SimpleFunc Ω m ℝ≥0∞),
      ∫⁻ ω, (θ ω : ℝ≥0∞) ∂μ =
        ∑ c ∈ @SimpleFunc.range Ω ℝ≥0∞ m θ, c * μ (θ ⁻¹' {c}) := by
    intro m hm θ
    let rθ : Finset ℝ≥0∞ := @SimpleFunc.range Ω ℝ≥0∞ m θ
    have hθ_eq : (fun ω ↦ (θ ω : ℝ≥0∞)) =
        fun ω ↦ ∑ c ∈ rθ, (θ ⁻¹' {c}).indicator (fun _ ↦ c) ω := by
      ext ω
      have h1 : (θ ω : ℝ≥0∞) = ∑ c ∈ rθ, if c = θ ω then c else 0 := by
        rw [Finset.sum_ite_eq']; exact (ite_eq_left (@SimpleFunc.mem_range_self Ω ℝ≥0∞ m θ ω)).symm
      rw [h1]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      by_cases hc : c = θ ω <;> simp [hc, eq_comm]
    rw [hθ_eq, hlint_sum rθ _ fun c _ ↦
      measurable_const.indicator (hm _ (@SimpleFunc.measurableSet_preimage Ω ℝ≥0∞ m θ {c}))]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [@lintegral_indicator_const Ω mΩ μ _
      (hm _ (@SimpleFunc.measurableSet_preimage Ω ℝ≥0∞ m θ {c})), mul_comm]
  rw [hlint_one hm₁ φ, hlint_one hm₂ ψ]

private lemma lintegral_mul_eq_of_indep_measurable {Ω : Type*} {mΩ m₁ m₂ : MeasurableSpace Ω}
    (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ)
    {μ : @Measure Ω mΩ} (hind : @Indep Ω m₁ m₂ mΩ μ) {F G : Ω → ℝ≥0∞}
    (hF : Measurable[m₁] F) (hG : Measurable[m₂] G) :
    ∫⁻ ω, F ω * G ω ∂μ = (∫⁻ ω, F ω ∂μ) * (∫⁻ ω, G ω ∂μ) := by
  let φ : ℕ → @SimpleFunc Ω m₁ ℝ≥0∞ := fun n ↦ @SimpleFunc.eapprox Ω m₁ F n
  let ψ : ℕ → @SimpleFunc Ω m₂ ℝ≥0∞ := fun n ↦ @SimpleFunc.eapprox Ω m₂ G n
  have hφ_meas : ∀ n, Measurable[mΩ] (fun ω ↦ (φ n ω : ℝ≥0∞)) := fun n ↦
    (@SimpleFunc.measurable Ω ℝ≥0∞ m₁ _ (φ n)).mono hm₁ le_rfl
  have hψ_meas : ∀ n, Measurable[mΩ] (fun ω ↦ (ψ n ω : ℝ≥0∞)) := fun n ↦
    (@SimpleFunc.measurable Ω ℝ≥0∞ m₂ _ (ψ n)).mono hm₂ le_rfl
  have hφ_mono : Monotone φ := fun i j hij ω ↦ @SimpleFunc.monotone_eapprox Ω m₁ F i j hij ω
  have hψ_mono : Monotone ψ := fun i j hij ω ↦ @SimpleFunc.monotone_eapprox Ω m₂ G i j hij ω
  have hφ_sup : ∀ ω, (⨆ n, (φ n ω : ℝ≥0∞)) = F ω := fun ω ↦
    @SimpleFunc.iSup_eapprox_apply Ω m₁ F hF ω
  have hψ_sup : ∀ ω, (⨆ n, (ψ n ω : ℝ≥0∞)) = G ω := fun ω ↦
    @SimpleFunc.iSup_eapprox_apply Ω m₂ G hG ω
  have hprod_sup : (fun ω ↦ F ω * G ω) = fun ω ↦ ⨆ n, (φ n ω : ℝ≥0∞) * (ψ n ω : ℝ≥0∞) := by
    ext ω; rw [← hφ_sup ω, ← hψ_sup ω, ENNReal.iSup_mul]
    refine le_antisymm (iSup_le fun i ↦ ?_) (iSup_le fun n ↦ ?_)
    · rw [ENNReal.mul_iSup]
      refine iSup_le fun j ↦ ?_
      exact le_iSup_of_le (max i j) (mul_le_mul' (hφ_mono (le_max_left i j) ω)
        (hψ_mono (le_max_right i j) ω))
    · exact le_iSup_of_le n (by
        rw [ENNReal.mul_iSup]
        exact le_iSup (fun j ↦ (φ n ω : ℝ≥0∞) * (ψ j ω : ℝ≥0∞)) n)
  have hprod_mono : Monotone (fun n ω ↦ (φ n ω : ℝ≥0∞) * (ψ n ω : ℝ≥0∞)) :=
    fun i j hij ω ↦ mul_le_mul' (hφ_mono hij ω) (hψ_mono hij ω)
  have hprod_meas : ∀ n, Measurable[mΩ] (fun ω ↦ (φ n ω : ℝ≥0∞) * (ψ n ω : ℝ≥0∞)) := fun n ↦ by
    let _ : MeasurableSpace Ω := mΩ
    exact (hφ_meas n).mul (hψ_meas n)
  rw [hprod_sup, lintegral_iSup hprod_meas hprod_mono]
  simp_rw [lintegral_simpleFunc_mul_of_indep hm₁ hm₂ hind]
  have hlim_φ : Monotone (fun n ↦ ∫⁻ ω, (φ n ω : ℝ≥0∞) ∂μ) :=
    fun i j hij ↦ lintegral_mono fun ω ↦ hφ_mono hij ω
  have hlim_ψ : Monotone (fun n ↦ ∫⁻ ω, (ψ n ω : ℝ≥0∞) ∂μ) :=
    fun i j hij ↦ lintegral_mono fun ω ↦ hψ_mono hij ω
  have hsup_φ : (⨆ n, ∫⁻ ω, (φ n ω : ℝ≥0∞) ∂μ) = ∫⁻ ω, F ω ∂μ := by
    rw [← lintegral_iSup hφ_meas hφ_mono]
    congr; ext ω; exact hφ_sup ω
  have hsup_ψ : (⨆ n, ∫⁻ ω, (ψ n ω : ℝ≥0∞) ∂μ) = ∫⁻ ω, G ω ∂μ := by
    rw [← lintegral_iSup hψ_meas hψ_mono]
    congr; ext ω; exact hψ_sup ω
  rw [← hsup_φ, ← hsup_ψ, ENNReal.iSup_mul]
  refine le_antisymm (iSup_le fun n ↦ ?_) (iSup_le fun i ↦ ?_)
  · exact le_iSup_of_le n (by
      rw [ENNReal.mul_iSup]
      exact le_iSup (fun j ↦ (∫⁻ ω, (φ n ω : ℝ≥0∞) ∂μ) * ∫⁻ ω, (ψ j ω : ℝ≥0∞) ∂μ) n)
  · rw [ENNReal.mul_iSup]
    refine iSup_le fun j ↦ le_iSup_of_le (max i j) ?_
    exact mul_le_mul' (hlim_φ (le_max_left i j)) (hlim_ψ (le_max_right i j))

private lemma integral_mul_eq_of_indep_measurable {Ω : Type*} {mΩ m₁ m₂ : MeasurableSpace Ω}
    (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ)
    {μ : @Measure Ω mΩ} (hind : @Indep Ω m₁ m₂ mΩ μ) {f g : Ω → ℝ}
    (hf_meas : Measurable[m₁] f) (hg_meas : Measurable[m₂] g)
    (hf_nn : ∀ ω, 0 ≤ f ω) (hg_nn : ∀ ω, 0 ≤ g ω)
    (hf_int : Integrable (μ := μ) f) (hg_int : Integrable (μ := μ) g)
    (hfg_int : Integrable (μ := μ) (fun ω ↦ f ω * g ω)) :
    ∫ ω, f ω * g ω ∂μ = (∫ ω, f ω ∂μ) * (∫ ω, g ω ∂μ) := by
  let _ : MeasurableSpace Ω := mΩ
  have hF : Measurable[m₁] (fun ω ↦ ENNReal.ofReal (f ω)) :=
    ENNReal.measurable_ofReal.comp hf_meas
  have hG : Measurable[m₂] (fun ω ↦ ENNReal.ofReal (g ω)) :=
    ENNReal.measurable_ofReal.comp hg_meas
  have hlin := lintegral_mul_eq_of_indep_measurable hm₁ hm₂ hind hF hG
  have hprod_eq : (fun ω ↦ ENNReal.ofReal (f ω) * ENNReal.ofReal (g ω)) =
      fun ω ↦ ENNReal.ofReal (f ω * g ω) :=
    funext fun ω ↦ (ENNReal.ofReal_mul (hf_nn ω)).symm
  rw [hprod_eq,
    ← ofReal_integral_eq_lintegral_ofReal hfg_int
      (Eventually.of_forall fun ω ↦ mul_nonneg (hf_nn ω) (hg_nn ω)),
    ← ofReal_integral_eq_lintegral_ofReal hf_int (Eventually.of_forall hf_nn),
    ← ofReal_integral_eq_lintegral_ofReal hg_int (Eventually.of_forall hg_nn),
    ← ENNReal.ofReal_mul (integral_nonneg hf_nn)] at hlin
  have htr := congrArg ENNReal.toReal hlin
  rwa [ENNReal.toReal_ofReal (integral_nonneg fun ω ↦ mul_nonneg (hf_nn ω) (hg_nn ω)),
    ENNReal.toReal_ofReal (mul_nonneg (integral_nonneg hf_nn) (integral_nonneg hg_nn))] at htr

private lemma setLIntegral_toENNReal_eq_lintegral_mul_of_obsFiltration_postChangeTailSigma
    {𝓧 : Type*} [MeasurableSpace 𝓧] (P Q : Measure 𝓧) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (k : ℕ) {G : Set (ℕ → 𝓧)}
    (hG : MeasurableSet[obsFiltration 𝓧 (k - 1)] G) {τ : (ℕ → 𝓧) → WithTop ℕ}
    (hτ : Measurable[postChangeTailSigma 𝓧 k] τ) :
    ∫⁻ ω in G, ENat.toENNReal (τ ω) ∂changeLaw P Q k =
      (∫⁻ ω, ENat.toENNReal (τ ω) ∂changeLaw P Q k) * changeLaw P Q k G := by
  have hG_amb : MeasurableSet G := (obsFiltration 𝓧).le (k - 1) G hG
  have hτ_amb : Measurable τ := hτ.mono (postChangeTailSigma_le k) le_rfl
  have hE_meas : ∀ n : ℕ,
      MeasurableSet[postChangeTailSigma 𝓧 k] {ω : ℕ → 𝓧 | (n : WithTop ℕ) < τ ω} :=
    fun n ↦ hτ measurableSet_Ioi
  rw [lintegral_toENNReal_eq_tsum_measure_gt (changeLaw P Q k) hτ_amb,
    lintegral_toENNReal_eq_tsum_measure_gt ((changeLaw P Q k).restrict G) hτ_amb,
    ← ENNReal.tsum_mul_right]
  refine tsum_congr fun n ↦ ?_
  rw [Measure.restrict_apply' hG_amb]
  have hind : IndepSet G {ω : ℕ → 𝓧 | (n : WithTop ℕ) < τ ω} (changeLaw P Q k) :=
    (indep_iff_forall_indepSet (changeLaw P Q k)).mp
      (indep_obsFiltration_postChangeTailSigma P Q k) G _ hG (hE_meas n)
  exact (congrArg (changeLaw P Q k) (Set.inter_comm _ _)).trans
    (hind.measure_inter_eq_mul.trans (mul_comm _ _))

/-! ### 1. Single-Component Shiryaev–Roberts Betting Statistic -/

section SingleSR

/-- Single-parameter Shiryaev–Roberts betting statistic
`R_n^{(λ)}(ω) = ∑_{k=0}^{n-1} ∏_{i=k}^{n-1} L_λ(ω_i)` on `ℕ → Set.Icc (0 : ℝ) 1`, vanishing at
`n = 0`. -/
noncomputable def srStat (m lam : ℝ) (n : ℕ) (ω : ℕ → Set.Icc (0 : ℝ) 1) : ℝ :=
  ∑ k ∈ Finset.range n, ∏ i ∈ Finset.Ico k n, bettingFactor m lam (ω i)

/-- Definitional formula for `srStat`. -/
theorem srStat_def (m lam : ℝ) (n : ℕ) (ω : ℕ → Set.Icc (0 : ℝ) 1) :
    srStat m lam n ω =
      ∑ k ∈ Finset.range n, ∏ i ∈ Finset.Ico k n, bettingFactor m lam (ω i) := by rfl

@[simp, grind =]
theorem srStat_zero (m lam : ℝ) (ω : ℕ → Set.Icc (0 : ℝ) 1) : srStat m lam 0 ω = 0 := by
  simp [srStat_def]

/-- **One-step Shiryaev–Roberts recursion**: `R_{n+1}^{(λ)}(ω) = (1 + R_n^{(λ)}(ω)) L_λ(ω_n)`. -/
@[simp, grind =]
theorem srStat_succ (m lam : ℝ) (n : ℕ) (ω : ℕ → Set.Icc (0 : ℝ) 1) :
    srStat m lam (n + 1) ω = (1 + srStat m lam n ω) * bettingFactor m lam (ω n) := by
  rw [srStat_def, Finset.sum_range_succ, srStat_def]
  have hterm : ∀ k ∈ Finset.range n,
      (∏ i ∈ Finset.Ico k (n + 1), bettingFactor m lam (ω i)) =
        (∏ i ∈ Finset.Ico k n, bettingFactor m lam (ω i)) * bettingFactor m lam (ω n) := by
    intro k hk
    rw [Finset.prod_Ico_succ_top (Finset.mem_range.mp hk).le]
  have hlast : (∏ i ∈ Finset.Ico n (n + 1), bettingFactor m lam (ω i)) =
      bettingFactor m lam (ω n) := by
    rw [Nat.Ico_succ_singleton, Finset.prod_singleton]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, hlast]
  ring

/-- Identification of `srStat m lam n ω` with the canonical zero-head-start Shiryaev–Roberts
process `shiryaevRobertsProcess` from `PaperLib`. -/
theorem srStat_eq_shiryaevRobertsProcess (m lam : ℝ) (n : ℕ) (ω : ℕ → Set.Icc (0 : ℝ) 1) :
    srStat m lam n ω =
      shiryaevRobertsProcess (fun i ω' ↦ bettingFactor m lam (ω' i)) 0 n ω := by
  rw [srStat_def, shiryaevRobertsProcess_zero_headStart_eq_sum_prod_Ico]

/-- Nonnegativity of `srStat m lam n ω` for `0 < m` and `lam ∈ [0, 1]`. -/
theorem srStat_nonneg {m lam : ℝ} (hm : 0 < m) (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (n : ℕ)
    (ω : ℕ → Set.Icc (0 : ℝ) 1) : 0 ≤ srStat m lam n ω := by
  rw [srStat_def]
  exact Finset.sum_nonneg fun k _ ↦
    Finset.prod_nonneg fun i _ ↦ bettingFactor_nonneg hm hlam (ω i)

/-- Uniform deterministic upper bound on `srStat m lam n ω` for `m ∈ (0, 1)` and `lam ∈ [0, 1]`. -/
theorem srStat_le_geom_sum {m lam : ℝ} (hm : m ∈ Set.Ioo (0 : ℝ) 1) (hlam : lam ∈ Set.Icc (0 : ℝ) 1)
    (n : ℕ) (ω : ℕ → Set.Icc (0 : ℝ) 1) :
    srStat m lam n ω ≤ ∑ k ∈ Finset.range n, (1 / m) ^ (n - k) := by
  rw [srStat_def]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  calc ∏ i ∈ Finset.Ico k n, bettingFactor m lam (ω i)
      ≤ ∏ _i ∈ Finset.Ico k n, (1 / m) := by
        refine Finset.induction_on (Finset.Ico k n) (by simp) fun a s ha ih ↦ ?_
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (bettingFactor_le_one_div hm hlam (ω a)) ih
          (Finset.prod_nonneg fun i _ ↦ bettingFactor_nonneg hm.1 hlam (ω i))
          (one_div_nonneg.mpr hm.1.le)
    _ = (1 / m) ^ (n - k) := by simp

/-- **Single-summand post-change product lower bound**: for any 1-indexed change time `k` and
post-change horizon `1 ≤ t`, `srStat m lam (k - 1 + t) ω` dominates the post-change product
`∏ j ∈ Finset.range t, bettingFactor m lam (ω (k - 1 + j))`. -/
theorem prod_bettingFactor_le_srStat {m lam : ℝ} (hm : 0 < m) (hlam : lam ∈ Set.Icc (0 : ℝ) 1)
    (k : ℕ) {t : ℕ} (ht : 1 ≤ t) (ω : ℕ → Set.Icc (0 : ℝ) 1) :
    (∏ j ∈ Finset.range t, bettingFactor m lam (ω (k - 1 + j))) ≤
      srStat m lam (k - 1 + t) ω := by
  have hprod_eq : (∏ j ∈ Finset.range t, bettingFactor m lam (ω (k - 1 + j))) =
      ∏ i ∈ Finset.Ico (k - 1) (k - 1 + t), bettingFactor m lam (ω i) := by
    refine Finset.prod_bij (fun j _ ↦ k - 1 + j)
      (fun j hj ↦ Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _,
        Nat.add_lt_add_left (Finset.mem_range.mp hj) _⟩)
      (fun _ _ _ _ h ↦ Nat.add_left_cancel h)
      (fun i hi ↦ ?_)
      (fun _ _ ↦ rfl)
    obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.mp hi
    exact ⟨i - (k - 1), Finset.mem_range.mpr (by omega), Nat.add_sub_of_le hi1⟩
  rw [hprod_eq, srStat_def]
  exact Finset.single_le_sum
    (f := fun r ↦ ∏ i ∈ Finset.Ico r (k - 1 + t), bettingFactor m lam (ω i))
    (fun r _ ↦ Finset.prod_nonneg fun i _ ↦ bettingFactor_nonneg hm hlam (ω i))
    (Finset.mem_range.mpr (show k - 1 < k - 1 + t by omega))

/-- `srStat m lam n` is measurable with respect to `obsFiltration (Set.Icc (0 : ℝ) 1) n`. -/
theorem measurable_srStat (m lam : ℝ) (n : ℕ) :
    Measurable[obsFiltration (Set.Icc (0 : ℝ) 1) n] (srStat m lam n) := by
  induction n with
  | zero =>
    have h0 : srStat m lam 0 = fun _ ↦ 0 := funext (srStat_zero m lam)
    rw [h0]; exact measurable_const
  | succ n ih =>
    have hsucc : srStat m lam (n + 1) =
        fun ω ↦ (1 + srStat m lam n ω) * bettingFactor m lam (ω n) := funext (srStat_succ m lam n)
    rw [hsucc]
    refine Measurable.mul ?_ ((measurable_bettingFactor m lam).comp
      (measurable_obsFiltration_succ n))
    exact measurable_const.add (ih.mono ((obsFiltration (Set.Icc (0 : ℝ) 1)).mono (Nat.le_succ n))
      le_rfl)

/-- Under `noChangeLaw P` for `P ∈ preChangeBoundedMean m`, the shifted SR process
`n ↦ srStat m lam n ω - n` is an `obsFiltration`-supermartingale. -/
theorem supermartingale_srStat_sub_natCast {m lam : ℝ} (hm : m ∈ Set.Ioo (0 : ℝ) 1)
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) {P : Measure (Set.Icc (0 : ℝ) 1)}
    (hP : P ∈ preChangeBoundedMean m) :
    Supermartingale (fun n ω ↦ srStat m lam n ω - (n : ℝ))
      (obsFiltration (Set.Icc (0 : ℝ) 1)) (noChangeLaw P) := by
  obtain ⟨hPprob, _⟩ := mem_preChangeBoundedMean_iff.mp hP
  let ℱ := obsFiltration (Set.Icc (0 : ℝ) 1)
  let μ := noChangeLaw P
  have hadp : StronglyAdapted ℱ (fun n ω ↦ srStat m lam n ω - (n : ℝ)) := fun n ↦
    ((measurable_srStat m lam n).sub measurable_const).stronglyMeasurable
  have hint_sr : ∀ n, Integrable (srStat m lam n) μ := fun n ↦
    Integrable.of_bound ((measurable_srStat m lam n).mono (ℱ.le n) le_rfl).aestronglyMeasurable
      (∑ k ∈ Finset.range n, (1 / m) ^ (n - k)) (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (srStat_nonneg hm.1 hlam n ω)]
        exact srStat_le_geom_sum hm hlam n ω)
  have hint : ∀ n, Integrable (fun ω ↦ srStat m lam n ω - (n : ℝ)) μ := fun n ↦
    (hint_sr n).sub (integrable_const _)
  refine supermartingale_of_setIntegral_succ_le hadp hint fun n s hs ↦ ?_
  have hs_amb : MeasurableSet s := ℱ.le n s hs
  have hset_eq : ∫ ω in s, srStat m lam (n + 1) ω ∂μ =
      (∫ ω in s, (1 + srStat m lam n ω) ∂μ) * ∫ x, bettingFactor m lam x ∂P := by
    let coordSig : ℕ → MeasurableSpace (ℕ → Set.Icc (0 : ℝ) 1) :=
      fun i ↦ MeasurableSpace.comap (fun ω ↦ ω i) inferInstance
    have hm_le : ∀ i, coordSig i ≤ (inferInstance : MeasurableSpace (ℕ → Set.Icc (0 : ℝ) 1)) :=
      fun i ↦ (measurable_pi_apply i).comap_le
    have hind_iSup := indep_iSup_of_disjoint (S := Set.Iio n) (T := {n})
      hm_le (iIndepFun_coord_noChangeLaw P)
      (Set.disjoint_left.mpr fun i hi1 hi2 ↦ by
        simp only [Set.mem_Iio, Set.mem_singleton_iff] at hi1 hi2; omega)
    have hind_m : Indep (ℱ n) (coordSig n) (noChangeLaw P) :=
      indep_of_indep_of_le hind_iSup (by rw [obsFiltration_apply]; rfl) (by rw [iSup_singleton])
    have hint_g : Integrable (fun ω : ℕ → Set.Icc (0 : ℝ) 1 ↦ bettingFactor m lam (ω n))
        (noChangeLaw P) := by
      have hmap_int : Integrable (bettingFactor m lam) ((noChangeLaw P).map (fun ω ↦ ω n)) := by
        rw [map_coord_noChangeLaw]; exact integrable_bettingFactor P m lam
      exact hmap_int.comp_measurable (measurable_pi_apply n)
    have hsucc_fn : srStat m lam (n + 1) =
        fun ω ↦ (1 + srStat m lam n ω) * bettingFactor m lam (ω n) := funext (srStat_succ m lam n)
    have hf_meas : Measurable[ℱ n] (s.indicator fun ω' ↦ 1 + srStat m lam n ω') := by
      let _ : MeasurableSpace (ℕ → Set.Icc (0 : ℝ) 1) := ℱ n
      exact (measurable_const.add (measurable_srStat m lam n)).indicator hs
    have hg_meas :
        Measurable[coordSig n] (fun ω : ℕ → Set.Icc (0 : ℝ) 1 ↦ bettingFactor m lam (ω n)) :=
      (measurable_bettingFactor m lam).comp
        (comap_measurable (fun ω : ℕ → Set.Icc (0 : ℝ) 1 ↦ ω n))
    have hmul_eq :
        ∫ ω, s.indicator (fun ω' ↦ 1 + srStat m lam n ω') ω * bettingFactor m lam (ω n) ∂μ =
          (∫ ω, s.indicator (fun ω' ↦ 1 + srStat m lam n ω') ω ∂μ) *
            ∫ ω, bettingFactor m lam (ω n) ∂μ :=
      integral_mul_eq_of_indep_measurable (ℱ.le n) (hm_le n) hind_m hf_meas hg_meas
        (fun ω ↦ Set.indicator_nonneg (fun ω' _ ↦ by linarith [srStat_nonneg hm.1 hlam n ω']) ω)
        (fun ω ↦ bettingFactor_nonneg hm.1 hlam (ω n))
        (((integrable_const 1).add (hint_sr n)).indicator hs_amb)
        hint_g
        ((hint_sr (n + 1)).indicator hs_amb |>.congr (Eventually.of_forall fun ω ↦ by
          by_cases hω : ω ∈ s <;> simp [hω, srStat_succ]))
    rw [← integral_indicator hs_amb, ← integral_indicator hs_amb,
      integral_congr_ae (Eventually.of_forall fun ω ↦ by
        change s.indicator (srStat m lam (n + 1)) ω =
          s.indicator (fun ω' ↦ 1 + srStat m lam n ω') ω * bettingFactor m lam (ω n)
        by_cases hω : ω ∈ s <;> simp [hω, srStat_succ]), hmul_eq]
    congr 1
    rw [← integral_map (measurable_pi_apply n).aemeasurable
      (measurable_bettingFactor m lam).aestronglyMeasurable, map_coord_noChangeLaw]
  have heg_le : ∫ x, bettingFactor m lam x ∂P ≤ 1 :=
    (isEVariable_bettingFactor hm hlam hP).integral_le_one
  have hf_nonneg : 0 ≤ ∫ ω in s, (1 + srStat m lam n ω) ∂μ :=
    setIntegral_nonneg hs_amb fun ω _ ↦ by linarith [srStat_nonneg hm.1 hlam n ω]
  have hsr_step : ∫ ω in s, srStat m lam (n + 1) ω ∂μ ≤
      μ.real s + ∫ ω in s, srStat m lam n ω ∂μ := by
    calc ∫ ω in s, srStat m lam (n + 1) ω ∂μ
        = (∫ ω in s, (1 + srStat m lam n ω) ∂μ) * ∫ x, bettingFactor m lam x ∂P := hset_eq
      _ ≤ (∫ ω in s, (1 + srStat m lam n ω) ∂μ) * 1 :=
          mul_le_mul_of_nonneg_left heg_le hf_nonneg
      _ = ∫ ω in s, ((1 : ℝ) + srStat m lam n ω) ∂μ := mul_one _
      _ = μ.real s + ∫ ω in s, srStat m lam n ω ∂μ := by
          rw [integral_add (integrable_const (1 : ℝ)).integrableOn (hint_sr n).integrableOn,
            setIntegral_const, smul_eq_mul, mul_one]
  rw [integral_sub (hint_sr (n + 1)).integrableOn (integrable_const _).integrableOn,
    integral_sub (hint_sr n).integrableOn (integrable_const _).integrableOn,
    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, Nat.cast_succ]
  linarith

end SingleSR

/-! ### 2. Countable Mixture Shiryaev–Roberts Statistic and Bounded-Mean Detector -/

section MixtureDetector

/-- Countable mixture Shiryaev–Roberts statistic `M_n(ω) = ∑' i : ι, w i * R_n^{(λ_i)}(ω)`. -/
noncomputable def mixtureSRStat {ι : Type*} (m : ℝ) (lam w : ι → ℝ) (n : ℕ)
    (ω : ℕ → Set.Icc (0 : ℝ) 1) : ℝ :=
  ∑' i : ι, w i * srStat m (lam i) n ω

/-- Definitional formula for `mixtureSRStat`. -/
theorem mixtureSRStat_def {ι : Type*} (m : ℝ) (lam w : ι → ℝ) (n : ℕ)
    (ω : ℕ → Set.Icc (0 : ℝ) 1) :
    mixtureSRStat m lam w n ω = ∑' i : ι, w i * srStat m (lam i) n ω := by rfl

@[simp, grind =]
theorem mixtureSRStat_zero {ι : Type*} (m : ℝ) (lam w : ι → ℝ) (ω : ℕ → Set.Icc (0 : ℝ) 1) :
    mixtureSRStat m lam w 0 ω = 0 := by
  simp [mixtureSRStat_def]

/-- Summability of the weighted Shiryaev–Roberts series `i ↦ w i * srStat m (lam i) n ω` whenever
`m ∈ (0, 1)`, `lam i ∈ [0, 1]`, `0 ≤ w i`, and `Summable w`. -/
theorem summable_mul_srStat {ι : Type*} {m : ℝ} (hm : m ∈ Set.Ioo (0 : ℝ) 1) {lam w : ι → ℝ}
    (hlam : ∀ i, lam i ∈ Set.Icc (0 : ℝ) 1) (hw_nonneg : ∀ i, 0 ≤ w i) (hw_sum : Summable w)
    (n : ℕ) (ω : ℕ → Set.Icc (0 : ℝ) 1) :
    Summable (fun i : ι ↦ w i * srStat m (lam i) n ω) := by
  let C : ℝ := ∑ k ∈ Finset.range n, (1 / m) ^ (n - k)
  refine Summable.of_nonneg_of_le
    (fun i ↦ mul_nonneg (hw_nonneg i) (srStat_nonneg hm.1 (hlam i) n ω))
    (fun i ↦ mul_le_mul_of_nonneg_left (srStat_le_geom_sum hm (hlam i) n ω) (hw_nonneg i))
    (hw_sum.mul_right C)

/-- Nonnegativity of `mixtureSRStat m lam w n ω`. -/
theorem mixtureSRStat_nonneg {ι : Type*} {m : ℝ} (hm : 0 < m) {lam w : ι → ℝ}
    (hlam : ∀ i, lam i ∈ Set.Icc (0 : ℝ) 1) (hw_nonneg : ∀ i, 0 ≤ w i) (n : ℕ)
    (ω : ℕ → Set.Icc (0 : ℝ) 1) : 0 ≤ mixtureSRStat m lam w n ω :=
  tsum_nonneg fun i ↦ mul_nonneg (hw_nonneg i) (srStat_nonneg hm (hlam i) n ω)

/-- Uniform deterministic upper bound on `mixtureSRStat m lam w n ω` when `HasSum w 1`. -/
theorem mixtureSRStat_le_geom_sum {ι : Type*} {m : ℝ} (hm : m ∈ Set.Ioo (0 : ℝ) 1) {lam w : ι → ℝ}
    (hlam : ∀ i, lam i ∈ Set.Icc (0 : ℝ) 1) (hw_nonneg : ∀ i, 0 ≤ w i) (hw_one : HasSum w 1)
    (n : ℕ) (ω : ℕ → Set.Icc (0 : ℝ) 1) :
    mixtureSRStat m lam w n ω ≤ ∑ k ∈ Finset.range n, (1 / m) ^ (n - k) := by
  let C : ℝ := ∑ k ∈ Finset.range n, (1 / m) ^ (n - k)
  calc mixtureSRStat m lam w n ω
      ≤ ∑' i : ι, w i * C :=
        (summable_mul_srStat hm hlam hw_nonneg hw_one.summable n ω).tsum_le_tsum
          (fun i ↦ mul_le_mul_of_nonneg_left (srStat_le_geom_sum hm (hlam i) n ω) (hw_nonneg i))
          (hw_one.summable.mul_right C)
    _ = (∑' i : ι, w i) * C := tsum_mul_right
    _ = C := by rw [hw_one.tsum_eq, one_mul]

/-- **Component domination**: for any single index `i₀ : ι`, `mixtureSRStat m lam w n ω`
dominates `w i₀ * srStat m (lam i₀) n ω`. -/
theorem mul_srStat_le_mixtureSRStat {ι : Type*} {m : ℝ} (hm : m ∈ Set.Ioo (0 : ℝ) 1)
    {lam w : ι → ℝ} (hlam : ∀ i, lam i ∈ Set.Icc (0 : ℝ) 1) (hw_nonneg : ∀ i, 0 ≤ w i)
    (hw_sum : Summable w) (i₀ : ι) (n : ℕ) (ω : ℕ → Set.Icc (0 : ℝ) 1) :
    w i₀ * srStat m (lam i₀) n ω ≤ mixtureSRStat m lam w n ω :=
  (summable_mul_srStat hm hlam hw_nonneg hw_sum n ω).le_tsum i₀
    fun i _ ↦ mul_nonneg (hw_nonneg i) (srStat_nonneg hm.1 (hlam i) n ω)

/-- For countable `ι`, `mixtureSRStat m lam w n` is measurable with respect to
`obsFiltration (Set.Icc (0 : ℝ) 1) n`. -/
theorem measurable_mixtureSRStat {ι : Type*} [Countable ι] (m : ℝ) (lam w : ι → ℝ) (n : ℕ) :
    Measurable[obsFiltration (Set.Icc (0 : ℝ) 1) n] (mixtureSRStat m lam w n) := by
  let _ : MeasurableSpace (ℕ → Set.Icc (0 : ℝ) 1) := obsFiltration (Set.Icc (0 : ℝ) 1) n
  exact Measurable.tsum fun i ↦ measurable_const.mul (measurable_srStat m (lam i) n)

/-- Under `noChangeLaw P` for `P ∈ preChangeBoundedMean m`, the shifted mixture SR process
`n ↦ mixtureSRStat m lam w n ω - n` is an `obsFiltration`-supermartingale. -/
theorem supermartingale_mixtureSRStat_sub_natCast {ι : Type*} [Countable ι] {m : ℝ}
    (hm : m ∈ Set.Ioo (0 : ℝ) 1) {lam w : ι → ℝ} (hlam : ∀ i, lam i ∈ Set.Icc (0 : ℝ) 1)
    (hw_nonneg : ∀ i, 0 ≤ w i) (hw_one : HasSum w 1) {P : Measure (Set.Icc (0 : ℝ) 1)}
    (hP : P ∈ preChangeBoundedMean m) :
    Supermartingale (fun n ω ↦ mixtureSRStat m lam w n ω - (n : ℝ))
      (obsFiltration (Set.Icc (0 : ℝ) 1)) (noChangeLaw P) := by
  obtain ⟨hPprob, _⟩ := mem_preChangeBoundedMean_iff.mp hP
  let ℱ := obsFiltration (Set.Icc (0 : ℝ) 1)
  let μ := noChangeLaw P
  let C : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.range n, (1 / m) ^ (n - k)
  have hadp : StronglyAdapted ℱ (fun n ω ↦ mixtureSRStat m lam w n ω - (n : ℝ)) := fun n ↦
    ((measurable_mixtureSRStat m lam w n).sub measurable_const).stronglyMeasurable
  have hint_mix : ∀ n, Integrable (mixtureSRStat m lam w n) μ := fun n ↦
    Integrable.of_bound
      ((measurable_mixtureSRStat m lam w n).mono (ℱ.le n) le_rfl).aestronglyMeasurable
      (C n) (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (mixtureSRStat_nonneg hm.1 hlam hw_nonneg n ω)]
        exact mixtureSRStat_le_geom_sum hm hlam hw_nonneg hw_one n ω)
  have hint : ∀ n, Integrable (fun ω ↦ mixtureSRStat m lam w n ω - (n : ℝ)) μ := fun n ↦
    (hint_mix n).sub (integrable_const _)
  refine supermartingale_of_setIntegral_succ_le hadp hint fun n s hs ↦ ?_
  have hs_amb : MeasurableSet s := ℱ.le n s hs
  have hint_sr (k : ℕ) (i : ι) : Integrable (srStat m (lam i) k) μ :=
    Integrable.of_bound
      ((measurable_srStat m (lam i) k).mono (ℱ.le k) le_rfl).aestronglyMeasurable
      (C k) (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (srStat_nonneg hm.1 (hlam i) k ω)]
        exact srStat_le_geom_sum hm (hlam i) k ω)
  have henorm_bound (k : ℕ) :
      ∑' i : ι, ∫⁻ ω in s, ‖w i * srStat m (lam i) k ω‖ₑ ∂μ ≠ ∞ := by
    have hinv_pos : 0 < 1 / m := one_div_pos.mpr hm.1
    have hC_nn : 0 ≤ C k := Finset.sum_nonneg fun _ _ ↦ by positivity
    have hterm_le_enorm : ∀ i : ι,
        (∫⁻ ω in s, ‖w i * srStat m (lam i) k ω‖ₑ ∂μ) ≤
          ENNReal.ofReal (w i * C k) * μ s := fun i ↦ by
      calc ∫⁻ ω in s, ‖w i * srStat m (lam i) k ω‖ₑ ∂μ
          ≤ ∫⁻ _ in s, ENNReal.ofReal (w i * C k) ∂μ := by
            refine setLIntegral_mono' hs_amb fun ω _ ↦ ?_
            rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg
              (mul_nonneg (hw_nonneg i) (srStat_nonneg hm.1 (hlam i) k ω))]
            exact ENNReal.ofReal_le_ofReal
              (mul_le_mul_of_nonneg_left (srStat_le_geom_sum hm (hlam i) k ω) (hw_nonneg i))
        _ = ENNReal.ofReal (w i * C k) * μ s := setLIntegral_const s _
    have hsum_ofReal : ∑' i : ι, ENNReal.ofReal (w i * C k) = ENNReal.ofReal (C k) := by
      have hwC : HasSum (fun i : ι ↦ w i * C k) (1 * C k) := hw_one.mul_right (C k)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ mul_nonneg (hw_nonneg i) hC_nn) hwC.summable,
        hwC.tsum_eq, one_mul]
    have hlt : (∑' i : ι, ∫⁻ ω in s, ‖w i * srStat m (lam i) k ω‖ₑ ∂μ) < ∞ :=
      calc ∑' i : ι, ∫⁻ ω in s, ‖w i * srStat m (lam i) k ω‖ₑ ∂μ
          ≤ ∑' i : ι, ENNReal.ofReal (w i * C k) * μ s := tsum_le_tsum hterm_le_enorm
        _ = (∑' i : ι, ENNReal.ofReal (w i * C k)) * μ s := ENNReal.tsum_mul_right
        _ = ENNReal.ofReal (C k) * μ s := by rw [hsum_ofReal]
        _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ s)
    exact hlt.ne
  have htsum_eq (k : ℕ) : ∫ ω in s, mixtureSRStat m lam w k ω ∂μ =
      ∑' i : ι, w i * ∫ ω in s, srStat m (lam i) k ω ∂μ := by
    simp_rw [mixtureSRStat_def]
    rw [integral_tsum (fun i ↦ ((hint_sr k i).const_mul (w i)).integrableOn.aestronglyMeasurable)
      (henorm_bound k)]
    exact tsum_congr fun i ↦ integral_const_mul (w i) _
  have hterm_le (i : ι) :
      w i * ∫ ω in s, srStat m (lam i) (n + 1) ω ∂μ ≤
        w i * (μ.real s + ∫ ω in s, srStat m (lam i) n ω ∂μ) := by
    refine mul_le_mul_of_nonneg_left ?_ (hw_nonneg i)
    have hsup_i := (supermartingale_srStat_sub_natCast hm (hlam i) hP).setIntegral_le
      (Nat.le_succ n) hs
    rw [integral_sub (hint_sr (n + 1) i).integrableOn (integrable_const _).integrableOn,
      integral_sub (hint_sr n i).integrableOn (integrable_const _).integrableOn,
      setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, Nat.cast_succ] at hsup_i
    linarith
  have hsum_lhs : Summable (fun i : ι ↦ w i * ∫ ω in s, srStat m (lam i) (n + 1) ω ∂μ) :=
    Summable.of_nonneg_of_le
      (fun i ↦ mul_nonneg (hw_nonneg i)
        (setIntegral_nonneg hs_amb fun ω _ ↦ srStat_nonneg hm.1 (hlam i) (n + 1) ω))
      (fun i ↦ mul_le_mul_of_nonneg_left (by
        calc ∫ ω in s, srStat m (lam i) (n + 1) ω ∂μ
            ≤ ∫ _, C (n + 1) ∂μ.restrict s :=
              integral_mono (hint_sr (n + 1) i).integrableOn (integrable_const _) fun ω ↦
                srStat_le_geom_sum hm (hlam i) (n + 1) ω
          _ = C (n + 1) * (μ.restrict s).real Set.univ := by
              rw [integral_const, smul_eq_mul, mul_comm])
        (hw_nonneg i))
      (hw_one.summable.mul_right (C (n + 1) * (μ.restrict s).real Set.univ))
  have hsum_rhs_core : Summable (fun i : ι ↦ w i * ∫ ω in s, srStat m (lam i) n ω ∂μ) :=
    Summable.of_nonneg_of_le
      (fun i ↦ mul_nonneg (hw_nonneg i)
        (setIntegral_nonneg hs_amb fun ω _ ↦ srStat_nonneg hm.1 (hlam i) n ω))
      (fun i ↦ mul_le_mul_of_nonneg_left (by
        calc ∫ ω in s, srStat m (lam i) n ω ∂μ
            ≤ ∫ _, C n ∂μ.restrict s :=
              integral_mono (hint_sr n i).integrableOn (integrable_const _) fun ω ↦
                srStat_le_geom_sum hm (hlam i) n ω
          _ = C n * (μ.restrict s).real Set.univ := by rw [integral_const, smul_eq_mul, mul_comm])
        (hw_nonneg i))
      (hw_one.summable.mul_right (C n * (μ.restrict s).real Set.univ))
  have hsum_rhs : Summable (fun i : ι ↦ w i * (μ.real s + ∫ ω in s, srStat m (lam i) n ω ∂μ)) := by
    simp_rw [mul_add]
    exact (hw_one.summable.mul_right (μ.real s)).add hsum_rhs_core
  have hmix_step : ∫ ω in s, mixtureSRStat m lam w (n + 1) ω ∂μ ≤
      μ.real s + ∫ ω in s, mixtureSRStat m lam w n ω ∂μ := by
    rw [htsum_eq (n + 1), htsum_eq n]
    calc ∑' i : ι, w i * ∫ ω in s, srStat m (lam i) (n + 1) ω ∂μ
        ≤ ∑' i : ι, w i * (μ.real s + ∫ ω in s, srStat m (lam i) n ω ∂μ) :=
          hsum_lhs.tsum_le_tsum hterm_le hsum_rhs
      _ = (∑' i : ι, w i) * μ.real s + ∑' i : ι, w i * ∫ ω in s, srStat m (lam i) n ω ∂μ := by
          simp_rw [mul_add]
          rw [Summable.tsum_add (hw_one.summable.mul_right (μ.real s)) hsum_rhs_core,
            tsum_mul_right]
      _ = μ.real s + ∑' i : ι, w i * ∫ ω in s, srStat m (lam i) n ω ∂μ := by
          rw [hw_one.tsum_eq, one_mul]
  rw [integral_sub (hint_mix (n + 1)).integrableOn (integrable_const _).integrableOn,
    integral_sub (hint_mix n).integrableOn (integrable_const _).integrableOn,
    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, Nat.cast_succ]
  linarith

/-- **Canonical e-detector property**: for `m ∈ (0, 1)`, `lam i ∈ [0, 1]`, `0 ≤ w i`,
`HasSum w 1`, and any `P ∈ preChangeBoundedMean m`, the mixture Shiryaev–Roberts process
`mixtureSRStat m lam w` is an e-detector (`IsEDetector`) with respect to
`obsFiltration (Set.Icc (0 : ℝ) 1)` and `noChangeLaw P`. -/
theorem isEDetector_mixtureSRStat {ι : Type*} [Countable ι] {m : ℝ}
    (hm : m ∈ Set.Ioo (0 : ℝ) 1) {lam w : ι → ℝ} (hlam : ∀ i, lam i ∈ Set.Icc (0 : ℝ) 1)
    (hw_nonneg : ∀ i, 0 ≤ w i) (hw_one : HasSum w 1) {P : Measure (Set.Icc (0 : ℝ) 1)}
    (hP : P ∈ preChangeBoundedMean m) :
    IsEDetector (mixtureSRStat m lam w) (obsFiltration (Set.Icc (0 : ℝ) 1)) (noChangeLaw P) := by
  obtain ⟨hPprob, _⟩ := mem_preChangeBoundedMean_iff.mp hP
  let ℱ := obsFiltration (Set.Icc (0 : ℝ) 1)
  let μ := noChangeLaw P
  let M := mixtureSRStat m lam w
  have hadp : StronglyAdapted ℱ M := fun n ↦
    (measurable_mixtureSRStat m lam w n).stronglyMeasurable
  have hnn : ∀ n, 0 ≤ᵐ[μ] M n := fun n ↦
    Eventually.of_forall fun ω ↦ mixtureSRStat_nonneg hm.1 hlam hw_nonneg n ω
  refine ⟨hadp, hnn, fun τ hτ ↦ ?_⟩
  by_cases htop : ∫⁻ ω, ENat.toENNReal (τ ω) ∂μ = ⊤
  · rw [htop]; exact le_top
  have hτ_ae_fin : ∀ᵐ ω ∂μ, τ ω ≠ ⊤ :=
    hτ.ae_ne_top_of_lintegral_toENNReal_ne_top htop
  have hind_ae :
      (fun ω ↦ ENNReal.ofReal ({ω' | τ ω' ≠ ⊤}.indicator (stoppedValue M τ) ω)) =ᵐ[μ]
        fun ω ↦ ENNReal.ofReal (stoppedValue M τ ω) := by
    filter_upwards [hτ_ae_fin] with ω hω
    rw [Set.indicator_of_mem hω]
  rw [lintegral_congr_ae hind_ae]
  have hsup : Supermartingale (fun n ω ↦ M n ω - (n : ℝ)) ℱ μ :=
    supermartingale_mixtureSRStat_sub_natCast hm hlam hw_nonneg hw_one hP
  have hN_bound : ∀ N : ℕ,
      ∫⁻ ω, ENNReal.ofReal (stoppedValue M (fun ω' ↦ min (τ ω') (N : WithTop ℕ)) ω) ∂μ ≤
        ∫⁻ ω, ENat.toENNReal (τ ω) ∂μ := by
    intro N
    let τN : (ℕ → Set.Icc (0 : ℝ) 1) → WithTop ℕ := fun ω ↦ min (τ ω) (N : WithTop ℕ)
    have hτN_stop : IsStoppingTime ℱ τN := hτ.min_const N
    have hτN_bdd : ∀ ω, τN ω ≤ (N : WithTop ℕ) := fun _ ↦ min_le_right _ _
    have host : ∫ ω, stoppedValue (fun n ω' ↦ M n ω' - (n : ℝ)) τN ω ∂μ ≤
        ∫ ω, (M 0 ω - ((0 : ℕ) : ℝ)) ∂μ :=
      hsup.expected_stoppedValue_le hτN_stop hτN_bdd
    have h0_eq : ∫ ω, (M 0 ω - ((0 : ℕ) : ℝ)) ∂μ = 0 := by
      have hzero : (fun ω ↦ M 0 ω - ((0 : ℕ) : ℝ)) = fun _ ↦ (0 : ℝ) :=
        funext fun ω ↦ by simp [M]
      rw [hzero, integral_const, smul_eq_mul, mul_zero]
    rw [h0_eq] at host
    have hM_int : Integrable (stoppedValue M τN) μ := by
      have hinv_pos : 0 < 1 / m := one_div_pos.mpr hm.1
      let C_max : ℝ := ∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range j, (1 / m) ^ (j - k)
      have hmeas_stop : Measurable (stoppedValue M τN) :=
        (measurable_stoppedValue hadp.isStronglyProgressive_of_discrete hτN_stop).mono
          hτN_stop.measurableSpace_le le_rfl
      refine Integrable.of_bound hmeas_stop.aestronglyMeasurable C_max
        (Eventually.of_forall fun ω ↦ ?_)
      have huntop_le : (τN ω).untopA ≤ N := WithTop.untopA_le (hτN_bdd ω)
      rw [stoppedValue, Real.norm_eq_abs,
        abs_of_nonneg (mixtureSRStat_nonneg hm.1 hlam hw_nonneg _ ω)]
      exact (mixtureSRStat_le_geom_sum hm hlam hw_nonneg hw_one _ ω).trans
        (Finset.single_le_sum
          (f := fun j ↦ ∑ k ∈ Finset.range j, (1 / m) ^ (j - k))
          (fun j _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le huntop_le)))
    obtain ⟨hτ_int, hτ_eq⟩ :=
      hτN_stop.integral_untopA_eq_toReal_lintegral_of_le (P := noChangeLaw P) hτN_bdd
    have hsub_eq : stoppedValue (fun n ω' ↦ M n ω' - (n : ℝ)) τN =
        fun ω ↦ stoppedValue M τN ω - ((τN ω).untopA : ℝ) := by rfl
    rw [hsub_eq, integral_sub hM_int hτ_int, hτ_eq] at host
    have hM_le_toReal : ∫ ω, stoppedValue M τN ω ∂μ ≤
        (∫⁻ ω, ENat.toENNReal (τN ω) ∂μ).toReal := by linarith
    have hτN_lt_top : ∫⁻ ω, ENat.toENNReal (τN ω) ∂μ < ⊤ := by
      calc ∫⁻ ω, ENat.toENNReal (τN ω) ∂μ
          ≤ ∫⁻ _, (N : ℝ≥0∞) ∂μ := lintegral_mono fun ω ↦ by
            rw [← ENat.toENNReal_coe N]; exact ENat.toENNReal_mono (hτN_bdd ω)
        _ = (N : ℝ≥0∞) := by simp
        _ < ⊤ := ENNReal.natCast_lt_top N
    calc ∫⁻ ω, ENNReal.ofReal (stoppedValue M τN ω) ∂μ
        = ENNReal.ofReal (∫ ω, stoppedValue M τN ω ∂μ) :=
          (ofReal_integral_eq_lintegral_ofReal hM_int
            (Eventually.of_forall fun ω ↦ mixtureSRStat_nonneg hm.1 hlam hw_nonneg _ ω)).symm
      _ ≤ ENNReal.ofReal (∫⁻ ω, ENat.toENNReal (τN ω) ∂μ).toReal :=
          ENNReal.ofReal_le_ofReal hM_le_toReal
      _ = ∫⁻ ω, ENat.toENNReal (τN ω) ∂μ := ENNReal.ofReal_toReal hτN_lt_top.ne
      _ ≤ ∫⁻ ω, ENat.toENNReal (τ ω) ∂μ :=
          lintegral_mono fun ω ↦ ENat.toENNReal_mono (min_le_left _ _)
  have hlim_ae : ∀ᵐ ω ∂μ,
      liminf (fun N : ℕ ↦ ENNReal.ofReal (stoppedValue M (fun ω' ↦ min (τ ω') (N : WithTop ℕ)) ω))
        atTop = ENNReal.ofReal (stoppedValue M τ ω) := by
    filter_upwards [ae_tendsto_stoppedValue_min_atTop M hτ_ae_fin] with ω hω
    exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hω).liminf_eq
  rw [← lintegral_congr_ae hlim_ae]
  have hmeas_N : ∀ N : ℕ, Measurable
      (fun ω ↦ ENNReal.ofReal (stoppedValue M (fun ω' ↦ min (τ ω') (N : WithTop ℕ)) ω)) :=
    fun N ↦
      ((measurable_stoppedValue hadp.isStronglyProgressive_of_discrete
        (hτ.min_const N)).mono
        ((hτ.min_const N).measurableSpace_le) le_rfl).ennreal_ofReal
  exact (lintegral_liminf_le hmeas_N).trans
    (liminf_le_of_frequently_le' (Frequently.of_forall hN_bound))

/-- Bounded-mean mixture Shiryaev–Roberts detector
`T_γ^{BM}(ω) = inf {n ≥ 1 : M_n(ω) ≥ γ}` on `ℕ → Set.Icc (0 : ℝ) 1`. -/
noncomputable def boundedMeanDetector {ι : Type*} (m : ℝ) (lam w : ι → ℝ) (γ : ℝ)
    (ω : ℕ → Set.Icc (0 : ℝ) 1) : WithTop ℕ :=
  hittingAfter (mixtureSRStat m lam w) (Set.Ici γ) 1 ω

/-- Definitional formula for `boundedMeanDetector`. -/
theorem boundedMeanDetector_def {ι : Type*} (m : ℝ) (lam w : ι → ℝ) (γ : ℝ)
    (ω : ℕ → Set.Icc (0 : ℝ) 1) :
    boundedMeanDetector m lam w γ ω =
      hittingAfter (mixtureSRStat m lam w) (Set.Ici γ) 1 ω := by rfl

/-- For `0 < γ`, `boundedMeanDetector m lam w γ` coincides with the canonical `PaperLib`
e-detector stopping time `eDetectorStoppingTime (mixtureSRStat m lam w) γ` since
`mixtureSRStat m lam w 0 ω = 0 < γ`. -/
theorem boundedMeanDetector_eq_eDetectorStoppingTime {ι : Type*} {m : ℝ} {lam w : ι → ℝ}
    {γ : ℝ} (hγ : 0 < γ) :
    boundedMeanDetector m lam w γ = eDetectorStoppingTime (mixtureSRStat m lam w) γ := by
  ext ω
  refine le_antisymm ?_ ?_
  · by_cases htop : eDetectorStoppingTime (mixtureSRStat m lam w) γ ω = ⊤
    · rw [htop]; exact le_top
    lift eDetectorStoppingTime (mixtureSRStat m lam w) γ ω to ℕ using htop with n hn
    have hn1 : 1 ≤ n := WithTop.coe_le_coe.mp
      (hn ▸ one_le_eDetectorStoppingTime_of_zero_lt (by simpa [mixtureSRStat_zero] using hγ))
    have hmem : γ ≤ mixtureSRStat m lam w n ω := by
      have hge := stoppedValue_ge_of_ne_top (M := mixtureSRStat m lam w) (B := γ) (ω := ω)
        (by rw [← hn]; exact WithTop.coe_ne_top)
      have huntop : (eDetectorStoppingTime (mixtureSRStat m lam w) γ ω).untopA = n := by
        rw [← hn]; rfl
      rwa [stoppedValue, huntop] at hge
    rw [boundedMeanDetector_def]
    exact hittingAfter_le_of_mem hn1 hmem
  · by_cases htop : boundedMeanDetector m lam w γ ω = ⊤
    · rw [htop]; exact le_top
    lift boundedMeanDetector m lam w γ ω to ℕ using htop with n hn
    have hmem : γ ≤ mixtureSRStat m lam w n ω := by
      have hge := hittingAfter_mem_set_of_ne_top (u := mixtureSRStat m lam w) (s := Set.Ici γ)
        (n := 1) (ω := ω) (by rw [← boundedMeanDetector_def, ← hn]; exact WithTop.coe_ne_top)
      have huntop : (hittingAfter (mixtureSRStat m lam w) (Set.Ici γ) 1 ω).untopA = n := by
        rw [← boundedMeanDetector_def, ← hn]; rfl
      change mixtureSRStat m lam w
        (hittingAfter (mixtureSRStat m lam w) (Set.Ici γ) 1 ω).untopA ω ∈ Set.Ici γ at hge
      rwa [huntop] at hge
    exact eDetectorStoppingTime_le_iff.mpr ⟨n, le_rfl, hmem⟩

/-- Every bounded-mean detector satisfies `1 ≤ boundedMeanDetector m lam w γ ω`. -/
theorem one_le_boundedMeanDetector {ι : Type*} (m : ℝ) (lam w : ι → ℝ) (γ : ℝ)
    (ω : ℕ → Set.Icc (0 : ℝ) 1) :
    (1 : WithTop ℕ) ≤ boundedMeanDetector m lam w γ ω := by
  rw [boundedMeanDetector_def]
  exact le_hittingAfter ω

/-- For countable `ι`, `boundedMeanDetector m lam w γ` is an
`obsFiltration (Set.Icc (0 : ℝ) 1)`-stopping time. -/
theorem isStoppingTime_boundedMeanDetector {ι : Type*} [Countable ι] (m : ℝ) (lam w : ι → ℝ)
    (γ : ℝ) :
    IsStoppingTime (obsFiltration (Set.Icc (0 : ℝ) 1)) (boundedMeanDetector m lam w γ) := by
  have heq : boundedMeanDetector m lam w γ = hittingAfter (mixtureSRStat m lam w) (Set.Ici γ) 1 :=
    funext (boundedMeanDetector_def m lam w γ)
  have hadp : StronglyAdapted (obsFiltration (Set.Icc (0 : ℝ) 1)) (mixtureSRStat m lam w) :=
    fun n ↦ (measurable_mixtureSRStat m lam w n).stronglyMeasurable
  rw [heq]
  exact hadp.adapted.isStoppingTime_hittingAfter measurableSet_Ici

/-- **ARL calibration under each pre-change law**: for `m ∈ (0, 1)`, `P ∈ preChangeBoundedMean m`,
and `γ : ℝ`, `ENNReal.ofReal γ ≤ expectedRunLength P (boundedMeanDetector m lam w γ)`. -/
theorem ofReal_le_expectedRunLength_boundedMeanDetector {ι : Type*} [Countable ι] {m : ℝ}
    (hm : m ∈ Set.Ioo (0 : ℝ) 1) {lam w : ι → ℝ} (hlam : ∀ i, lam i ∈ Set.Icc (0 : ℝ) 1)
    (hw_nonneg : ∀ i, 0 ≤ w i) (hw_one : HasSum w 1) {P : Measure (Set.Icc (0 : ℝ) 1)}
    (hP : P ∈ preChangeBoundedMean m) (γ : ℝ) :
    ENNReal.ofReal γ ≤ expectedRunLength P (boundedMeanDetector m lam w γ) := by
  by_cases hγ : γ ≤ 0
  · rw [ENNReal.ofReal_eq_zero.mpr hγ]; exact bot_le
  push Not at hγ
  obtain ⟨hPprob, _⟩ := mem_preChangeBoundedMean_iff.mp hP
  rw [expectedRunLength_def, boundedMeanDetector_eq_eDetectorStoppingTime hγ]
  exact (isEDetector_mixtureSRStat hm hlam hw_nonneg hw_one
    hP).ofReal_le_lintegral_eDetectorStoppingTime γ

/-- **Worst-case ARL calibration (`thm:bm-opt`, Statement 1)**: for `m ∈ (0, 1)`, `lam i ∈ [0, 1]`,
`0 ≤ w i`, `HasSum w 1`, and any `γ : ℝ`,
`ENNReal.ofReal γ ≤ worstCaseARL (preChangeBoundedMean m) (boundedMeanDetector m lam w γ)`. -/
theorem ofReal_le_worstCaseARL_boundedMeanDetector {ι : Type*} [Countable ι] {m : ℝ}
    (hm : m ∈ Set.Ioo (0 : ℝ) 1) {lam w : ι → ℝ} (hlam : ∀ i, lam i ∈ Set.Icc (0 : ℝ) 1)
    (hw_nonneg : ∀ i, 0 ≤ w i) (hw_one : HasSum w 1) (γ : ℝ) :
    ENNReal.ofReal γ ≤ worstCaseARL (preChangeBoundedMean m) (boundedMeanDetector m lam w γ) :=
  le_worstCaseARL_iff.mpr fun _ hP ↦
    ofReal_le_expectedRunLength_boundedMeanDetector hm hlam hw_nonneg hw_one hP γ

end MixtureDetector

/-! ### 3. Pathwise and Conditional Delay Domination -/

section DelayDomination

/-- Single-component Shiryaev–Roberts stopping time `T^{(λ)}_u = inf {n ≥ 1 : R_n^{(λ)} ≥ u}`. -/
noncomputable def singleSRDetector (m lam_val u : ℝ) (ω : ℕ → Set.Icc (0 : ℝ) 1) : WithTop ℕ :=
  hittingAfter (srStat m lam_val) (Set.Ici u) 1 ω

/-- Definitional formula for `singleSRDetector`. -/
theorem singleSRDetector_def (m lam_val u : ℝ) (ω : ℕ → Set.Icc (0 : ℝ) 1) :
    singleSRDetector m lam_val u ω = hittingAfter (srStat m lam_val) (Set.Ici u) 1 ω := by rfl

/-- **Pathwise mixture-to-component domination**: whenever `0 < w i₀`,
`boundedMeanDetector m lam w γ ω ≤ singleSRDetector m (lam i₀) (γ / w i₀) ω`. -/
theorem boundedMeanDetector_le_singleSRDetector {ι : Type*} {m : ℝ} (hm : m ∈ Set.Ioo (0 : ℝ) 1)
    {lam w : ι → ℝ} (hlam : ∀ i, lam i ∈ Set.Icc (0 : ℝ) 1) (hw_nonneg : ∀ i, 0 ≤ w i)
    (hw_sum : Summable w) {i₀ : ι} (hwi₀ : 0 < w i₀) (γ : ℝ) (ω : ℕ → Set.Icc (0 : ℝ) 1) :
    boundedMeanDetector m lam w γ ω ≤ singleSRDetector m (lam i₀) (γ / w i₀) ω := by
  rw [boundedMeanDetector_def, singleSRDetector_def]
  by_cases htop : hittingAfter (srStat m (lam i₀)) (Set.Ici (γ / w i₀)) 1 ω = ⊤
  · rw [htop]; exact le_top
  lift hittingAfter (srStat m (lam i₀)) (Set.Ici (γ / w i₀)) 1 ω to ℕ using htop with n hn
  have hn1 : 1 ≤ n := WithTop.coe_le_coe.mp (hn ▸ le_hittingAfter ω)
  have hhit : γ / w i₀ ≤ srStat m (lam i₀) n ω := by
    have hmem := hittingAfter_mem_set_of_ne_top (ω := ω) (by rw [← hn]; exact WithTop.coe_ne_top)
    change srStat m (lam i₀) (hittingAfter (srStat m (lam i₀)) (Set.Ici (γ / w i₀)) 1 ω).untopA ω ∈
      Set.Ici (γ / w i₀) at hmem
    have huntop : (hittingAfter (srStat m (lam i₀)) (Set.Ici (γ / w i₀)) 1 ω).untopA = n := by
      rw [← hn]; rfl
    rwa [huntop] at hmem
  have hmix_ge : γ ≤ mixtureSRStat m lam w n ω := by
    calc γ = w i₀ * (γ / w i₀) := (mul_div_cancel₀ γ hwi₀.ne').symm
      _ ≤ w i₀ * srStat m (lam i₀) n ω := mul_le_mul_of_nonneg_left hhit hwi₀.le
      _ ≤ mixtureSRStat m lam w n ω :=
          mul_srStat_le_mixtureSRStat hm hlam hw_nonneg hw_sum i₀ n ω
  exact hittingAfter_le_of_mem hn1 hmix_ge

/-- **Pathwise delay domination by log-likelihood walk crossing**: for any `1 ≤ k`, `0 < γ`,
`0 < w i₀`, and `lam i₀ ∈ [0, 1)`, the post-change delay `postChangeDelay k (T_γ^{BM} ω)` is
bounded above by `walkCrossingTime Y (Real.log (γ / w i₀)) ω` where
`Y j ω = Real.log (bettingFactor m (lam i₀) (ω (k - 1 + j)))`. -/
theorem postChangeDelay_boundedMeanDetector_le_walkCrossingTime {ι : Type*} {m : ℝ}
    (hm : m ∈ Set.Ioo (0 : ℝ) 1) {lam w : ι → ℝ} (hlam : ∀ i, lam i ∈ Set.Icc (0 : ℝ) 1)
    {i₀ : ι} (hlam_lt : lam i₀ < 1) (hw_nonneg : ∀ i, 0 ≤ w i) (hw_sum : Summable w)
    (hwi₀ : 0 < w i₀) {k : ℕ} (hk : 1 ≤ k) {γ : ℝ} (hγ : 0 < γ)
    (ω : ℕ → Set.Icc (0 : ℝ) 1) :
    postChangeDelay k (boundedMeanDetector m lam w γ ω) ≤
      ENat.toENNReal (walkCrossingTime
        (fun j ω' ↦ Real.log (bettingFactor m (lam i₀) (ω' (k - 1 + j))))
        (Real.log (γ / w i₀)) ω) := by
  let Y : ℕ → (ℕ → Set.Icc (0 : ℝ) 1) → ℝ :=
    fun j ω' ↦ Real.log (bettingFactor m (lam i₀) (ω' (k - 1 + j)))
  let u : ℝ := Real.log (γ / w i₀)
  rcases hwalk_eq : walkCrossingTime Y u ω with _ | t
  · exact le_top
  have h1_le : (1 : WithTop ℕ) ≤ walkCrossingTime Y u ω := one_le_walkCrossingTime Y u ω
  rw [hwalk_eq] at h1_le
  have ht1 : 1 ≤ t := WithTop.coe_le_coe.mp h1_le
  have hu_le : u ≤ partialSumProcess Y t ω := by
    have hmem := stoppedValue_ge_of_walkCrossingTime_ne_top (Y := Y) (u := u) (ω := ω)
      (by rw [hwalk_eq]; exact WithTop.coe_ne_top)
    have huntop : (walkCrossingTime Y u ω).untopA = t := by rw [hwalk_eq]; rfl
    change u ≤ partialSumProcess Y (walkCrossingTime Y u ω).untopA ω at hmem
    rwa [huntop] at hmem
  have hexp_ge : γ / w i₀ ≤ ∏ j ∈ Finset.range t, bettingFactor m (lam i₀) (ω (k - 1 + j)) := by
    calc γ / w i₀ = Real.exp u := (Real.exp_log (div_pos hγ hwi₀)).symm
      _ ≤ Real.exp (partialSumProcess Y t ω) := Real.exp_le_exp.mpr hu_le
      _ = ∏ j ∈ Finset.range t, Real.exp (Y j ω) := by
          rw [partialSumProcess_def, Real.exp_sum]
      _ = ∏ j ∈ Finset.range t, bettingFactor m (lam i₀) (ω (k - 1 + j)) := by
          refine Finset.prod_congr rfl fun j _ ↦ Real.exp_log ?_
          exact bettingFactor_pos hm.1 ⟨(hlam i₀).1, hlam_lt⟩ (ω (k - 1 + j))
  have hsr_ge : γ / w i₀ ≤ srStat m (lam i₀) (k - 1 + t) ω :=
    hexp_ge.trans (prod_bettingFactor_le_srStat hm.1 (hlam i₀) k ht1 ω)
  have hsingle_le : singleSRDetector m (lam i₀) (γ / w i₀) ω ≤
      ((k - 1 + t : ℕ) : WithTop ℕ) := by
    rw [singleSRDetector_def, natCast_eq_some]
    exact hittingAfter_le_of_mem (by omega) hsr_ge
  have hbm_le : boundedMeanDetector m lam w γ ω ≤ ((k - 1 + t : ℕ) : WithTop ℕ) :=
    (boundedMeanDetector_le_singleSRDetector hm hlam hw_nonneg hw_sum hwi₀ γ ω).trans hsingle_le
  have hbm_ne_top : boundedMeanDetector m lam w γ ω ≠ ⊤ :=
    ne_top_of_le_ne_top WithTop.coe_ne_top hbm_le
  lift boundedMeanDetector m lam w γ ω to ℕ using hbm_ne_top with n hn
  have hn_le : n ≤ k - 1 + t := WithTop.coe_le_coe.mp (hn ▸ hbm_le)
  rw [← natCast_eq_some n, postChangeDelay_coe]
  split_ifs with hkn
  · exact Nat.cast_le.mpr (by omega)
  · exact zero_le

/-- **Conditional delay upper bound**: for any `P, Q` probability measures on `Set.Icc (0 : ℝ) 1`,
any `1 ≤ k` with nonzero survival probability, and any active component `i₀ : ι`, `condDelay` of
`boundedMeanDetector` is bounded above by the `noChangeLaw Q` expected crossing time. -/
theorem condDelay_boundedMeanDetector_le_lintegral_walkCrossingTime {ι : Type*} [Countable ι]
    {m : ℝ} (hm : m ∈ Set.Ioo (0 : ℝ) 1) {lam w : ι → ℝ} (hlam : ∀ i, lam i ∈ Set.Icc (0 : ℝ) 1)
    {i₀ : ι} (hlam_lt : lam i₀ < 1) (hw_nonneg : ∀ i, 0 ≤ w i) (hw_sum : Summable w)
    (hwi₀ : 0 < w i₀) (P Q : Measure (Set.Icc (0 : ℝ) 1)) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {k : ℕ} (hk : 1 ≤ k) {γ : ℝ} (hγ : 0 < γ)
    (hpos : changeLaw P Q k
      {ω | (k : WithTop ℕ) ≤ boundedMeanDetector m lam w γ ω} ≠ 0) :
    condDelay P Q (boundedMeanDetector m lam w γ) k ≤
      ∫⁻ ω', ENat.toENNReal (walkCrossingTime
        (fun j ω'' ↦ Real.log (bettingFactor m (lam i₀) (ω'' j)))
        (Real.log (γ / w i₀)) ω') ∂noChangeLaw Q := by
  let G : Set (ℕ → Set.Icc (0 : ℝ) 1) := {ω | (k : WithTop ℕ) ≤ boundedMeanDetector m lam w γ ω}
  let Z : (ℕ → Set.Icc (0 : ℝ) 1) → ℝ≥0∞ := fun ω' ↦
    ENat.toENNReal (walkCrossingTime
      (fun j ω'' ↦ Real.log (bettingFactor m (lam i₀) (ω'' (k - 1 + j))))
      (Real.log (γ / w i₀)) ω')
  have hτk_meas_tail :
      Measurable[postChangeTailSigma (Set.Icc (0 : ℝ) 1) k]
        (walkCrossingTime
          (fun j (ω'' : ℕ → Set.Icc (0 : ℝ) 1) ↦
            Real.log (bettingFactor m (lam i₀) (ω'' (k - 1 + j))))
          (Real.log (γ / w i₀))) := by
    let _ : MeasurableSpace (ℕ → Set.Icc (0 : ℝ) 1) := postChangeTailSigma (Set.Icc (0 : ℝ) 1) k
    exact (isStoppingTime_walkCrossingTime
      (fun j ↦ ((measurable_bettingFactor m (lam i₀)).log).comp
        (measurable_postChangeTailSigma k j))
      (Real.log (γ / w i₀))).measurable'
  have hG_meas_pref : MeasurableSet[obsFiltration (Set.Icc (0 : ℝ) 1) (k - 1)] G :=
    measurableSet_le_stoppingTime_obsFiltration (isStoppingTime_boundedMeanDetector m lam w γ) k
  have hset_Z : ∫⁻ ω in G, Z ω ∂changeLaw P Q k =
      (∫⁻ ω, Z ω ∂changeLaw P Q k) * changeLaw P Q k G :=
    setLIntegral_toENNReal_eq_lintegral_mul_of_obsFiltration_postChangeTailSigma P Q k hG_meas_pref
      hτk_meas_tail
  have hZ_shift : ∫⁻ ω, Z ω ∂changeLaw P Q k =
      ∫⁻ ω', ENat.toENNReal (walkCrossingTime
        (fun j ω'' ↦ Real.log (bettingFactor m (lam i₀) (ω'' j)))
        (Real.log (γ / w i₀)) ω') ∂noChangeLaw Q := by
    have hmeas_shift :
        Measurable (fun (ω' : ℕ → Set.Icc (0 : ℝ) 1) (r : ℕ) ↦ ω' (k - 1 + r)) :=
      measurable_pi_iff.mpr fun r ↦ measurable_pi_apply (k - 1 + r)
    have hmeas_out := measurable_walkCrossingTime_log_betting m (lam i₀) (Real.log (γ / w i₀))
    have hwalk_shift : ∀ a : ℕ → Set.Icc (0 : ℝ) 1,
        walkCrossingTime (fun j ω' ↦ Real.log (bettingFactor m (lam i₀) (ω' j)))
          (Real.log (γ / w i₀)) (fun r ↦ a (k - 1 + r)) =
        walkCrossingTime (fun j ω'' ↦ Real.log (bettingFactor m (lam i₀) (ω'' (k - 1 + j))))
          (Real.log (γ / w i₀)) a := fun a ↦ by
      simp only [walkCrossingTime_def, partialSumProcess_def]
    rw [← map_shift_changeLaw P Q k, lintegral_map hmeas_out hmeas_shift]
    simp_rw [hwalk_shift]
    rfl
  have hG_amb : MeasurableSet G := (obsFiltration (Set.Icc (0 : ℝ) 1)).le (k - 1) G hG_meas_pref
  rw [condDelay_def]
  calc (∫⁻ ω in G, postChangeDelay k (boundedMeanDetector m lam w γ ω) ∂changeLaw P Q k) /
          changeLaw P Q k G
      ≤ (∫⁻ ω in G, Z ω ∂changeLaw P Q k) / changeLaw P Q k G :=
        ENNReal.div_le_div_right
          (setLIntegral_mono' hG_amb fun ω _ ↦
            postChangeDelay_boundedMeanDetector_le_walkCrossingTime
              hm hlam hlam_lt hw_nonneg hw_sum hwi₀ hk hγ ω) _
    _ = ((∫⁻ ω, Z ω ∂changeLaw P Q k) * changeLaw P Q k G) / changeLaw P Q k G := by rw [hset_Z]
    _ = ∫⁻ ω, Z ω ∂changeLaw P Q k :=
        ENNReal.mul_div_cancel_right hpos (measure_ne_top (changeLaw P Q k) G)
    _ = ∫⁻ ω', ENat.toENNReal (walkCrossingTime
          (fun j ω'' ↦ Real.log (bettingFactor m (lam i₀) (ω'' j)))
          (Real.log (γ / w i₀)) ω') ∂noChangeLaw Q := hZ_shift

/-- **Composite CADD upper bound**: for `m ∈ (0, 1)`, `0 < γ`, any
`Q : Measure (Set.Icc (0 : ℝ) 1)` (`[IsProbabilityMeasure Q]`), and any active component `i₀ : ι`,
`compositeCADD (preChangeBoundedMean m) Q (boundedMeanDetector m lam w γ)` is bounded above by the
`noChangeLaw Q` expected walk crossing time at threshold `Real.log (γ / w i₀)`. -/
theorem compositeCADD_boundedMeanDetector_le_lintegral_walkCrossingTime {ι : Type*} [Countable ι]
    {m : ℝ} (hm : m ∈ Set.Ioo (0 : ℝ) 1) {lam w : ι → ℝ} (hlam : ∀ i, lam i ∈ Set.Icc (0 : ℝ) 1)
    {i₀ : ι} (hlam_lt : lam i₀ < 1) (hw_nonneg : ∀ i, 0 ≤ w i) (hw_sum : Summable w)
    (hwi₀ : 0 < w i₀) (Q : Measure (Set.Icc (0 : ℝ) 1)) [IsProbabilityMeasure Q]
    {γ : ℝ} (hγ : 0 < γ) :
    compositeCADD (preChangeBoundedMean m) Q (boundedMeanDetector m lam w γ) ≤
      ∫⁻ ω', ENat.toENNReal (walkCrossingTime
        (fun j ω'' ↦ Real.log (bettingFactor m (lam i₀) (ω'' j)))
        (Real.log (γ / w i₀)) ω') ∂noChangeLaw Q := by
  rw [compositeCADD_def]
  refine iSup₂_le fun P hP ↦ ?_
  obtain ⟨hPprob, _⟩ := mem_preChangeBoundedMean_iff.mp hP
  rw [pollakCADD_def]
  refine iSup₂_le fun k hk ↦ iSup_le fun hpos ↦ ?_
  exact condDelay_boundedMeanDetector_le_lintegral_walkCrossingTime
    hm hlam hlam_lt hw_nonneg hw_sum hwi₀ P Q hk hγ hpos

end DelayDomination

end Papers.arxiv_2602_05272
