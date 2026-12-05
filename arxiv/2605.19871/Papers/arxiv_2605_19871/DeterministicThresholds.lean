module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiechen Zhang, "Threshold Rules for the
   Classical Prophet Inequality", arXiv:2605.19871, https://arxiv.org/abs/2605.19871. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_19871.Decomposition

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Order.IntermediateValue

/-!
# Deterministic Threshold Certificates (`arXiv:2605.19871`, Section 3)

Formalizes Section 3 of Jiechen Zhang, *Threshold Rules for the Classical Prophet Inequality*
(`arXiv:2605.19871`), proving the deterministic surplus certificate (`eq:det-certificate`), the
median/half-mean certificate (`eq:median-halfmean-certificate`), the median and half-mean
threshold rules (Section 3.1), the unique balanced-surplus fixed-point threshold $\tau^\star$
(Section 3.2), and the certified interval of deterministic thresholds (Section 3.3).

## Main declarations

* `integral_thresholdAlg_det`: exact expectation formula for deterministic thresholds $\tau \ge 0$.
* `integral_thresholdAlg_ge_surplus_cert`: deterministic surplus certificate
  $\mathbb{E}[\mathsf{ALG}] \ge p(\tau)\tau + (1 - p(\tau))R(\tau)$ (`eq:det-certificate`).
* `integral_thresholdAlg_ge_median_halfmean_cert`: median/half-mean certificate
  (`eq:median-halfmean-certificate`).
* `median_threshold_prophet_ineq`, `exists_median_threshold_of_continuous`,
  `halfmean_threshold_prophet_ineq`, `interval_median_halfmean_prophet_ineq`: Section 3.1.
* `existsUnique_balancedSurplusThreshold`, `balancedSurplusThreshold`,
  `balanced_surplus_threshold_prophet_ineq`, `interval_halfmean_balanced_prophet_ineq`: Section 3.2.
* `certified_deterministic_interval_prophet_ineq`: Section 3.3 certified interval
  $[\min\{\tau_{\mathrm{med}}, \tfrac{1}{2}\mathbb{E}[\mathsf{M}]\},
    \max\{\tau_{\mathrm{med}}, \tau^\star\}]$.

## Source correspondence

* `main.tex`:
  * Section 3 (Deterministic thresholds, lines 69–120): `integral_thresholdAlg_det`,
    `integral_thresholdAlg_ge_surplus_cert`, `integral_thresholdAlg_ge_median_halfmean_cert`.
  * Section 3.1 (Median and half-mean thresholds, lines 122–141):
    `median_threshold_prophet_ineq`, `exists_median_threshold_of_continuous`,
    `halfmean_threshold_prophet_ineq`, `interval_median_halfmean_prophet_ineq`.
  * Section 3.2 (Balanced surplus threshold, lines 143–190):
    `existsUnique_balancedSurplusThreshold`, `balancedSurplusThreshold`,
    `balanced_surplus_threshold_prophet_ineq`, `interval_halfmean_balanced_prophet_ineq`.
  * Section 3.3 (A certified interval of deterministic thresholds, lines 191–201):
    `certified_deterministic_interval_prophet_ineq`.

## Formalization Notes

* None.
-/

public section

namespace Papers.arxiv_2605_19871

open MeasureTheory ProbabilityTheory Finset Filter Topology

section DeterministicCertificate

/-- Integrability of `(X i ω - τ) ⊔ 0` when `X i` is nonnegative and integrable and `0 ≤ τ`. -/
private lemma integrable_pos_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} (hY_meas : Measurable Y) (hY_nn : ∀ ω, 0 ≤ Y ω) (hY_int : Integrable Y P)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    Integrable (fun ω ↦ max (Y ω - τ) 0) P := by
  refine Integrable.mono' hY_int
    ((hY_meas.sub measurable_const).max measurable_const).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hnn : 0 ≤ max (Y ω - τ) 0 := le_max_right _ _
  rw [Real.norm_of_nonneg hnn]
  exact max_le (by linarith [hY_nn ω]) (hY_nn ω)

/-- Helper: finite sums of integrable functions are integrable. -/
private lemma integrable_finset_sum' {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω
      exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Helper: integral of a finite sum equals the sum of integrals. -/
private lemma integral_finset_sum' {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω, ∑ i ∈ s, f i ω ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω
      exact Finset.sum_insert ha
    rw [heq, integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum' s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert ha, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Expectation of a finite product of independent indicator functions `X j ω ≤ τ`. -/
private lemma integral_prod_indicator_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {X : Fin n → Ω → ℝ} (hX_meas : ∀ i, Measurable (X i))
    (hX_indep : iIndepFun X P) (s : Finset (Fin n)) (τ : ℝ) :
    ∫ ω, (∏ j ∈ s, Set.indicator {ω' | X j ω' ≤ τ} (fun _ ↦ (1 : ℝ)) ω) ∂P =
      ∏ j ∈ s, marginalCdf P X j τ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    have h_ind : IndepFun (Set.indicator {ω' | X a ω' ≤ τ} (fun _ ↦ (1 : ℝ)))
        (fun ω ↦ ∏ j ∈ s, Set.indicator {ω' | X j ω' ≤ τ} (fun _ ↦ (1 : ℝ)) ω) P := by
      have hind1 : IndepFun (X a)
          (fun ω ↦ ∏ j ∈ s, Set.indicator {ω' | X j ω' ≤ τ} (fun _ ↦ (1 : ℝ)) ω) P := by
        have hcomp : (fun ω ↦ ∏ j ∈ s, Set.indicator {ω' | X j ω' ≤ τ} (fun _ ↦ (1 : ℝ)) ω) =
            (fun (v : s → ℝ) ↦ ∏ j : s, Set.indicator {x : ℝ | x ≤ τ} (fun _ ↦ (1 : ℝ)) (v j)) ∘
              (fun ω (j : s) ↦ X j ω) := by
          ext ω
          exact (Finset.prod_coe_sort s
            (fun j ↦ Set.indicator {x : ℝ | x ≤ τ} (fun _ ↦ (1 : ℝ)) (X j ω))).symm
        rw [hcomp]
        have hdisj : Disjoint ({a} : Finset (Fin n)) s := Finset.disjoint_singleton_left.mpr ha
        have hbase := hX_indep.indepFun_finset {a} s hdisj hX_meas
        have hproj : IndepFun (fun ω ↦ X a ω) (fun ω (j : s) ↦ X j ω) P := by
          have h1 : (fun ω ↦ X a ω) = (fun v : ({a} : Finset (Fin n)) → ℝ ↦
              v ⟨a, Finset.mem_singleton_self a⟩) ∘ (fun ω (j : ({a} : Finset (Fin n))) ↦ X j ω) :=
            rfl
          rw [h1]
          exact hbase.comp (measurable_pi_apply _) measurable_id
        refine hproj.comp measurable_id ?_
        exact Finset.measurable_fun_prod Finset.univ fun j _ ↦
          measurable_const.indicator (measurableSet_le (measurable_pi_apply j) measurable_const)
      have hind_eq : Set.indicator {ω' | X a ω' ≤ τ} (fun _ ↦ (1 : ℝ)) =
          (Set.indicator {x : ℝ | x ≤ τ} (fun _ ↦ (1 : ℝ))) ∘ X a := rfl
      rw [hind_eq]
      refine hind1.comp ?_ measurable_id
      exact measurable_const.indicator (measurableSet_le measurable_id measurable_const)
    have hm1 : AEStronglyMeasurable (Set.indicator {ω' | X a ω' ≤ τ} (fun _ ↦ (1 : ℝ))) P :=
      (measurable_const.indicator
        (measurableSet_le (hX_meas a) measurable_const)).aestronglyMeasurable
    have hm2 : AEStronglyMeasurable
        (fun ω ↦ ∏ j ∈ s, Set.indicator {ω' | X j ω' ≤ τ} (fun _ ↦ (1 : ℝ)) ω) P :=
      (Finset.measurable_fun_prod s fun j _ ↦
        measurable_const.indicator
          (measurableSet_le (hX_meas j) measurable_const)).aestronglyMeasurable
    have hmul : (fun ω ↦ Set.indicator {ω' | X a ω' ≤ τ} (fun _ ↦ (1 : ℝ)) ω *
          ∏ j ∈ s, Set.indicator {ω' | X j ω' ≤ τ} (fun _ ↦ (1 : ℝ)) ω) =
        (Set.indicator {ω' | X a ω' ≤ τ} (fun _ ↦ (1 : ℝ))) *
          (fun ω ↦ ∏ j ∈ s, Set.indicator {ω' | X j ω' ≤ τ} (fun _ ↦ (1 : ℝ)) ω) := rfl
    have hpre : {ω' | X a ω' ≤ τ} = X a ⁻¹' Set.Iic τ := rfl
    rw [hmul, h_ind.integral_mul_eq_mul_integral hm1 hm2, ih]
    congr 1
    rw [marginalCdf_eq_real hX_meas, hpre, integral_indicator (hX_meas a measurableSet_Iic)]
    simp [Measure.real]

/-- Exact expectation of `thresholdAlg` for a deterministic threshold $\tau \ge 0$:
$$\mathbb{E}[\mathsf{ALG}] = p(\tau)\tau +
  \sum_{i=1}^n \left(\prod_{j < i} F_j(\tau)\right) \mathbb{E}[(X_i - \tau)^+].$$ -/
theorem integral_thresholdAlg_det {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {X : Fin n → Ω → ℝ} (hX_meas : ∀ i, Measurable (X i))
    (hX_nn : ∀ i ω, 0 ≤ X i ω) (hX_int : ∀ i, Integrable (X i) P)
    (hX_indep : iIndepFun X P) {τ : ℝ} (hτ : 0 ≤ τ) :
    ∫ ω, thresholdAlg X (fun _ ↦ τ) ω ∂P =
      exceedProb P X τ * τ +
        ∑ i : Fin n, (∏ j ∈ Finset.Iio i, marginalCdf P X j τ) * ∫ ω, max (X i ω - τ) 0 ∂P := by
  rw [integral_thresholdAlg_decomposition hX_meas hX_nn hX_int measurable_const (fun _ ↦ hτ)]
  have hfirst : (∫ ω, Set.indicator {ω' | τ < prophetMax X ω'} (fun _ ↦ τ) ω ∂P) =
      exceedProb P X τ * τ := by
    rw [integral_indicator (measurableSet_lt measurable_const (measurable_prophetMax hX_meas))]
    simp [exceedProb_def, Measure.real, smul_eq_mul]
  rw [hfirst]
  congr 1
  have hint_term : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      Integrable (fun ω ↦ max (X i ω - τ) 0 * stopIndicator X (fun _ ↦ τ) i ω) P := by
    intro i _
    refine Integrable.mono' (integrable_pos_sub (hX_meas i) (hX_nn i) (hX_int i) hτ)
      (((hX_meas i).sub measurable_const).max measurable_const |>.mul
        (measurable_stopIndicator hX_meas measurable_const i)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hnn : 0 ≤ max (X i ω - τ) 0 * stopIndicator X (fun _ ↦ τ) i ω := by
      refine mul_nonneg (le_max_right _ _) ?_
      rw [stopIndicator_def]
      exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω
    rw [Real.norm_of_nonneg hnn]
    have hle1 : stopIndicator X (fun _ ↦ τ) i ω ≤ 1 := by
      rw [stopIndicator_def]
      exact Set.indicator_le_self' (fun _ _ ↦ zero_le_one) ω
    calc max (X i ω - τ) 0 * stopIndicator X (fun _ ↦ τ) i ω
        ≤ max (X i ω - τ) 0 * 1 := mul_le_mul_of_nonneg_left hle1 (le_max_right _ _)
      _ = max (X i ω - τ) 0 := mul_one _
  rw [integral_finset_sum' Finset.univ hint_term]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hprod_eq : ∀ ω, max (X i ω - τ) 0 * stopIndicator X (fun _ ↦ τ) i ω =
      (∏ j ∈ Finset.Iio i, Set.indicator {ω' | X j ω' ≤ τ} (fun _ ↦ (1 : ℝ)) ω) *
        max (X i ω - τ) 0 := by
    intro ω
    rw [stopIndicator_eq_prod]
    by_cases hi : τ < X i ω
    · rw [Set.indicator_of_mem hi, one_mul, mul_comm]
    · have h0 : max (X i ω - τ) 0 = 0 := max_eq_right (sub_nonpos.mpr (not_lt.mp hi))
      simp [h0]
  simp_rw [hprod_eq]
  have hindep_prod : IndepFun
      (fun ω ↦ ∏ j ∈ Finset.Iio i, Set.indicator {ω' | X j ω' ≤ τ} (fun _ ↦ (1 : ℝ)) ω)
      (fun ω ↦ max (X i ω - τ) 0) P := by
    have hnotmem : i ∉ Finset.Iio i := Finset.notMem_Iio_self
    have hdisj : Disjoint (Finset.Iio i) ({i} : Finset (Fin n)) :=
      Finset.disjoint_singleton_right.mpr hnotmem
    have hbase := hX_indep.indepFun_finset (Finset.Iio i) {i} hdisj hX_meas
    have hproj : IndepFun (fun ω (j : Finset.Iio i) ↦ X j ω) (fun ω ↦ X i ω) P := by
      have h2 : (fun ω ↦ X i ω) = (fun v : ({i} : Finset (Fin n)) → ℝ ↦
          v ⟨i, Finset.mem_singleton_self i⟩) ∘ (fun ω (j : ({i} : Finset (Fin n))) ↦ X j ω) :=
        rfl
      rw [h2]
      exact hbase.comp measurable_id (measurable_pi_apply _)
    have hcomp1 : (fun ω ↦ ∏ j ∈ Finset.Iio i,
          Set.indicator {ω' | X j ω' ≤ τ} (fun _ ↦ (1 : ℝ)) ω) =
        (fun (v : Finset.Iio i → ℝ) ↦
          ∏ j : Finset.Iio i, Set.indicator {x : ℝ | x ≤ τ} (fun _ ↦ (1 : ℝ)) (v j)) ∘
          (fun ω (j : Finset.Iio i) ↦ X j ω) := by
      ext ω
      exact (Finset.prod_coe_sort (Finset.Iio i)
        (fun j ↦ Set.indicator {x : ℝ | x ≤ τ} (fun _ ↦ (1 : ℝ)) (X j ω))).symm
    have hcomp2 : (fun ω ↦ max (X i ω - τ) 0) =
        (fun x : ℝ ↦ max (x - τ) 0) ∘ (fun ω ↦ X i ω) := rfl
    rw [hcomp1, hcomp2]
    refine hproj.comp ?_ ?_
    · exact Finset.measurable_fun_prod Finset.univ fun j _ ↦
        measurable_const.indicator (measurableSet_le (measurable_pi_apply j) measurable_const)
    · exact (measurable_id.sub measurable_const).max measurable_const
  have hm1 : AEStronglyMeasurable
      (fun ω ↦ ∏ j ∈ Finset.Iio i, Set.indicator {ω' | X j ω' ≤ τ} (fun _ ↦ (1 : ℝ)) ω) P :=
    (Finset.measurable_fun_prod (Finset.Iio i) fun j _ ↦
      measurable_const.indicator
        (measurableSet_le (hX_meas j) measurable_const)).aestronglyMeasurable
  have hm2 : AEStronglyMeasurable (fun ω ↦ max (X i ω - τ) 0) P :=
    (integrable_pos_sub (hX_meas i) (hX_nn i) (hX_int i) hτ).aestronglyMeasurable
  have hmul : (fun ω ↦ (∏ j ∈ Finset.Iio i,
          Set.indicator {ω' | X j ω' ≤ τ} (fun _ ↦ (1 : ℝ)) ω) * max (X i ω - τ) 0) =
      (fun ω ↦ ∏ j ∈ Finset.Iio i, Set.indicator {ω' | X j ω' ≤ τ} (fun _ ↦ (1 : ℝ)) ω) *
        (fun ω ↦ max (X i ω - τ) 0) := rfl
  rw [hmul, hindep_prod.integral_mul_eq_mul_integral hm1 hm2,
    integral_prod_indicator_le hX_meas hX_indep (Finset.Iio i) τ]

/-- Deterministic surplus certificate (`eq:det-certificate`, Section 3):
$$\mathbb{E}[\mathsf{ALG}] \ge p(\tau)\tau + (1 - p(\tau)) R(\tau).$$ -/
theorem integral_thresholdAlg_ge_surplus_cert {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {X : Fin n → Ω → ℝ} (hX_meas : ∀ i, Measurable (X i))
    (hX_nn : ∀ i ω, 0 ≤ X i ω) (hX_int : ∀ i, Integrable (X i) P)
    (hX_indep : iIndepFun X P) {τ : ℝ} (hτ : 0 ≤ τ) :
    exceedProb P X τ * τ + (1 - exceedProb P X τ) * totalSurplus P X τ ≤
      ∫ ω, thresholdAlg X (fun _ ↦ τ) ω ∂P := by
  rw [integral_thresholdAlg_det hX_meas hX_nn hX_int hX_indep hτ,
    exceedProb_eq_one_sub_jointProdCdf hX_meas hX_indep hτ, sub_sub_cancel,
    totalSurplus_def, Finset.mul_sum]
  refine add_le_add_right (Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun ω ↦ le_max_right (X i ω - τ) 0)) _
  rw [jointProdCdf_def]
  have hsub : Finset.Iio i ⊆ (Finset.univ : Finset (Fin n)) := Finset.subset_univ _
  have hsplit : ∏ j ∈ (Finset.univ : Finset (Fin n)), marginalCdf P X j τ =
      (∏ j ∈ Finset.Iio i, marginalCdf P X j τ) *
        ∏ j ∈ Finset.univ \ Finset.Iio i, marginalCdf P X j τ :=
    (Finset.prod_sdiff hsub).symm.trans (mul_comm _ _)
  dsimp only
  rw [hsplit]
  refine mul_le_of_le_one_right (Finset.prod_nonneg fun j _ ↦ cdf_nonneg (P.map (X j)) τ) ?_
  induction (Finset.univ \ Finset.Iio i) using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    calc marginalCdf P X a τ * ∏ j ∈ s, marginalCdf P X j τ
        ≤ 1 * 1 := mul_le_mul (cdf_le_one (P.map (X a)) τ) ih
          (Finset.prod_nonneg fun j _ ↦ cdf_nonneg (P.map (X j)) τ) zero_le_one
      _ = 1 := one_mul 1

/-- Surplus lower bound
$R(\tau) \ge \mathbb{E}[(\mathsf{M} - \tau)^+] \ge \mathbb{E}[\mathsf{M}] - \tau$. -/
theorem integral_prophetMax_sub_le_totalSurplus {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {X : Fin n → Ω → ℝ} (hX_meas : ∀ i, Measurable (X i))
    (hX_nn : ∀ i ω, 0 ≤ X i ω) (hX_int : ∀ i, Integrable (X i) P) {τ : ℝ} (hτ : 0 ≤ τ) :
    (∫ ω, prophetMax X ω ∂P) - τ ≤ totalSurplus P X τ := by
  have hpt : ∀ ω, prophetMax X ω - τ ≤ ∑ i : Fin n, max (X i ω - τ) 0 := by
    intro ω
    by_cases hM : τ < prophetMax X ω
    · have hmax_eq : ∃ i : Fin n, prophetMax X ω = X i ω := by
        have hpos : 0 < prophetMax X ω := lt_of_le_of_lt hτ hM
        rw [prophetMax_def] at hpos ⊢
        dsimp only at hpos ⊢
        revert hpos
        induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
        | empty =>
          intro hpos
          rw [Finset.fold_empty] at hpos
          exact absurd hpos (lt_irrefl 0)
        | insert a s ha ih =>
          intro hpos
          rw [Finset.fold_insert ha] at hpos ⊢
          rcases le_total (X a ω) (Finset.fold max 0 (fun j ↦ X j ω) s) with hle | hge
          · rw [max_eq_right hle] at hpos ⊢
            exact ih hpos
          · rw [max_eq_left hge]
            exact ⟨a, rfl⟩
      rcases hmax_eq with ⟨i₁, hi₁⟩
      calc prophetMax X ω - τ
          = X i₁ ω - τ := by rw [hi₁]
        _ ≤ max (X i₁ ω - τ) 0 := le_max_left _ _
        _ ≤ ∑ i : Fin n, max (X i ω - τ) 0 :=
          Finset.single_le_sum (f := fun i ↦ max (X i ω - τ) 0)
            (fun i _ ↦ le_max_right _ _) (Finset.mem_univ i₁)
    · have hle : prophetMax X ω - τ ≤ 0 := sub_nonpos.mpr (not_lt.mp hM)
      exact le_trans hle (Finset.sum_nonneg fun i _ ↦ le_max_right _ _)
  have hint_sub : Integrable (fun ω ↦ prophetMax X ω - τ) P :=
    (integrable_prophetMax hX_meas hX_nn hX_int).sub (integrable_const τ)
  have hint_sum : Integrable (fun ω ↦ ∑ i : Fin n, max (X i ω - τ) 0) P :=
    integrable_finset_sum' Finset.univ
      fun i _ ↦ integrable_pos_sub (hX_meas i) (hX_nn i) (hX_int i) hτ
  calc (∫ ω, prophetMax X ω ∂P) - τ
      = ∫ ω, (prophetMax X ω - τ) ∂P := by
        rw [integral_sub (integrable_prophetMax hX_meas hX_nn hX_int) (integrable_const τ)]
        simp
    _ ≤ ∫ ω, (∑ i : Fin n, max (X i ω - τ) 0) ∂P := integral_mono hint_sub hint_sum hpt
    _ = totalSurplus P X τ := by
        rw [totalSurplus_def, integral_finset_sum' Finset.univ
          fun i _ ↦ integrable_pos_sub (hX_meas i) (hX_nn i) (hX_int i) hτ]

/-- Median and half-mean certificate (`eq:median-halfmean-certificate`, Section 3):
$$\mathbb{E}[\mathsf{ALG}] \ge \frac{1}{2}\mathbb{E}[\mathsf{M}] +
  (1 - 2p(\tau))\left(\frac{1}{2}\mathbb{E}[\mathsf{M}] - \tau\right).$$ -/
theorem integral_thresholdAlg_ge_median_halfmean_cert {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {X : Fin n → Ω → ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (hX_nn : ∀ i ω, 0 ≤ X i ω)
    (hX_int : ∀ i, Integrable (X i) P) (hX_indep : iIndepFun X P) {τ : ℝ} (hτ : 0 ≤ τ) :
    (1 / 2) * (∫ ω, prophetMax X ω ∂P) +
        (1 - 2 * exceedProb P X τ) * ((1 / 2) * (∫ ω, prophetMax X ω ∂P) - τ) ≤
      ∫ ω, thresholdAlg X (fun _ ↦ τ) ω ∂P := by
  have hp_le : exceedProb P X τ ≤ 1 := by
    rw [exceedProb_def]
    exact measureReal_le_one
  have h1p_nn : 0 ≤ 1 - exceedProb P X τ := sub_nonneg.mpr hp_le
  have hR := integral_prophetMax_sub_le_totalSurplus hX_meas hX_nn hX_int hτ
  have hcert := integral_thresholdAlg_ge_surplus_cert hX_meas hX_nn hX_int hX_indep hτ
  have halg : (1 / 2) * (∫ ω, prophetMax X ω ∂P) +
      (1 - 2 * exceedProb P X τ) * ((1 / 2) * (∫ ω, prophetMax X ω ∂P) - τ) =
      exceedProb P X τ * τ + (1 - exceedProb P X τ) * ((∫ ω, prophetMax X ω ∂P) - τ) := by
    ring
  rw [halg]
  calc exceedProb P X τ * τ + (1 - exceedProb P X τ) * ((∫ ω, prophetMax X ω ∂P) - τ)
      ≤ exceedProb P X τ * τ + (1 - exceedProb P X τ) * totalSurplus P X τ := by gcongr
    _ ≤ ∫ ω, thresholdAlg X (fun _ ↦ τ) ω ∂P := hcert

end DeterministicCertificate

section MedianAndHalfMean

/-- Monotonicity: `exceedProb P X` is antitone in the threshold $\tau$. -/
theorem antitone_exceedProb {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} (X : Fin n → Ω → ℝ) :
    Antitone (exceedProb P X) := by
  intro τ₁ τ₂ hle
  rw [exceedProb_def, exceedProb_def]
  exact measureReal_mono fun ω hω ↦ lt_of_le_of_lt hle hω

/-- Median threshold guarantee (Section 3.1): if $\tau_{\mathrm{med}} \ge 0$ satisfies
$p(\tau_{\mathrm{med}}) = \mathbb{P}(\mathsf{M} > \tau_{\mathrm{med}}) = 1/2$, then
$\mathbb{E}[\mathsf{ALG}(\tau_{\mathrm{med}})] \ge \frac{1}{2}\mathbb{E}[\mathsf{M}]$. -/
theorem median_threshold_prophet_ineq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {X : Fin n → Ω → ℝ} (hX_meas : ∀ i, Measurable (X i))
    (hX_nn : ∀ i ω, 0 ≤ X i ω) (hX_int : ∀ i, Integrable (X i) P)
    (hX_indep : iIndepFun X P) {τMed : ℝ} (hτMed : 0 ≤ τMed)
    (hpMed : exceedProb P X τMed = 1 / 2) :
    (1 / 2) * (∫ ω, prophetMax X ω ∂P) ≤ ∫ ω, thresholdAlg X (fun _ ↦ τMed) ω ∂P := by
  have h := integral_thresholdAlg_ge_median_halfmean_cert hX_meas hX_nn hX_int hX_indep hτMed
  rw [hpMed] at h
  linarith

/-- Existence of a median threshold $\tau_{\mathrm{med}} \ge 0$ with $p(\tau_{\mathrm{med}}) = 1/2$
whenever the CDF of $\mathsf{M}$ is continuous. -/
theorem exists_median_threshold_of_continuous {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {X : Fin n → Ω → ℝ} (hX_meas : ∀ i, Measurable (X i))
    (hcont : Continuous (cdf (P.map (prophetMax X)))) :
    ∃ τMed : ℝ, 0 ≤ τMed ∧ exceedProb P X τMed = 1 / 2 := by
  have hM_meas := measurable_prophetMax hX_meas
  have hp : IsProbabilityMeasure (P.map (prophetMax X)) :=
    (Measure.isProbabilityMeasure_map_iff hM_meas.aemeasurable).mpr inferInstance
  have hcdf_eq : ∀ τ : ℝ, exceedProb P X τ = 1 - cdf (P.map (prophetMax X)) τ := by
    intro τ
    rw [exceedProb_def, cdf_eq_real]
    have hcompl : {ω | τ < prophetMax X ω} = (prophetMax X ⁻¹' Set.Iic τ)ᶜ := by
      ext ω
      simp
    rw [hcompl, probReal_compl_eq_one_sub (hM_meas measurableSet_Iic)]
    simp only [Measure.real, Measure.map_apply hM_meas measurableSet_Iic]
  have hcdf_zero : cdf (P.map (prophetMax X)) 0 = 0 := by
    have hlt0 : ∀ x < (0 : ℝ), cdf (P.map (prophetMax X)) x = 0 := by
      intro x hx
      rw [cdf_eq_real, Measure.real, Measure.map_apply hM_meas measurableSet_Iic]
      have hemp : prophetMax X ⁻¹' Set.Iic x = ∅ := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
        exact lt_of_lt_of_le hx (prophetMax_nonneg X ω)
      rw [hemp]
      simp
    have htend_left : Tendsto (cdf (P.map (prophetMax X))) (𝓝[<] 0) (𝓝 0) :=
      tendsto_const_nhds.congr'
        (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx ↦ (hlt0 x hx).symm)
    have htend_cont : Tendsto (cdf (P.map (prophetMax X))) (𝓝[<] 0)
        (𝓝 (cdf (P.map (prophetMax X)) 0)) :=
      hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique htend_cont htend_left
  have hp0 : exceedProb P X 0 = 1 := by
    rw [hcdf_eq, hcdf_zero, sub_zero]
  have htend_p : Tendsto (exceedProb P X) atTop (𝓝 0) := by
    have h1 : Tendsto (fun τ ↦ 1 - cdf (P.map (prophetMax X)) τ) atTop (𝓝 (1 - 1)) :=
      tendsto_const_nhds.sub (tendsto_cdf_atTop (P.map (prophetMax X)))
    rw [sub_self] at h1
    exact h1.congr fun τ ↦ (hcdf_eq τ).symm
  have hev : ∀ᶠ τ in atTop, exceedProb P X τ < 1 / 2 :=
    (tendsto_order.mp htend_p).2 (1 / 2) (by norm_num)
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.mp hev
  let T := max B 0
  have hT0 : 0 ≤ T := le_max_right B 0
  have hpT : exceedProb P X T ≤ 1 / 2 := le_of_lt (hB T (le_max_left B 0))
  have hp_cont : Continuous (exceedProb P X) := by
    have heq : exceedProb P X = fun τ ↦ 1 - cdf (P.map (prophetMax X)) τ := funext hcdf_eq
    rw [heq]
    exact continuous_const.sub hcont
  have hmem : (1 / 2 : ℝ) ∈ Set.Icc (exceedProb P X T) (exceedProb P X 0) := by
    rw [hp0]
    exact ⟨hpT, by norm_num⟩
  obtain ⟨τMed, hτMed_mem, hτMed_eq⟩ :=
    intermediate_value_Icc' hT0 hp_cont.continuousOn hmem
  exact ⟨τMed, hτMed_mem.1, hτMed_eq⟩

/-- Half-mean threshold guarantee (Section 3.1): setting $\tau = \frac{1}{2}\mathbb{E}[\mathsf{M}]$
yields $\mathbb{E}[\mathsf{ALG}(\tau)] \ge \frac{1}{2}\mathbb{E}[\mathsf{M}]$. -/
theorem halfmean_threshold_prophet_ineq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {X : Fin n → Ω → ℝ} (hX_meas : ∀ i, Measurable (X i))
    (hX_nn : ∀ i ω, 0 ≤ X i ω) (hX_int : ∀ i, Integrable (X i) P)
    (hX_indep : iIndepFun X P) :
    (1 / 2) * (∫ ω, prophetMax X ω ∂P) ≤
      ∫ ω, thresholdAlg X (fun _ ↦ (1 / 2) * (∫ ω, prophetMax X ω ∂P)) ω ∂P := by
  have hm_nn : 0 ≤ (1 / 2) * (∫ ω, prophetMax X ω ∂P) :=
    mul_nonneg (by norm_num) (integral_nonneg fun ω ↦ prophetMax_nonneg X ω)
  have h := integral_thresholdAlg_ge_median_halfmean_cert hX_meas hX_nn hX_int hX_indep hm_nn
  linarith

/-- Interval between median and half-mean thresholds (Section 3.1): every $\tau$ between
$\tau_{\mathrm{med}}$ and $\frac{1}{2}\mathbb{E}[\mathsf{M}]$ satisfies
$\mathbb{E}[\mathsf{ALG}(\tau)] \ge \frac{1}{2}\mathbb{E}[\mathsf{M}]$. -/
theorem interval_median_halfmean_prophet_ineq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {X : Fin n → Ω → ℝ} (hX_meas : ∀ i, Measurable (X i))
    (hX_nn : ∀ i ω, 0 ≤ X i ω) (hX_int : ∀ i, Integrable (X i) P)
    (hX_indep : iIndepFun X P) {τMed τ : ℝ} (hτMed : 0 ≤ τMed)
    (hpMed : exceedProb P X τMed = 1 / 2)
    (hτ_mem : τ ∈ Set.Icc (min τMed ((1 / 2) * ∫ ω, prophetMax X ω ∂P))
      (max τMed ((1 / 2) * ∫ ω, prophetMax X ω ∂P))) :
    (1 / 2) * (∫ ω, prophetMax X ω ∂P) ≤ ∫ ω, thresholdAlg X (fun _ ↦ τ) ω ∂P := by
  have hm_nn : 0 ≤ (1 / 2) * (∫ ω, prophetMax X ω ∂P) :=
    mul_nonneg (by norm_num) (integral_nonneg fun ω ↦ prophetMax_nonneg X ω)
  have hτ : 0 ≤ τ := le_trans (le_min hτMed hm_nn) hτ_mem.1
  have hcert := integral_thresholdAlg_ge_median_halfmean_cert hX_meas hX_nn hX_int hX_indep hτ
  have hprod_nn : 0 ≤ (1 - 2 * exceedProb P X τ) * ((1 / 2) * (∫ ω, prophetMax X ω ∂P) - τ) := by
    rcases le_total τMed ((1 / 2) * ∫ ω, prophetMax X ω ∂P) with hle | hge
    · rw [min_eq_left hle, max_eq_right hle] at hτ_mem
      have hp_le : exceedProb P X τ ≤ 1 / 2 := by
        rw [← hpMed]
        exact antitone_exceedProb X hτ_mem.1
      exact mul_nonneg (by linarith) (sub_nonneg.mpr hτ_mem.2)
    · rw [min_eq_right hge, max_eq_left hge] at hτ_mem
      have hp_ge : 1 / 2 ≤ exceedProb P X τ := by
        rw [← hpMed]
        exact antitone_exceedProb X hτ_mem.2
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (sub_nonpos.mpr hτ_mem.1)
  linarith

end MedianAndHalfMean

section BalancedSurplus

/-- Helper: finite sums of functions continuous on `s` are continuous on `s`. -/
private lemma continuousOn_sum_finset {ι : Type*} (u : Finset ι) {f : ι → ℝ → ℝ} {s : Set ℝ}
    (hf : ∀ i ∈ u, ContinuousOn (f i) s) :
    ContinuousOn (fun x ↦ ∑ i ∈ u, f i x) s := by
  classical
  induction u using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | insert a u ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a u, f i x) = fun x ↦ f a x + ∑ i ∈ u, f i x := by
      ext x
      exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a u)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Helper: finite sums of functions tending to `0` at `atTop` tend to `0` at `atTop`. -/
private lemma tendsto_sum_finset_zero {ι : Type*} (u : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ u, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun x ↦ ∑ i ∈ u, f i x) atTop (𝓝 0) := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | insert a u ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a u, f i x) = fun x ↦ f a x + ∑ i ∈ u, f i x := by
      ext x
      exact Finset.sum_insert ha
    rw [heq, ← add_zero (0 : ℝ)]
    exact (hf a (Finset.mem_insert_self a u)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Nonnegativity of `totalSurplus P X τ`. -/
theorem totalSurplus_nonneg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ}
    (X : Fin n → Ω → ℝ) (τ : ℝ) :
    0 ≤ totalSurplus P X τ := by
  rw [totalSurplus_def]
  exact Finset.sum_nonneg fun i _ ↦ integral_nonneg fun ω ↦ le_max_right _ _

/-- Value of `totalSurplus P X 0` for nonnegative integrable $X_i$. -/
theorem totalSurplus_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {X : Fin n → Ω → ℝ} (hX_nn : ∀ i ω, 0 ≤ X i ω) :
    totalSurplus P X 0 = ∑ i : Fin n, ∫ ω, X i ω ∂P := by
  rw [totalSurplus_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  ext ω
  simp [hX_nn i ω]

/-- Monotonicity: `totalSurplus P X` is antitone in $\tau$. -/
theorem antitone_totalSurplus {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {X : Fin n → Ω → ℝ} (hX_meas : ∀ i, Measurable (X i)) (hX_nn : ∀ i ω, 0 ≤ X i ω)
    (hX_int : ∀ i, Integrable (X i) P) :
    AntitoneOn (totalSurplus P X) (Set.Ici 0) := by
  intro τ₁ hτ₁ τ₂ hτ₂ hle
  rw [totalSurplus_def, totalSurplus_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  refine integral_mono
    (integrable_pos_sub (hX_meas i) (hX_nn i) (hX_int i) hτ₂)
    (integrable_pos_sub (hX_meas i) (hX_nn i) (hX_int i) hτ₁) fun ω ↦ ?_
  exact max_le_max (sub_le_sub_left hle _) le_rfl

/-- Strict monotonicity of $\tau \mapsto R(\tau) - \tau$ on $[0, \infty)$. -/
theorem strictAntiOn_totalSurplus_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {X : Fin n → Ω → ℝ} (hX_meas : ∀ i, Measurable (X i)) (hX_nn : ∀ i ω, 0 ≤ X i ω)
    (hX_int : ∀ i, Integrable (X i) P) :
    StrictAntiOn (fun τ ↦ totalSurplus P X τ - τ) (Set.Ici 0) := by
  intro s hs t ht hst
  have hR : totalSurplus P X t ≤ totalSurplus P X s :=
    antitone_totalSurplus hX_meas hX_nn hX_int hs ht (le_of_lt hst)
  linarith

/-- Continuity of `totalSurplus P X` on $[0, \infty)$. -/
theorem continuousOn_totalSurplus {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {X : Fin n → Ω → ℝ} (hX_meas : ∀ i, Measurable (X i)) (hX_nn : ∀ i ω, 0 ≤ X i ω)
    (hX_int : ∀ i, Integrable (X i) P) :
    ContinuousOn (totalSurplus P X) (Set.Ici 0) := by
  have heq : totalSurplus P X = fun τ ↦ ∑ i : Fin n, ∫ ω, max (X i ω - τ) 0 ∂P :=
    funext (totalSurplus_def P X)
  rw [heq]
  refine continuousOn_sum_finset Finset.univ fun i _ ↦ ?_
  refine continuousOn_of_dominated
    (fun τ hτ ↦
      (integrable_pos_sub (hX_meas i) (hX_nn i) (hX_int i)
        (Set.mem_Ici.mp hτ)).aestronglyMeasurable)
    (fun τ hτ ↦ Filter.Eventually.of_forall fun ω ↦ ?_) (hX_int i)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  · rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith [hX_nn i ω, Set.mem_Ici.mp hτ]) (hX_nn i ω)
  · have hlip : Continuous (fun τ : ℝ ↦ max (X i ω - τ) 0) :=
      (continuous_const.sub continuous_id).max continuous_const
    exact hlip.continuousOn

/-- Vanishing at infinity: $R(\tau) \to 0$ as $\tau \to \infty$. -/
theorem tendsto_totalSurplus_atTop {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {X : Fin n → Ω → ℝ} (hX_meas : ∀ i, Measurable (X i)) (hX_nn : ∀ i ω, 0 ≤ X i ω)
    (hX_int : ∀ i, Integrable (X i) P) :
    Tendsto (totalSurplus P X) atTop (𝓝 0) := by
  have heq : totalSurplus P X = fun τ ↦ ∑ i : Fin n, ∫ ω, max (X i ω - τ) 0 ∂P :=
    funext (totalSurplus_def P X)
  rw [heq]
  refine tendsto_sum_finset_zero Finset.univ fun i _ ↦ ?_
  have h0 : Tendsto (fun τ : ℝ ↦ ∫ ω, max (X i ω - τ) 0 ∂P) atTop (𝓝 (∫ _ : Ω, (0 : ℝ) ∂P)) := by
    refine tendsto_integral_filter_of_dominated_convergence (X i)
      (Filter.eventually_of_mem (Filter.Ici_mem_atTop 0) fun τ hτ ↦
        (integrable_pos_sub (hX_meas i) (hX_nn i) (hX_int i)
          (Set.mem_Ici.mp hτ)).aestronglyMeasurable)
      (Filter.eventually_of_mem (Filter.Ici_mem_atTop 0) fun τ hτ ↦
        Filter.Eventually.of_forall fun ω ↦ ?_)
      (hX_int i) (Filter.Eventually.of_forall fun ω ↦ ?_)
    · rw [Real.norm_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith [hX_nn i ω, Set.mem_Ici.mp hτ]) (hX_nn i ω)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.Ici_mem_atTop (X i ω)] with τ hτ
      exact (max_eq_right (sub_nonpos.mpr hτ)).symm
  simpa using h0

/-- Existence and uniqueness of the balanced surplus fixed point $\tau^\star \ge 0$ satisfying
$\tau^\star = R(\tau^\star) = \sum_{i=1}^n \mathbb{E}[(X_i - \tau^\star)^+]$ (Section 3.2). -/
theorem existsUnique_balancedSurplusThreshold {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {X : Fin n → Ω → ℝ} (hX_meas : ∀ i, Measurable (X i)) (hX_nn : ∀ i ω, 0 ≤ X i ω)
    (hX_int : ∀ i, Integrable (X i) P) :
    ∃! τStar : ℝ, 0 ≤ τStar ∧ totalSurplus P X τStar = τStar := by
  let f : ℝ → ℝ := fun τ ↦ totalSurplus P X τ - τ
  have hf_cont : ContinuousOn f (Set.Ici 0) :=
    (continuousOn_totalSurplus hX_meas hX_nn hX_int).sub continuousOn_id
  have hf_anti : StrictAntiOn f (Set.Ici 0) :=
    strictAntiOn_totalSurplus_sub hX_meas hX_nn hX_int
  have hf0 : 0 ≤ f 0 := by
    simp only [f, sub_zero]
    exact totalSurplus_nonneg P X 0
  have hev_R : ∀ᶠ τ in atTop, totalSurplus P X τ < 1 :=
    (tendsto_order.mp (tendsto_totalSurplus_atTop hX_meas hX_nn hX_int)).2 1 zero_lt_one
  have hev : ∀ᶠ τ in atTop, f τ < 0 := by
    filter_upwards [hev_R, Filter.Ioi_mem_atTop 1] with τ hR hτ1
    have h1 : (1 : ℝ) < τ := hτ1
    dsimp [f]
    linarith
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.mp hev
  let T := max B 0
  have hT0 : 0 ≤ T := le_max_right B 0
  have hfT : f T ≤ 0 := le_of_lt (hB T (le_max_left B 0))
  obtain ⟨τStar, hτStar_mem, hτStar_eq⟩ :=
    intermediate_value_Icc' hT0 (hf_cont.mono Set.Icc_subset_Ici_self) ⟨hfT, hf0⟩
  refine ⟨τStar, ⟨hτStar_mem.1, sub_eq_zero.mp hτStar_eq⟩, ?_⟩
  rintro τ' ⟨hτ'0, hτ'eq⟩
  have hfz : f τ' = f τStar := by
    simp only [f, hτ'eq, sub_self, hτStar_eq]
  exact hf_anti.injOn hτ'0 hτStar_mem.1 hfz

/-- The unique balanced surplus threshold $\tau^\star \ge 0$ solving
$\tau^\star = R(\tau^\star)$. -/
noncomputable def balancedSurplusThreshold {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n : ℕ} (X : Fin n → Ω → ℝ) : ℝ :=
  Classical.epsilon fun τStar ↦ 0 ≤ τStar ∧ totalSurplus P X τStar = τStar

theorem balancedSurplusThreshold_spec {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {X : Fin n → Ω → ℝ} (hX_meas : ∀ i, Measurable (X i)) (hX_nn : ∀ i ω, 0 ≤ X i ω)
    (hX_int : ∀ i, Integrable (X i) P) :
    0 ≤ balancedSurplusThreshold P X ∧
      totalSurplus P X (balancedSurplusThreshold P X) = balancedSurplusThreshold P X :=
  Classical.epsilon_spec (existsUnique_balancedSurplusThreshold hX_meas hX_nn hX_int).exists

theorem balancedSurplusThreshold_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {X : Fin n → Ω → ℝ} (hX_meas : ∀ i, Measurable (X i)) (hX_nn : ∀ i ω, 0 ≤ X i ω)
    (hX_int : ∀ i, Integrable (X i) P) {τ : ℝ} (hτ : 0 ≤ τ)
    (heq : totalSurplus P X τ = τ) :
    balancedSurplusThreshold P X = τ :=
  (existsUnique_balancedSurplusThreshold hX_meas hX_nn hX_int).unique
    (balancedSurplusThreshold_spec hX_meas hX_nn hX_int) ⟨hτ, heq⟩

/-- Lower bound $\frac{1}{2}\mathbb{E}[\mathsf{M}] \le \tau^\star$ (Section 3.2). -/
theorem half_mean_le_balancedSurplusThreshold {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {X : Fin n → Ω → ℝ} (hX_meas : ∀ i, Measurable (X i))
    (hX_nn : ∀ i ω, 0 ≤ X i ω) (hX_int : ∀ i, Integrable (X i) P) :
    (1 / 2) * (∫ ω, prophetMax X ω ∂P) ≤ balancedSurplusThreshold P X := by
  obtain ⟨hτ0, hτeq⟩ := balancedSurplusThreshold_spec hX_meas hX_nn hX_int
  have hR := integral_prophetMax_sub_le_totalSurplus hX_meas hX_nn hX_int hτ0
  rw [hτeq] at hR
  linarith

/-- Balanced surplus threshold guarantee (Section 3.2):
$\mathbb{E}[\mathsf{ALG}(\tau^\star)] \ge \tau^\star \ge \frac{1}{2}\mathbb{E}[\mathsf{M}]$. -/
theorem balanced_surplus_threshold_prophet_ineq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {X : Fin n → Ω → ℝ} (hX_meas : ∀ i, Measurable (X i))
    (hX_nn : ∀ i ω, 0 ≤ X i ω) (hX_int : ∀ i, Integrable (X i) P)
    (hX_indep : iIndepFun X P) :
    (1 / 2) * (∫ ω, prophetMax X ω ∂P) ≤ balancedSurplusThreshold P X ∧
      balancedSurplusThreshold P X ≤
        ∫ ω, thresholdAlg X (fun _ ↦ balancedSurplusThreshold P X) ω ∂P := by
  obtain ⟨hτ0, hτeq⟩ := balancedSurplusThreshold_spec hX_meas hX_nn hX_int
  refine ⟨half_mean_le_balancedSurplusThreshold hX_meas hX_nn hX_int, ?_⟩
  have hcert := integral_thresholdAlg_ge_surplus_cert hX_meas hX_nn hX_int hX_indep hτ0
  rw [hτeq] at hcert
  linarith

/-- Every threshold $\tau \in [\frac{1}{2}\mathbb{E}[\mathsf{M}], \tau^\star]$ satisfies
$\mathbb{E}[\mathsf{ALG}(\tau)] \ge \tau \ge \frac{1}{2}\mathbb{E}[\mathsf{M}]$ (Section 3.2). -/
theorem interval_halfmean_balanced_prophet_ineq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {X : Fin n → Ω → ℝ} (hX_meas : ∀ i, Measurable (X i))
    (hX_nn : ∀ i ω, 0 ≤ X i ω) (hX_int : ∀ i, Integrable (X i) P)
    (hX_indep : iIndepFun X P) {τ : ℝ}
    (hτ_mem : τ ∈ Set.Icc ((1 / 2) * ∫ ω, prophetMax X ω ∂P) (balancedSurplusThreshold P X)) :
    (1 / 2) * (∫ ω, prophetMax X ω ∂P) ≤ ∫ ω, thresholdAlg X (fun _ ↦ τ) ω ∂P := by
  obtain ⟨hτStar0, hτStarEq⟩ := balancedSurplusThreshold_spec hX_meas hX_nn hX_int
  have hm_nn : 0 ≤ (1 / 2) * (∫ ω, prophetMax X ω ∂P) :=
    mul_nonneg (by norm_num) (integral_nonneg fun ω ↦ prophetMax_nonneg X ω)
  have hτ0 : 0 ≤ τ := le_trans hm_nn hτ_mem.1
  have hR_ge : τ ≤ totalSurplus P X τ := by
    calc τ ≤ balancedSurplusThreshold P X := hτ_mem.2
      _ = totalSurplus P X (balancedSurplusThreshold P X) := hτStarEq.symm
      _ ≤ totalSurplus P X τ :=
        antitone_totalSurplus hX_meas hX_nn hX_int hτ0 hτStar0 hτ_mem.2
  have hp_le : exceedProb P X τ ≤ 1 := by
    rw [exceedProb_def]
    exact measureReal_le_one
  have h1p_nn : 0 ≤ 1 - exceedProb P X τ := sub_nonneg.mpr hp_le
  have hcert := integral_thresholdAlg_ge_surplus_cert hX_meas hX_nn hX_int hX_indep hτ0
  calc (1 / 2) * (∫ ω, prophetMax X ω ∂P)
      ≤ τ := hτ_mem.1
    _ = exceedProb P X τ * τ + (1 - exceedProb P X τ) * τ := by ring
    _ ≤ exceedProb P X τ * τ + (1 - exceedProb P X τ) * totalSurplus P X τ := by gcongr
    _ ≤ ∫ ω, thresholdAlg X (fun _ ↦ τ) ω ∂P := hcert

end BalancedSurplus

section CertifiedInterval

/-- Certified interval of deterministic thresholds (Section 3.3): every
$$\tau \in \left[\min\left\{\tau_{\mathrm{med}}, \frac{1}{2}\mathbb{E}[\mathsf{M}]\right\},\
  \max\left\{\tau_{\mathrm{med}}, \tau^\star\right\}\right]$$
satisfies $\mathbb{E}[\mathsf{ALG}(\tau)] \ge \frac{1}{2}\mathbb{E}[\mathsf{M}]$. -/
theorem certified_deterministic_interval_prophet_ineq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {X : Fin n → Ω → ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (hX_nn : ∀ i ω, 0 ≤ X i ω)
    (hX_int : ∀ i, Integrable (X i) P) (hX_indep : iIndepFun X P) {τMed τ : ℝ}
    (hτMed : 0 ≤ τMed) (hpMed : exceedProb P X τMed = 1 / 2)
    (hτ_mem : τ ∈ Set.Icc (min τMed ((1 / 2) * ∫ ω, prophetMax X ω ∂P))
      (max τMed (balancedSurplusThreshold P X))) :
    (1 / 2) * (∫ ω, prophetMax X ω ∂P) ≤ ∫ ω, thresholdAlg X (fun _ ↦ τ) ω ∂P := by
  let m := (1 / 2) * ∫ ω, prophetMax X ω ∂P
  let τStar := balancedSurplusThreshold P X
  have hm_le_star : m ≤ τStar := half_mean_le_balancedSurplusThreshold hX_meas hX_nn hX_int
  rcases le_total τMed m with hle | hge
  · have hmin : min τMed m = τMed := min_eq_left hle
    have hmax : max τMed τStar = τStar := max_eq_right (le_trans hle hm_le_star)
    rw [hmin, hmax] at hτ_mem
    rcases le_total τ m with hτ_le | hτ_ge
    · refine interval_median_halfmean_prophet_ineq hX_meas hX_nn hX_int hX_indep hτMed hpMed ?_
      rw [min_eq_left hle, max_eq_right hle]
      exact ⟨hτ_mem.1, hτ_le⟩
    · exact interval_halfmean_balanced_prophet_ineq hX_meas hX_nn hX_int hX_indep
        ⟨hτ_ge, hτ_mem.2⟩
  · have hmin : min τMed m = m := min_eq_right hge
    rw [hmin] at hτ_mem
    rcases le_max_iff.mp hτ_mem.2 with hτ_le_med | hτ_le_star
    · refine interval_median_halfmean_prophet_ineq hX_meas hX_nn hX_int hX_indep hτMed hpMed ?_
      rw [min_eq_right hge, max_eq_left hge]
      exact ⟨hτ_mem.1, hτ_le_med⟩
    · exact interval_halfmean_balanced_prophet_ineq hX_meas hX_nn hX_int hX_indep
        ⟨hτ_mem.1, hτ_le_star⟩

end CertifiedInterval

end Papers.arxiv_2605_19871
