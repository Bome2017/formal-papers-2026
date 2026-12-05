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

public import PaperLib.Probability.Cdf.Basic
public import Papers.arxiv_2605_19871.RandomThresholds

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Quantile

/-!
# General Random Thresholds & Implementations (`arXiv:2605.19871`, Sections 4.3–4.4)

Formalizes Sections 4.3 and 4.4 of Jiechen Zhang, *Threshold Rules for the Classical Prophet
Inequality* (`arXiv:2605.19871`), proving the sufficient integrated dominance conditions
(`eq:general-random-surplus-certificate`, `eq:general-threshold-certificate`) and convex mixture
closure for general randomized thresholds (Section 4.3), as well as the three equivalent
implementations of $\tau \overset{d}{=} \mathsf{M}$ via independent samples, inverse-CDF quantile
sampling $F^{-1}(U)$, and full-instance simulation (Section 4.4).

## Main declarations

* `integral_threshold_part_eq`: threshold part identity
  $\mathbb{E}[\tau \mathbf{1}\{\mathsf{M} > \tau\}] = \int_{[0, \infty)} t(1 - F(t))\,d\mu_\tau(t)$.
* `certified_random_threshold_prophet_ineq`: sufficient integrated dominance conditions
  (`eq:general-random-surplus-certificate` and `eq:general-threshold-certificate`, Section 4.3).
* `convex_mixture_threshold_prophet_ineq`: convex mixtures $\alpha F + (1 - \alpha)\delta_{\tau_0}$
  of certified thresholds preserve the $1/2$ guarantee (Section 4.3).
* `sampleMaxThreshold`, `identDistrib_sampleMaxThreshold`, `sampleMax_threshold_prophet_ineq`:
  sample-max implementation $\tau := \max_i S_i$ from independent draws $S_i \overset{d}{=} X_i$
  (Section 4.4).
* `quantileThreshold`, `identDistrib_quantileThreshold`, `quantile_threshold_prophet_ineq`:
  inverse-CDF implementation $\tau := F^{-1}(U)$ for $U \sim \mathrm{Uniform}(0, 1)$ (Section 4.4).
* `simulator_threshold_prophet_ineq`: full-instance simulator implementation
  $\tau := \max_i \widetilde{X}_i$ for an independent copy $\widetilde{X} \overset{d}{=} X$
  (Section 4.4).

## Source correspondence

* `main.tex`:
  * Section 4.3 (Other randomized thresholds, lines 331–379):
    `integral_threshold_part_eq`, `certified_random_threshold_prophet_ineq`,
    `convex_mixture_threshold_prophet_ineq`.
  * Section 4.4 (Implementing the randomized analogue, lines 380–410):
    `sampleMaxThreshold`, `identDistrib_sampleMaxThreshold`, `sampleMax_threshold_prophet_ineq`,
    `quantileThreshold`, `identDistrib_quantileThreshold`, `quantile_threshold_prophet_ineq`,
    `simulator_threshold_prophet_ineq`.

## Formalization Notes

* None.
-/

@[expose] public section

namespace Papers.arxiv_2605_19871

open MeasureTheory ProbabilityTheory Finset Filter Topology

private lemma lintegral_finset_sum' {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) {f : ι → α → ENNReal} (hf : ∀ i ∈ s, Measurable (f i)) :
    (∫⁻ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x
      exact Finset.sum_insert ha
    rw [heq, lintegral_add_left (hf a (Finset.mem_insert_self a s)),
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

section ImplementationDefinitions

/-- Sample-max threshold $\tau := \max_{1 \le i \le n} S_i$ formed from independent samples
$S_i \overset{d}{=} X_i$ (Section 4.4). -/
def sampleMaxThreshold {Ω : Type*} {n : ℕ} (S : Fin n → Ω → ℝ) (ω : Ω) : ℝ :=
  prophetMax S ω

theorem sampleMaxThreshold_def {Ω : Type*} {n : ℕ} (S : Fin n → Ω → ℝ) :
    sampleMaxThreshold S = prophetMax S :=
  rfl

/-- Inverse-CDF threshold $\tau := F^{-1}(U)$ where $F^{-1}(u) := \inf\{x : F(x) \ge u\}$
(Section 4.4). -/
noncomputable def quantileThreshold {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ}
    (X : Fin n → Ω → ℝ) (U : Ω → ℝ) (ω : Ω) : ℝ :=
  genInvCdf (jointProdCdf P X) (U ω)

theorem quantileThreshold_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ}
    (X : Fin n → Ω → ℝ) (U : Ω → ℝ) :
    quantileThreshold P X U = fun ω ↦ genInvCdf (jointProdCdf P X) (U ω) :=
  rfl

end ImplementationDefinitions

end Papers.arxiv_2605_19871

public section

namespace Papers.arxiv_2605_19871

open MeasureTheory ProbabilityTheory Finset Filter Topology

section OtherRandomizedThresholds

/-- Helper: any cumulative distribution function `cdf μ` is monotone, hence Borel measurable. -/
private lemma measurable_cdf' (μ : Measure ℝ) : Measurable (cdf μ) :=
  (monotone_cdf μ).measurable

/-- Helper: any finite product of CDF values lies in `[0, 1]`. -/
private lemma prod_cdf_le_one {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ}
    (X : Fin n → Ω → ℝ) (s : Finset (Fin n)) (x : ℝ) :
    (∏ j ∈ s, (cdf (P.map (X j)) x : ℝ)) ≤ 1 :=
  (Finset.prod_induction (fun j ↦ (cdf (P.map (X j)) x : ℝ)) (fun y ↦ 0 ≤ y ∧ y ≤ 1)
    (fun _ _ ha hb ↦ ⟨mul_nonneg ha.1 hb.1,
      (mul_le_mul_of_nonneg_left hb.2 ha.1).trans (by simpa using ha.2)⟩)
    ⟨zero_le_one, le_rfl⟩
    (fun j _ ↦ ⟨cdf_nonneg (P.map (X j)) x, cdf_le_one (P.map (X j)) x⟩)).2

/-- Threshold part identity for any independent threshold $\tau \ge 0$:
$$\mathbb{E}[\tau \mathbf{1}\{\mathsf{M} > \tau\}]
  = \int_{[0, \infty)} t(1 - F(t))\,d\mu_\tau(t).$$ -/
theorem integral_threshold_part_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {X : Fin n → Ω → ℝ} (hX_meas : ∀ i, Measurable (X i))
    (hX_nn : ∀ i ω, 0 ≤ X i ω) (hX_int : ∀ i, Integrable (X i) P)
    (hX_indep : iIndepFun X P) {τ : Ω → ℝ} (hτ_meas : Measurable τ)
    (hτ_nn : ∀ ω, 0 ≤ τ ω) (hτ_indep : IndepFun τ (fun ω (i : Fin n) ↦ X i ω) P) :
    (∫ ω, (if τ ω < prophetMax X ω then τ ω else 0) ∂P) =
      ∫ t in Set.Ici 0, t * (1 - jointProdCdf P X t) ∂(P.map τ) := by
  let M := prophetMax X
  let μτ := P.map τ
  have hM_meas : Measurable M := measurable_prophetMax hX_meas
  have : IsProbabilityMeasure μτ :=
    ⟨by rw [Measure.map_apply hτ_meas MeasurableSet.univ, Set.preimage_univ]; exact measure_univ⟩
  have hτM_indep : IndepFun τ M P := by
    have hcomp : M = (fun v : Fin n → ℝ ↦ Finset.fold max 0 (fun i ↦ v i) Finset.univ) ∘
        (fun ω (i : Fin n) ↦ X i ω) := rfl
    rw [hcomp]
    refine hτ_indep.comp measurable_id ?_
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp_rw [Finset.fold_insert ha]
      exact (measurable_pi_apply a).max ih
  have hjoint : P.map (fun ω ↦ (τ ω, M ω)) = μτ.prod (P.map M) :=
    (indepFun_iff_map_prod_eq_prod_map_map hτ_meas.aemeasurable hM_meas.aemeasurable).mp hτM_indep
  let Ψ : ℝ × ℝ → ℝ := fun p ↦ if p.1 < p.2 then p.1 else 0
  have hΨ_meas : Measurable Ψ :=
    Measurable.ite (measurableSet_lt measurable_fst measurable_snd) measurable_fst measurable_const
  have hint_lhs : Integrable (fun ω ↦ Ψ (τ ω, M ω)) P := by
    refine Integrable.mono' (integrable_prophetMax hX_meas hX_nn hX_int)
      (hΨ_meas.comp (hτ_meas.prodMk hM_meas)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp [Ψ]
    split_ifs with h
    · rw [abs_of_nonneg (hτ_nn ω)]
      exact le_of_lt h
    · simp [prophetMax_nonneg X ω]
  have h_enn : (∫⁻ ω, ENNReal.ofReal (Ψ (τ ω, M ω)) ∂P) =
      ∫⁻ t in Set.Ici 0, ENNReal.ofReal (t * (1 - jointProdCdf P X t)) ∂μτ := by
    have h1 : (∫⁻ ω, ENNReal.ofReal (Ψ (τ ω, M ω)) ∂P) =
        ∫⁻ p, ENNReal.ofReal (Ψ p) ∂(P.map (fun ω ↦ (τ ω, M ω))) :=
      (lintegral_map hΨ_meas.ennreal_ofReal (hτ_meas.prodMk hM_meas)).symm
    rw [hjoint, lintegral_prod _ hΨ_meas.ennreal_ofReal.aemeasurable] at h1
    have hsupp : μτ (Set.Ici (0 : ℝ))ᶜ = 0 := by
      rw [Set.compl_Ici, Measure.map_apply hτ_meas measurableSet_Iio]
      have hemp : τ ⁻¹' Set.Iio 0 = ∅ := by
        ext ω
        simp [not_lt.mpr (hτ_nn ω)]
      rw [hemp]
      simp
    rw [← lintegral_add_compl
          (f := fun t : ℝ ↦ ∫⁻ y, ENNReal.ofReal (Ψ (t, y)) ∂(P.map M)) measurableSet_Ici,
      setLIntegral_measure_zero _ _ hsupp, add_zero] at h1
    refine h1.trans (setLIntegral_congr_fun measurableSet_Ici fun t ht ↦ ?_)
    have hinner : (∫⁻ y, ENNReal.ofReal (Ψ (t, y)) ∂(P.map M)) =
        ENNReal.ofReal t * (P.map M) (Set.Ioi t) := by
      have heq : (fun y ↦ ENNReal.ofReal (Ψ (t, y))) =
          Set.indicator (Set.Ioi t) (fun _ ↦ ENNReal.ofReal t) := by
        ext y
        by_cases hty : t < y <;> simp [Ψ, Set.indicator, hty]
      rw [heq, lintegral_indicator measurableSet_Ioi, setLIntegral_const]
    have hprob : (P.map M) (Set.Ioi t) = ENNReal.ofReal (1 - jointProdCdf P X t) := by
      have hcompl : Set.Ioi t = (Set.Iic t)ᶜ := Set.compl_Iic.symm
      have : IsProbabilityMeasure (P.map M) :=
        ⟨by
          rw [Measure.map_apply hM_meas MeasurableSet.univ, Set.preimage_univ]
          exact measure_univ⟩
      rw [hcompl, prob_compl_eq_one_sub measurableSet_Iic, ← ofReal_cdf,
        jointProdCdf_eq_cdf_prophetMax hX_meas hX_indep ht,
        ENNReal.ofReal_sub 1 (cdf_nonneg (P.map M) t), ENNReal.ofReal_one]
    rw [hinner, hprob, ENNReal.ofReal_mul ht]
  have h_rhs_meas : Measurable (fun t : ℝ ↦ t * (1 - jointProdCdf P X t)) :=
    measurable_id.mul (measurable_const.sub
      (Finset.measurable_fun_prod Finset.univ fun j _ ↦ measurable_cdf' (P.map (X j))))
  have ha_lhs := integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun ω ↦ by
      dsimp only [Pi.zero_apply, Ψ]
      split_ifs <;> linarith [hτ_nn ω])
    hint_lhs.aestronglyMeasurable
  have ha_rhs := integral_eq_lintegral_of_nonneg_ae (μ := μτ.restrict (Set.Ici 0))
    (ae_restrict_of_forall_mem measurableSet_Ici fun t ht ↦ by
      dsimp only [Pi.zero_apply]
      rw [jointProdCdf_def]
      exact mul_nonneg ht (sub_nonneg.mpr (prod_cdf_le_one P X Finset.univ t)))
    h_rhs_meas.aestronglyMeasurable
  rw [ha_lhs, ha_rhs, h_enn]

/-- Sufficient integrated dominance conditions for general randomized thresholds (Section 4.3,
`eq:general-random-surplus-certificate` and `eq:general-threshold-certificate`):
if an independent threshold $\tau \ge 0$ with law $\mu_\tau = \mathbb{P} \circ \tau^{-1}$ satisfies
1. $\int_{[0, x]} \prod_{j < i} F_j(t)\,d\mu_\tau(t) \ge \frac{1}{2} F(x) \prod_{j < i} F_j(x)$
   for all $i$ and $x \ge 0$, and
2. $\int_{[0, \infty)} t(1 - F(t))\,d\mu_\tau(t) \ge \int_{[0, \infty)} t(1 - F(t))\,d\mu_F(t)$,
then $\mathbb{E}[\mathsf{ALG}(\tau)] \ge \frac{1}{2}\mathbb{E}[\mathsf{M}]$. -/
theorem certified_random_threshold_prophet_ineq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {X : Fin n → Ω → ℝ} (hX_meas : ∀ i, Measurable (X i))
    (hX_nn : ∀ i ω, 0 ≤ X i ω) (hX_int : ∀ i, Integrable (X i) P)
    (hX_indep : iIndepFun X P) {τ : Ω → ℝ} (hτ_meas : Measurable τ)
    (hτ_nn : ∀ ω, 0 ≤ τ ω) (hτ_indep : IndepFun τ (fun ω (i : Fin n) ↦ X i ω) P)
    (h_noatoms : NullSingletonClass (P.map (prophetMax X)))
    (h_surplus_cert : ∀ (i : Fin n) {x : ℝ}, 0 ≤ x →
      (1 / 2) * jointProdCdf P X x * (∏ j ∈ Finset.Iio i, marginalCdf P X j x) ≤
        ∫ t in Set.Icc 0 x, (∏ j ∈ Finset.Iio i, marginalCdf P X j t) ∂(P.map τ))
    (h_thresh_cert :
      (∫ t in Set.Ici 0, t * (1 - jointProdCdf P X t) ∂(P.map (prophetMax X))) ≤
        ∫ t in Set.Ici 0, t * (1 - jointProdCdf P X t) ∂(P.map τ)) :
    (1 / 2) * (∫ ω, prophetMax X ω ∂P) ≤ ∫ ω, thresholdAlg X τ ω ∂P := by
  let M := prophetMax X
  have hM_meas : Measurable M := measurable_prophetMax hX_meas
  have hM_nn : ∀ ω, 0 ≤ M ω := prophetMax_nonneg X
  have hM_int : Integrable M P := integrable_prophetMax hX_meas hX_nn hX_int
  have h_decomp := integral_thresholdAlg_decomposition hX_meas hX_nn hX_int hτ_meas hτ_nn
  have h_tpart := integral_threshold_part_eq hX_meas hX_nn hX_int hX_indep hτ_meas hτ_nn hτ_indep
  let P2 : Measure (Ω × Ω) := P.prod P
  let X' : Fin n → Ω × Ω → ℝ := fun i p ↦ X i p.1
  let τ' : Ω × Ω → ℝ := fun p ↦ M p.2
  have hX'_meas : ∀ i, Measurable (X' i) := fun i ↦ (hX_meas i).comp measurable_fst
  have hX'_nn : ∀ i p, 0 ≤ X' i p := fun i p ↦ hX_nn i p.1
  have hX'_int : ∀ i, Integrable (X' i) P2 := fun i ↦ (hX_int i).comp_fst P
  have hX'_indep : iIndepFun X' P2 := by
    have : Nonempty Ω := by_contra fun h ↦ by
      have hemp : IsEmpty Ω := not_nonempty_iff.mp h
      have hp0 : P = 0 := @Measure.eq_zero_of_isEmpty Ω _ hemp P
      exact absurd (measure_univ (μ := P)) (by simp [hp0])
    rw [iIndepFun_iff] at hX_indep ⊢
    intro s f' hf'
    have hf_pre : ∀ i ∈ s, MeasurableSet[MeasurableSpace.comap (X i) inferInstance]
        ((fun ω ↦ (ω, Classical.arbitrary Ω)) ⁻¹' f' i) := by
      intro i hi
      rcases hf' i hi with ⟨B, hB, hBeq⟩
      refine ⟨B, hB, ?_⟩
      ext ω
      simp only [Set.mem_preimage]
      rw [← hBeq]
      rfl
    have hset_eq : (⋂ i ∈ s, f' i) =
        (⋂ i ∈ s, (fun ω ↦ (ω, Classical.arbitrary Ω)) ⁻¹' f' i) ×ˢ Set.univ := by
      ext ⟨ω₁, ω₂⟩
      simp only [Set.mem_iInter, Set.mem_prod, Set.mem_univ, and_true]
      refine forall₂_congr fun i hi ↦ ?_
      rcases hf' i hi with ⟨B, _, hBeq⟩
      rw [← hBeq]
      simp [X']
    have h_i_eq : ∀ i ∈ s,
        P ((fun ω ↦ (ω, Classical.arbitrary Ω)) ⁻¹' f' i) = P2 (f' i) := by
      intro i hi
      rcases hf' i hi with ⟨B, hB, hBeq⟩
      rw [← hBeq]
      have hpre : X' i ⁻¹' B = (X i ⁻¹' B) ×ˢ Set.univ := by
        ext ⟨ω₁, ω₂⟩
        simp [X']
      have hpre2 : (fun ω ↦ (ω, Classical.arbitrary Ω)) ⁻¹' ((X i ⁻¹' B) ×ˢ Set.univ) =
          X i ⁻¹' B := by
        ext ω
        simp
      rw [hpre, hpre2, Measure.prod_prod, measure_univ, mul_one]
    rw [hset_eq, Measure.prod_prod, measure_univ, mul_one, hX_indep s hf_pre]
    exact Finset.prod_congr rfl h_i_eq
  have hτ'_meas : Measurable τ' := hM_meas.comp measurable_snd
  have hτ'_nn : ∀ p, 0 ≤ τ' p := fun p ↦ hM_nn p.2
  have hτ'_id : IdentDistrib τ' (prophetMax X') P2 P2 := by
    refine ⟨hτ'_meas.aemeasurable, (measurable_prophetMax hX'_meas).aemeasurable, ?_⟩
    have hmap1 : P2.map τ' = P.map M := by
      have heq1 : τ' = M ∘ Prod.snd := rfl
      rw [heq1, ← Measure.map_map hM_meas measurable_snd, Measure.map_snd_prod, measure_univ,
        one_smul]
    have hmap2 : P2.map (prophetMax X') = P.map M := by
      have heq : prophetMax X' = M ∘ Prod.fst := rfl
      rw [heq, ← Measure.map_map hM_meas measurable_fst, Measure.map_fst_prod, measure_univ,
        one_smul]
    rw [hmap1, hmap2]
  have hτ'_indep : IndepFun τ' (fun p (i : Fin n) ↦ X' i p) P2 := by
    rw [indepFun_iff_map_prod_eq_prod_map_map hτ'_meas.aemeasurable
      (measurable_pi_iff.mpr hX'_meas).aemeasurable]
    have hmap1 : P2.map τ' = P.map M := by
      have heq1 : τ' = M ∘ Prod.snd := rfl
      rw [heq1, ← Measure.map_map hM_meas measurable_snd, Measure.map_snd_prod, measure_univ,
        one_smul]
    have hmap2 : P2.map (fun p (i : Fin n) ↦ X' i p) = P.map (fun ω (i : Fin n) ↦ X i ω) := by
      have heq : (fun p (i : Fin n) ↦ X' i p) = (fun ω (i : Fin n) ↦ X i ω) ∘ Prod.fst := rfl
      rw [heq, ← Measure.map_map (measurable_pi_iff.mpr hX_meas) measurable_fst,
        Measure.map_fst_prod, measure_univ, one_smul]
    have hcomp : (fun p : Ω × Ω ↦ (τ' p, fun i ↦ X' i p)) =
        Prod.swap ∘ Prod.map (fun ω (i : Fin n) ↦ X i ω) M := rfl
    rw [hcomp, ← Measure.map_map measurable_swap
          ((measurable_pi_iff.mpr hX_meas).prodMap hM_meas)]
    dsimp only [P2]
    rw [← Measure.map_prod_map P P (measurable_pi_iff.mpr hX_meas) hM_meas,
      Measure.prod_swap, hmap1, hmap2]
  have h_noties' : P2 {p | prophetMax X' p = τ' p} = 0 := by
    have hmeas_eq : MeasurableSet {p : Ω × Ω | prophetMax X' p = τ' p} :=
      measurableSet_eq_fun (measurable_prophetMax hX'_meas) hτ'_meas
    rw [Measure.prod_apply hmeas_eq]
    have h_ae0 : ∀ ω₁, P {ω₂ | prophetMax X' (ω₁, ω₂) = τ' (ω₁, ω₂)} = 0 := by
      intro ω₁
      have hsec : {ω₂ | prophetMax X' (ω₁, ω₂) = τ' (ω₁, ω₂)} = M ⁻¹' {M ω₁} := by
        ext ω₂
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
        change M ω₁ = M ω₂ ↔ M ω₂ = M ω₁
        exact eq_comm
      rw [hsec, ← Measure.map_apply hM_meas (measurableSet_singleton _)]
      exact h_noatoms.measure_singleton (M ω₁)
    change (∫⁻ ω₁, P {ω₂ | prophetMax X' (ω₁, ω₂) = τ' (ω₁, ω₂)} ∂P) = 0
    simp_rw [h_ae0]
    simp
  have h_ref_tpart :=
    integral_threshold_part_eq hX'_meas hX'_nn hX'_int hX'_indep hτ'_meas hτ'_nn hτ'_indep
  have h_surplus_ge : (1 / 2) * (∫ x in Set.Ioi 0, jointProdCdf P X x * (1 - jointProdCdf P X x)) ≤
      ∫ ω, ∑ i : Fin n, max (X i ω - τ ω) 0 * stopIndicator X τ i ω ∂P := by
    rw [(random_threshold_surplus_formula hX_meas hX_nn hX_int hX_indep hτ_meas hτ_nn hτ_indep).1,
      (random_threshold_surplus_formula hX_meas hX_nn hX_int hX_indep hτ_meas hτ_nn hτ_indep).2,
      ← integral_const_mul]
    have h_lhs_nn : ∀ x, 0 ≤ (1 / 2 : ℝ) * (jointProdCdf P X x * (1 - jointProdCdf P X x)) :=
      fun x ↦ by
        rw [jointProdCdf_def]
        exact mul_nonneg (by norm_num) (mul_nonneg
          (Finset.prod_nonneg fun j _ ↦ cdf_nonneg (P.map (X j)) x)
          (sub_nonneg.mpr (prod_cdf_le_one P X Finset.univ x)))
    have h_rhs_nn : ∀ x, 0 ≤ ∑ i : Fin n, (1 - marginalCdf P X i x) *
        (∫ t in Set.Icc 0 x, (∏ j ∈ Finset.Iio i, marginalCdf P X j t) ∂(P.map τ)) := fun x ↦
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (sub_nonneg.mpr (cdf_le_one (P.map (X i)) x))
        (integral_nonneg fun t ↦ Finset.prod_nonneg fun j _ ↦ cdf_nonneg (P.map (X j)) t)
    have h_pt : ∀ x ∈ Set.Ioi (0 : ℝ),
        (1 / 2 : ℝ) * (jointProdCdf P X x * (1 - jointProdCdf P X x)) ≤
          ∑ i : Fin n, (1 - marginalCdf P X i x) *
            (∫ t in Set.Icc 0 x, (∏ j ∈ Finset.Iio i, marginalCdf P X j t) ∂(P.map τ)) := by
      intro x hx
      calc (1 / 2 : ℝ) * (jointProdCdf P X x * (1 - jointProdCdf P X x))
          = (1 / 2) * jointProdCdf P X x *
              (∑ i : Fin n, (1 - marginalCdf P X i x) *
                ∏ j ∈ Finset.Iio i, marginalCdf P X j x) := by
            rw [telescoping_prod_cdf]
            ring
        _ = ∑ i : Fin n, (1 - marginalCdf P X i x) *
              ((1 / 2) * jointProdCdf P X x * ∏ j ∈ Finset.Iio i, marginalCdf P X j x) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ ≤ ∑ i : Fin n, (1 - marginalCdf P X i x) *
              (∫ t in Set.Icc 0 x, (∏ j ∈ Finset.Iio i, marginalCdf P X j t) ∂(P.map τ)) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            exact mul_le_mul_of_nonneg_left (h_surplus_cert i (le_of_lt hx))
              (sub_nonneg.mpr (cdf_le_one (P.map (X i)) x))
    have hc_eq : ∀ x ≥ 0, jointProdCdf P2 X' x = jointProdCdf P X x := fun x _ ↦ by
      rw [jointProdCdf_def, jointProdCdf_def]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [marginalCdf_def, marginalCdf_def]
      have hmap : P2.map (X' i) = P.map (X i) := by
        have heq : X' i = X i ∘ Prod.fst := rfl
        rw [heq, ← Measure.map_map (hX_meas i) measurable_fst, Measure.map_fst_prod, measure_univ,
          one_smul]
      rw [hmap]
    have hint_lhs : IntegrableOn
        (fun x ↦ (1 / 2 : ℝ) * (jointProdCdf P X x * (1 - jointProdCdf P X x)))
        (Set.Ioi 0) volume := by
      have hτ'_indep_M : IndepFun τ' (prophetMax X') P2 := by
        have hcomp : prophetMax X' =
            (fun v : Fin n → ℝ ↦ Finset.fold max 0 (fun i ↦ v i) Finset.univ) ∘
              (fun p (i : Fin n) ↦ X' i p) := rfl
        rw [hcomp]
        refine hτ'_indep.comp measurable_id ?_
        induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          simp_rw [Finset.fold_insert ha]
          exact (measurable_pi_apply a).max ih
      have h_iid_eq :=
        integral_pos_sub_iid_eq hX'_meas hX'_nn hX'_int hX'_indep hτ'_meas hτ'_nn hτ'_id hτ'_indep_M
      have hmeas_l : Measurable
          (fun x ↦ (1 / 2 : ℝ) * (jointProdCdf P X x * (1 - jointProdCdf P X x))) :=
        measurable_const.mul ((Finset.measurable_fun_prod Finset.univ fun j _ ↦
          measurable_cdf' (P.map (X j))).mul (measurable_const.sub
            (Finset.measurable_fun_prod Finset.univ fun j _ ↦ measurable_cdf' (P.map (X j)))))
      refine ⟨hmeas_l.aestronglyMeasurable, ?_⟩
      have hint_m2 : Integrable (fun p ↦ max (prophetMax X' p - τ' p) (0 : ℝ)) P2 :=
        ((integrable_prophetMax hX'_meas hX'_nn hX'_int).sub
          (hτ'_id.integrable_iff.mpr
            (integrable_prophetMax hX'_meas hX'_nn hX'_int))).sup (integrable_zero _ _ _)
      have h_fin : (∫⁻ x in Set.Ioi 0,
            ENNReal.ofReal (jointProdCdf P X x * (1 - jointProdCdf P X x))) < ⊤ := by
        have h_le_tail : ∀ x ∈ Set.Ioi (0 : ℝ),
            ENNReal.ofReal (jointProdCdf P X x * (1 - jointProdCdf P X x)) ≤
              ∫⁻ ω, Set.indicator {(x, ω) : ℝ × Ω | x < M ω} (1 : ℝ × Ω → ENNReal) (x, ω) ∂P := by
          intro x hx
          have h01 : 0 ≤ jointProdCdf P X x ∧ jointProdCdf P X x ≤ 1 := by
            rw [jointProdCdf_def]
            exact ⟨Finset.prod_nonneg fun j _ ↦ cdf_nonneg (P.map (X j)) x,
              prod_cdf_le_one P X Finset.univ x⟩
          have hle1 : jointProdCdf P X x * (1 - jointProdCdf P X x) ≤ 1 - cdf (P.map M) x := by
            rw [← jointProdCdf_eq_cdf_prophetMax hX_meas hX_indep (le_of_lt hx)]
            nlinarith
          have h_ind_eq :
              (∫⁻ ω, Set.indicator {(x, ω) : ℝ × Ω | x < M ω} (1 : ℝ × Ω → ENNReal) (x, ω) ∂P) =
                ENNReal.ofReal (1 - cdf (P.map M) x) := by
            have heq_set : (fun ω ↦ Set.indicator {(x, ω) : ℝ × Ω | x < M ω}
                (1 : ℝ × Ω → ENNReal) (x, ω)) =
                Set.indicator (M ⁻¹' Set.Ioi x) (fun _ ↦ (1 : ENNReal)) := by
              ext ω
              by_cases hlt : x < M ω <;> simp [Set.indicator, hlt]
            have : IsProbabilityMeasure (P.map M) :=
              ⟨by
                rw [Measure.map_apply hM_meas MeasurableSet.univ, Set.preimage_univ]
                exact measure_univ⟩
            rw [heq_set, lintegral_indicator (hM_meas measurableSet_Ioi), setLIntegral_const,
              one_mul, ← Measure.map_apply hM_meas measurableSet_Ioi,
              show Set.Ioi x = (Set.Iic x)ᶜ from Set.compl_Iic.symm,
              prob_compl_eq_one_sub measurableSet_Iic, ← ofReal_cdf,
              ENNReal.ofReal_sub 1 (cdf_nonneg (P.map M) x), ENNReal.ofReal_one]
          rw [h_ind_eq]
          exact ENNReal.ofReal_le_ofReal hle1
        have h_swap : (∫⁻ x in Set.Ioi (0 : ℝ),
              ∫⁻ ω, Set.indicator {(x, ω) : ℝ × Ω | x < M ω} (1 : ℝ × Ω → ENNReal) (x, ω) ∂P) =
            ∫⁻ ω, ∫⁻ x in Set.Ioi (0 : ℝ),
              Set.indicator {(x, ω) : ℝ × Ω | x < M ω} (1 : ℝ × Ω → ENNReal) (x, ω) ∂volume ∂P :=
          lintegral_lintegral_swap
            (measurable_const.indicator
              (measurableSet_lt measurable_fst (hM_meas.comp measurable_snd))).aemeasurable
        have h_inner_vol : ∀ ω, (∫⁻ x in Set.Ioi (0 : ℝ),
              Set.indicator {(x, ω) : ℝ × Ω | x < M ω} (1 : ℝ × Ω → ENNReal) (x, ω) ∂volume) =
            ENNReal.ofReal (M ω) := by
          intro ω
          have heq_s : (fun x ↦ Set.indicator {(x, ω) : ℝ × Ω | x < M ω}
              (1 : ℝ × Ω → ENNReal) (x, ω)) =
              Set.indicator (Set.Iio (M ω)) (fun _ ↦ (1 : ENNReal)) := by
            ext x
            by_cases hlt : x < M ω <;> simp [Set.indicator, hlt]
          rw [heq_s, lintegral_indicator measurableSet_Iio,
            Measure.restrict_restrict measurableSet_Iio,
            Set.inter_comm, Set.Ioi_inter_Iio, setLIntegral_const, one_mul, Real.volume_Ioo,
            sub_zero]
        calc ∫⁻ x in Set.Ioi (0 : ℝ),
              ENNReal.ofReal (jointProdCdf P X x * (1 - jointProdCdf P X x))
            ≤ ∫⁻ x in Set.Ioi (0 : ℝ),
                ∫⁻ ω, Set.indicator {(x, ω) : ℝ × Ω | x < M ω} (1 : ℝ × Ω → ENNReal) (x, ω) ∂P :=
              setLIntegral_mono' measurableSet_Ioi h_le_tail
          _ = ∫⁻ ω, ENNReal.ofReal (M ω) ∂P := by
              rw [h_swap]
              simp_rw [h_inner_vol]
          _ = ∫⁻ ω, ‖M ω‖ₑ ∂P :=
              lintegral_congr fun ω ↦ by rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hM_nn ω)]
          _ < ⊤ := hM_int.2
      calc ∫⁻ x in Set.Ioi (0 : ℝ),
            ‖(1 / 2 : ℝ) * (jointProdCdf P X x * (1 - jointProdCdf P X x))‖ₑ
          = ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (1 / 2 : ℝ) *
              ENNReal.ofReal (jointProdCdf P X x * (1 - jointProdCdf P X x)) :=
            lintegral_congr fun x ↦ by
              rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (h_lhs_nn x),
                ENNReal.ofReal_mul (by norm_num)]
        _ = ENNReal.ofReal (1 / 2 : ℝ) *
              ∫⁻ x in Set.Ioi (0 : ℝ),
                ENNReal.ofReal (jointProdCdf P X x * (1 - jointProdCdf P X x)) :=
            lintegral_const_mul _ ((Finset.measurable_fun_prod Finset.univ fun j _ ↦
              measurable_cdf' (P.map (X j))).mul (measurable_const.sub
                (Finset.measurable_fun_prod Finset.univ fun j _ ↦
                  measurable_cdf' (P.map (X j))))).ennreal_ofReal
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top h_fin
    have hint_rhs : IntegrableOn (fun x ↦ ∑ i : Fin n, (1 - marginalCdf P X i x) *
        (∫ t in Set.Icc 0 x, (∏ j ∈ Finset.Iio i, marginalCdf P X j t) ∂(P.map τ)))
        (Set.Ioi 0) volume := by
      have h_meas_int : ∀ i : Fin n, Measurable
          (fun x : ℝ ↦ ∫ t in Set.Icc 0 x,
            (∏ j ∈ Finset.Iio i, marginalCdf P X j t) ∂(P.map τ)) := by
        intro i
        refine Monotone.measurable fun x y hxy ↦ ?_
        have h_int_y : IntegrableOn (fun t ↦ ∏ j ∈ Finset.Iio i, marginalCdf P X j t)
            (Set.Icc 0 y) (P.map τ) := by
          refine Integrable.integrableOn (Integrable.mono' (integrable_const (1 : ℝ))
            (Finset.measurable_fun_prod (Finset.Iio i) fun j _ ↦
              measurable_cdf' (P.map (X j))).aestronglyMeasurable
            (Filter.Eventually.of_forall fun t ↦ ?_))
          simp_rw [marginalCdf_def]
          rw [Real.norm_of_nonneg (Finset.prod_nonneg fun j _ ↦ cdf_nonneg (P.map (X j)) t)]
          exact prod_cdf_le_one P X (Finset.Iio i) t
        exact setIntegral_mono_set h_int_y
          (Filter.Eventually.of_forall fun t ↦
            Finset.prod_nonneg fun j _ ↦ cdf_nonneg (P.map (X j)) t)
          (Filter.Eventually.of_forall fun t ht ↦ ⟨ht.1, le_trans ht.2 hxy⟩)
      have h_meas2 : Measurable (fun x : ℝ ↦ ∑ i : Fin n, (1 - marginalCdf P X i x) *
          (∫ t in Set.Icc 0 x, (∏ j ∈ Finset.Iio i, marginalCdf P X j t) ∂(P.map τ))) :=
        Finset.measurable_sum Finset.univ fun i _ ↦
          (measurable_const.sub (measurable_cdf' (P.map (X i)))).mul (h_meas_int i)
      refine ⟨h_meas2.aestronglyMeasurable, ?_⟩
      have heq_norm : ∀ x, ‖∑ i : Fin n, (1 - marginalCdf P X i x) *
            (∫ t in Set.Icc 0 x, (∏ j ∈ Finset.Iio i, marginalCdf P X j t) ∂(P.map τ))‖ₑ =
          ENNReal.ofReal (∑ i : Fin n, (1 - marginalCdf P X i x) *
            (∫ t in Set.Icc 0 x, (∏ j ∈ Finset.Iio i, marginalCdf P X j t) ∂(P.map τ))) :=
        fun x ↦ by
          rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (h_rhs_nn x)]
      rw [HasFiniteIntegral, lintegral_congr fun x ↦ heq_norm x]
      have h_le_sum : ∀ x ∈ Set.Ioi (0 : ℝ),
          ENNReal.ofReal (∑ i : Fin n, (1 - marginalCdf P X i x) *
            (∫ t in Set.Icc 0 x, (∏ j ∈ Finset.Iio i, marginalCdf P X j t) ∂(P.map τ))) ≤
          ∑ i : Fin n, ∫⁻ ω, Set.indicator {(x, ω) : ℝ × Ω | x < X i ω}
            (1 : ℝ × Ω → ENNReal) (x, ω) ∂P := by
        intro x _
        have h_term : ∀ i : Fin n,
            (1 - marginalCdf P X i x) *
              (∫ t in Set.Icc 0 x, (∏ j ∈ Finset.Iio i, marginalCdf P X j t) ∂(P.map τ)) ≤
            1 - cdf (P.map (X i)) x := by
          intro i
          have h_int_le1 :
              (∫ t in Set.Icc 0 x, (∏ j ∈ Finset.Iio i, marginalCdf P X j t) ∂(P.map τ)) ≤ 1 := by
            have : IsProbabilityMeasure (P.map τ) :=
              ⟨by
                rw [Measure.map_apply hτ_meas MeasurableSet.univ, Set.preimage_univ]
                exact measure_univ⟩
            have hle_const :
                (∫ t in Set.Icc 0 x, (∏ j ∈ Finset.Iio i, marginalCdf P X j t) ∂(P.map τ)) ≤
                  ∫ t in Set.Icc 0 x, (1 : ℝ) ∂(P.map τ) := by
              refine setIntegral_mono_on
                (Integrable.integrableOn (Integrable.mono' (integrable_const (1 : ℝ))
                  (Finset.measurable_fun_prod (Finset.Iio i) fun j _ ↦
                    measurable_cdf' (P.map (X j))).aestronglyMeasurable
                  (Filter.Eventually.of_forall fun t ↦ by
                    simp_rw [marginalCdf_def]
                    rw [Real.norm_of_nonneg
                      (Finset.prod_nonneg fun j _ ↦ cdf_nonneg (P.map (X j)) t)]
                    exact prod_cdf_le_one P X (Finset.Iio i) t)))
                (integrableOn_const (hs := measure_ne_top _ _))
                measurableSet_Icc
                (fun t _ ↦ prod_cdf_le_one P X (Finset.Iio i) t)
            refine hle_const.trans ?_
            rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real]
            calc ((P.map τ) (Set.Icc 0 x)).toReal
                ≤ ((P.map τ) Set.univ).toReal :=
                  ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.subset_univ _))
              _ = 1 := by simp
          calc (1 - marginalCdf P X i x) *
                (∫ t in Set.Icc 0 x, (∏ j ∈ Finset.Iio i, marginalCdf P X j t) ∂(P.map τ))
              ≤ (1 - marginalCdf P X i x) * 1 :=
                mul_le_mul_of_nonneg_left h_int_le1 (sub_nonneg.mpr (cdf_le_one (P.map (X i)) x))
            _ = 1 - cdf (P.map (X i)) x := by rw [marginalCdf_def, mul_one]
        have h_sum_le : (∑ i : Fin n, (1 - marginalCdf P X i x) *
              (∫ t in Set.Icc 0 x, (∏ j ∈ Finset.Iio i, marginalCdf P X j t) ∂(P.map τ))) ≤
            ∑ i : Fin n, (1 - cdf (P.map (X i)) x) :=
          Finset.sum_le_sum fun i _ ↦ h_term i
        calc ENNReal.ofReal (∑ i : Fin n, (1 - marginalCdf P X i x) *
              (∫ t in Set.Icc 0 x, (∏ j ∈ Finset.Iio i, marginalCdf P X j t) ∂(P.map τ)))
            ≤ ENNReal.ofReal (∑ i : Fin n, (1 - cdf (P.map (X i)) x)) :=
              ENNReal.ofReal_le_ofReal h_sum_le
          _ = ∑ i : Fin n, ENNReal.ofReal (1 - cdf (P.map (X i)) x) :=
              ENNReal.ofReal_sum_of_nonneg fun i _ ↦ sub_nonneg.mpr (cdf_le_one (P.map (X i)) x)
          _ = ∑ i : Fin n, ∫⁻ ω, Set.indicator {(x, ω) : ℝ × Ω | x < X i ω}
                (1 : ℝ × Ω → ENNReal) (x, ω) ∂P := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              have heq_set : (fun ω ↦ Set.indicator {(x, ω) : ℝ × Ω | x < X i ω}
                  (1 : ℝ × Ω → ENNReal) (x, ω)) =
                  Set.indicator (X i ⁻¹' Set.Ioi x) (fun _ ↦ (1 : ENNReal)) := by
                ext ω
                by_cases hlt : x < X i ω <;> simp [Set.indicator, hlt]
              have : IsProbabilityMeasure (P.map (X i)) :=
                ⟨by
                  rw [Measure.map_apply (hX_meas i) MeasurableSet.univ, Set.preimage_univ]
                  exact measure_univ⟩
              rw [heq_set, lintegral_indicator ((hX_meas i) measurableSet_Ioi), setLIntegral_const,
                one_mul, ← Measure.map_apply (hX_meas i) measurableSet_Ioi,
                show Set.Ioi x = (Set.Iic x)ᶜ from Set.compl_Iic.symm,
                prob_compl_eq_one_sub measurableSet_Iic, ← ofReal_cdf,
                ENNReal.ofReal_sub 1 (cdf_nonneg (P.map (X i)) x), ENNReal.ofReal_one]
      calc ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (∑ i : Fin n, (1 - marginalCdf P X i x) *
            (∫ t in Set.Icc 0 x, (∏ j ∈ Finset.Iio i, marginalCdf P X j t) ∂(P.map τ)))
          ≤ ∫⁻ x in Set.Ioi (0 : ℝ),
              ∑ i : Fin n, ∫⁻ ω, Set.indicator {(x, ω) : ℝ × Ω | x < X i ω}
                (1 : ℝ × Ω → ENNReal) (x, ω) ∂P :=
            setLIntegral_mono' measurableSet_Ioi h_le_sum
        _ = ∑ i : Fin n, ∫⁻ x in Set.Ioi (0 : ℝ),
              ∫⁻ ω, Set.indicator {(x, ω) : ℝ × Ω | x < X i ω}
                (1 : ℝ × Ω → ENNReal) (x, ω) ∂P :=
            lintegral_finset_sum' _ Finset.univ fun i _ ↦
              (measurable_const.indicator
                (measurableSet_lt measurable_fst
                  ((hX_meas i).comp measurable_snd))).lintegral_prod_right'
        _ < ⊤ := by
            refine ENNReal.sum_lt_top.mpr fun i _ ↦ ?_
            have h_swap : (∫⁻ x in Set.Ioi (0 : ℝ),
                  ∫⁻ ω, Set.indicator {(x, ω) : ℝ × Ω | x < X i ω}
                    (1 : ℝ × Ω → ENNReal) (x, ω) ∂P) =
                ∫⁻ ω, ∫⁻ x in Set.Ioi (0 : ℝ),
                  Set.indicator {(x, ω) : ℝ × Ω | x < X i ω}
                    (1 : ℝ × Ω → ENNReal) (x, ω) ∂volume ∂P :=
              lintegral_lintegral_swap
                (measurable_const.indicator
                  (measurableSet_lt measurable_fst ((hX_meas i).comp measurable_snd))).aemeasurable
            have h_inner_vol : ∀ ω, (∫⁻ x in Set.Ioi (0 : ℝ),
                  Set.indicator {(x, ω) : ℝ × Ω | x < X i ω}
                    (1 : ℝ × Ω → ENNReal) (x, ω) ∂volume) =
                ENNReal.ofReal (X i ω) := by
              intro ω
              have heq_s : (fun x ↦ Set.indicator {(x, ω) : ℝ × Ω | x < X i ω}
                  (1 : ℝ × Ω → ENNReal) (x, ω)) =
                  Set.indicator (Set.Iio (X i ω)) (fun _ ↦ (1 : ENNReal)) := by
                ext x
                by_cases hlt : x < X i ω <;> simp [Set.indicator, hlt]
              rw [heq_s, lintegral_indicator measurableSet_Iio,
                Measure.restrict_restrict measurableSet_Iio,
                Set.inter_comm, Set.Ioi_inter_Iio, setLIntegral_const, one_mul, Real.volume_Ioo,
                sub_zero]
            rw [h_swap]
            simp_rw [h_inner_vol]
            have h_enorm : (∫⁻ ω, ENNReal.ofReal (X i ω) ∂P) = ∫⁻ ω, ‖X i ω‖ₑ ∂P :=
              lintegral_congr fun ω ↦ by
                rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hX_nn i ω)]
            rw [h_enorm]
            exact (hX_int i).2
    exact setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioi h_pt
  have hM'_int_eq : (∫ p, prophetMax X' p ∂P2) = ∫ ω, prophetMax X ω ∂P := by
    change (∫ p, M (Prod.fst p) ∂P2) = ∫ ω, M ω ∂P
    rw [← integral_map measurable_fst.aemeasurable hM_meas.aestronglyMeasurable,
      Measure.map_fst_prod, measure_univ, one_smul]
  have h_ref_tpart_eq : (∫ t in Set.Ici 0, t * (1 - jointProdCdf P2 X' t) ∂(P2.map τ')) =
      ∫ t in Set.Ici 0, t * (1 - jointProdCdf P X t) ∂(P.map M) := by
    have hmap : P2.map τ' = P.map M := by
      have heq1 : τ' = M ∘ Prod.snd := rfl
      rw [heq1, ← Measure.map_map hM_meas measurable_snd, Measure.map_snd_prod, measure_univ,
        one_smul]
    rw [hmap]
    refine setIntegral_congr_fun measurableSet_Ici fun t _ ↦ ?_
    congr 2
    rw [jointProdCdf_def, jointProdCdf_def]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [marginalCdf_def, marginalCdf_def]
    have hmap_i : P2.map (X' i) = P.map (X i) := by
      have heq : X' i = X i ∘ Prod.fst := rfl
      rw [heq, ← Measure.map_map (hX_meas i) measurable_fst, Measure.map_fst_prod, measure_univ,
        one_smul]
    rw [hmap_i]
  have h_ref_iid_eq : (∫ p, max (prophetMax X' p - τ' p) (0 : ℝ) ∂P2) =
      ∫ x in Set.Ioi 0, jointProdCdf P X x * (1 - jointProdCdf P X x) := by
    have hτ'_indep_M : IndepFun τ' (prophetMax X') P2 := by
      have hcomp : prophetMax X' =
          (fun v : Fin n → ℝ ↦ Finset.fold max 0 (fun i ↦ v i) Finset.univ) ∘
            (fun p (i : Fin n) ↦ X' i p) := rfl
      rw [hcomp]
      refine hτ'_indep.comp measurable_id ?_
      induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        simp_rw [Finset.fold_insert ha]
        exact (measurable_pi_apply a).max ih
    rw [integral_pos_sub_iid_eq hX'_meas hX'_nn hX'_int hX'_indep hτ'_meas hτ'_nn hτ'_id
      hτ'_indep_M]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    have hc_eq : jointProdCdf P2 X' x = jointProdCdf P X x := by
      rw [jointProdCdf_def, jointProdCdf_def]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [marginalCdf_def, marginalCdf_def]
      have hmap_i : P2.map (X' i) = P.map (X i) := by
        have heq : X' i = X i ∘ Prod.fst := rfl
        rw [heq, ← Measure.map_map (hX_meas i) measurable_fst, Measure.map_fst_prod, measure_univ,
          one_smul]
      rw [hmap_i]
    rw [hc_eq]
  have h_half_M' : (1 / 2 : ℝ) * (∫ p, prophetMax X' p ∂P2) =
      (∫ p, (if τ' p < prophetMax X' p then τ' p else 0) ∂P2) +
        (1 / 2 : ℝ) * (∫ p, max (prophetMax X' p - τ' p) (0 : ℝ) ∂P2) := by
    have hswap : P2.map Prod.swap = P2 := Measure.prod_swap
    have hM'_meas : Measurable (prophetMax X') := measurable_prophetMax hX'_meas
    have h_int_M' : Integrable (prophetMax X') P2 := integrable_prophetMax hX'_meas hX'_nn hX'_int
    have h_int_τ' : Integrable τ' P2 := hτ'_id.integrable_iff.mpr h_int_M'
    have h_int_t1 : Integrable (fun p ↦ if τ' p < prophetMax X' p then τ' p else 0) P2 := by
      refine Integrable.mono' h_int_M'
        (Measurable.ite (measurableSet_lt hτ'_meas hM'_meas)
          hτ'_meas measurable_const).aestronglyMeasurable
        (Filter.Eventually.of_forall fun p ↦ ?_)
      split_ifs with h
      · rw [Real.norm_of_nonneg (hτ'_nn p)]
        exact le_of_lt h
      · simp [prophetMax_nonneg X' p]
    have h_int_t2 :
        Integrable (fun p ↦ if prophetMax X' p < τ' p then prophetMax X' p else 0) P2 := by
      refine Integrable.mono' h_int_τ'
        (Measurable.ite (measurableSet_lt hM'_meas hτ'_meas)
          hM'_meas measurable_const).aestronglyMeasurable
        (Filter.Eventually.of_forall fun p ↦ ?_)
      split_ifs with h
      · rw [Real.norm_of_nonneg (prophetMax_nonneg X' p)]
        exact le_of_lt h
      · simp [hτ'_nn p]
    have h_int_s1 : Integrable (fun p ↦ max (prophetMax X' p - τ' p) (0 : ℝ)) P2 :=
      (h_int_M'.sub h_int_τ').sup (integrable_zero _ _ _)
    have h_int_s2 : Integrable (fun p ↦ max (τ' p - prophetMax X' p) (0 : ℝ)) P2 :=
      (h_int_τ'.sub h_int_M').sup (integrable_zero _ _ _)
    have heq_Mτ : (∫ p, τ' p ∂P2) = ∫ p, prophetMax X' p ∂P2 := hτ'_id.integral_eq
    have heq_t : (∫ p, (if prophetMax X' p < τ' p then prophetMax X' p else 0) ∂P2) =
        ∫ p, (if τ' p < prophetMax X' p then τ' p else 0) ∂P2 := by
      have hm := (integral_map measurable_swap.aemeasurable
        (by rw [hswap]; exact h_int_t1.aestronglyMeasurable)).symm
      rw [hswap] at hm
      exact hm
    have heq_s : (∫ p, max (τ' p - prophetMax X' p) (0 : ℝ) ∂P2) =
        ∫ p, max (prophetMax X' p - τ' p) (0 : ℝ) ∂P2 := by
      have hm := (integral_map measurable_swap.aemeasurable
        (by rw [hswap]; exact h_int_s1.aestronglyMeasurable)).symm
      rw [hswap] at hm
      exact hm
    have hae_ne : ∀ᵐ p ∂P2, prophetMax X' p ≠ τ' p := by
      rw [ae_iff]
      simpa [Classical.not_not] using h_noties'
    have hae_id : (fun p ↦ (if τ' p < prophetMax X' p then τ' p else 0) +
          (if prophetMax X' p < τ' p then prophetMax X' p else 0) +
          ((1 / 2 : ℝ) * max (prophetMax X' p - τ' p) 0 +
            (1 / 2 : ℝ) * max (τ' p - prophetMax X' p) 0)) =ᵐ[P2]
        fun p ↦ (1 / 2 : ℝ) * (prophetMax X' p + τ' p) := by
      filter_upwards [hae_ne] with p hp
      rcases lt_or_gt_of_ne hp with hlt | hgt
      · have h1 : (if τ' p < prophetMax X' p then τ' p else 0) = 0 :=
          ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (le_of_lt hlt))
        have h2 : (if prophetMax X' p < τ' p then prophetMax X' p else 0) = prophetMax X' p :=
          ite_eq_left_iff.mpr fun h ↦ absurd hlt h
        have h3 : max (prophetMax X' p - τ' p) 0 = 0 :=
          max_eq_right (sub_nonpos.mpr (le_of_lt hlt))
        have h4 : max (τ' p - prophetMax X' p) 0 = τ' p - prophetMax X' p :=
          max_eq_left (sub_nonneg.mpr (le_of_lt hlt))
        rw [h1, h2, h3, h4]
        ring
      · have h1 : (if τ' p < prophetMax X' p then τ' p else 0) = τ' p :=
          ite_eq_left_iff.mpr fun h ↦ absurd hgt h
        have h2 : (if prophetMax X' p < τ' p then prophetMax X' p else 0) = 0 :=
          ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (le_of_lt hgt))
        have h3 : max (prophetMax X' p - τ' p) 0 = prophetMax X' p - τ' p :=
          max_eq_left (sub_nonneg.mpr (le_of_lt hgt))
        have h4 : max (τ' p - prophetMax X' p) 0 = 0 :=
          max_eq_right (sub_nonpos.mpr (le_of_lt hgt))
        rw [h1, h2, h3, h4]
        ring
    have hint_eq := integral_congr_ae hae_id
    have h_lhs_sum : (∫ p, (if τ' p < prophetMax X' p then τ' p else 0) +
          (if prophetMax X' p < τ' p then prophetMax X' p else 0) +
          ((1 / 2 : ℝ) * max (prophetMax X' p - τ' p) 0 +
            (1 / 2 : ℝ) * max (τ' p - prophetMax X' p) 0) ∂P2) =
        2 * (∫ p, (if τ' p < prophetMax X' p then τ' p else 0) ∂P2) +
          (∫ p, max (prophetMax X' p - τ' p) (0 : ℝ) ∂P2) := by
      have ha := integral_add (h_int_t1.add h_int_t2)
        ((h_int_s1.const_mul (1 / 2)).add (h_int_s2.const_mul (1 / 2)))
      have hb := integral_add h_int_t1 h_int_t2
      have hc := integral_add (h_int_s1.const_mul (1 / 2)) (h_int_s2.const_mul (1 / 2))
      dsimp only [Pi.add_apply] at ha hb hc
      rw [ha, hb, hc, integral_const_mul, integral_const_mul, heq_t, heq_s]
      ring
    have h_rhs_sum : (∫ p, (1 / 2 : ℝ) * (prophetMax X' p + τ' p) ∂P2) =
        ∫ p, prophetMax X' p ∂P2 := by
      rw [integral_const_mul, integral_add h_int_M' h_int_τ', heq_Mτ]
      ring
    linarith
  have h_ind_ite : (∫ ω, Set.indicator {ω' | τ ω' < prophetMax X ω'} τ ω ∂P) =
      ∫ ω, (if τ ω < prophetMax X ω then τ ω else 0) ∂P :=
    integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ Set.indicator_apply _ _ _)
  calc (1 / 2 : ℝ) * (∫ ω, prophetMax X ω ∂P)
      = (1 / 2 : ℝ) * (∫ p, prophetMax X' p ∂P2) := by rw [hM'_int_eq]
    _ = (∫ p, (if τ' p < prophetMax X' p then τ' p else 0) ∂P2) +
          (1 / 2 : ℝ) * (∫ p, max (prophetMax X' p - τ' p) (0 : ℝ) ∂P2) := h_half_M'
    _ = (∫ t in Set.Ici 0, t * (1 - jointProdCdf P X t) ∂(P.map (prophetMax X))) +
          (1 / 2 : ℝ) * (∫ x in Set.Ioi 0, jointProdCdf P X x * (1 - jointProdCdf P X x)) := by
        rw [h_ref_tpart, h_ref_tpart_eq, h_ref_iid_eq]
    _ ≤ (∫ t in Set.Ici 0, t * (1 - jointProdCdf P X t) ∂(P.map τ)) +
          ∫ ω, ∑ i : Fin n, max (X i ω - τ ω) 0 * stopIndicator X τ i ω ∂P :=
        add_le_add h_thresh_cert h_surplus_ge
    _ = ∫ ω, thresholdAlg X τ ω ∂P := by
        rw [h_decomp, h_ind_ite, h_tpart]

/-- Convex mixture of certified thresholds (Section 4.3): if $\tau_1 \ge 0$ and $\tau_0 \ge 0$
are independent of $(X_1, \dots, X_n)$ and each guarantees at least
$\frac{1}{2}\mathbb{E}[\mathsf{M}]$, and $B$ is an independent Bernoulli($\alpha$) selector,
then the mixture threshold $\tau := \mathrm{if}\ B\ \mathrm{then}\ \tau_1\ \mathrm{else}\ \tau_0$
also satisfies $\mathbb{E}[\mathsf{ALG}(\tau)] \ge \frac{1}{2}\mathbb{E}[\mathsf{M}]$. -/
theorem convex_mixture_threshold_prophet_ineq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {X : Fin n → Ω → ℝ} (hX_meas : ∀ i, Measurable (X i))
    (hX_nn : ∀ i ω, 0 ≤ X i ω) (hX_int : ∀ i, Integrable (X i) P)
    {τ₁ τ₀ : Ω → ℝ} (hτ₁_meas : Measurable τ₁) (hτ₁_nn : ∀ ω, 0 ≤ τ₁ ω)
    (hτ₀_meas : Measurable τ₀) (hτ₀_nn : ∀ ω, 0 ≤ τ₀ ω)
    {B : Ω → Bool} (hB_meas : Measurable B)
    (hB_indep : IndepFun B (fun ω ↦ (fun i ↦ X i ω, τ₁ ω, τ₀ ω)) P)
    (h_cert₁ : (1 / 2) * (∫ ω, prophetMax X ω ∂P) ≤ ∫ ω, thresholdAlg X τ₁ ω ∂P)
    (h_cert₀ : (1 / 2) * (∫ ω, prophetMax X ω ∂P) ≤ ∫ ω, thresholdAlg X τ₀ ω ∂P) :
    (1 / 2) * (∫ ω, prophetMax X ω ∂P) ≤
      ∫ ω, thresholdAlg X (fun ω ↦ if B ω then τ₁ ω else τ₀ ω) ω ∂P := by
  let τ : Ω → ℝ := fun ω ↦ if B ω then τ₁ ω else τ₀ ω
  have hτ_meas : Measurable τ :=
    Measurable.ite (hB_meas (measurableSet_singleton true)) hτ₁_meas hτ₀_meas
  have hτ_nn : ∀ ω, 0 ≤ τ ω := fun ω ↦ by
    dsimp [τ]
    split_ifs
    · exact hτ₁_nn ω
    · exact hτ₀_nn ω
  have hpt : ∀ ω, thresholdAlg X τ ω =
      (if B ω then (1 : ℝ) else 0) * thresholdAlg X τ₁ ω +
        (if B ω then (0 : ℝ) else 1) * thresholdAlg X τ₀ ω := by
    intro ω
    rw [thresholdAlg_def, thresholdAlg_def, thresholdAlg_def]
    simp_rw [stopIndicator_def]
    dsimp only [τ]
    by_cases hb : B ω = true <;>
      simp [Set.indicator_apply, hb]
  have hB1_indep : IndepFun (fun ω ↦ if B ω then (1 : ℝ) else 0) (thresholdAlg X τ₁) P := by
    have h1 : (fun ω ↦ if B ω then (1 : ℝ) else 0) =
        (fun b : Bool ↦ if b then (1 : ℝ) else 0) ∘ B := rfl
    have h2 : thresholdAlg X τ₁ =
        (fun q : (Fin n → ℝ) × ℝ × ℝ ↦
          thresholdAlg (fun i (v : Fin n → ℝ) ↦ v i) (fun _ ↦ q.2.1) q.1) ∘
          (fun ω ↦ (fun i ↦ X i ω, τ₁ ω, τ₀ ω)) := rfl
    rw [h1, h2]
    refine hB_indep.comp (measurable_of_countable _) ?_
    refine Finset.measurable_sum Finset.univ fun i _ ↦
      ((measurable_pi_apply i).comp measurable_fst).mul ?_
    have heq : (fun q : (Fin n → ℝ) × ℝ × ℝ ↦
        stopIndicator (fun j (v : Fin n → ℝ) ↦ v j) (fun _ ↦ q.2.1) i q.1) =
        Set.indicator {q : (Fin n → ℝ) × ℝ × ℝ | q.2.1 < q.1 i ∧ ∀ j < i, q.1 j ≤ q.2.1}
          (fun _ ↦ (1 : ℝ)) := rfl
    rw [heq]
    refine measurable_const.indicator ?_
    change MeasurableSet ({q : (Fin n → ℝ) × ℝ × ℝ | q.2.1 < q.1 i} ∩
      {q : (Fin n → ℝ) × ℝ × ℝ | ∀ j < i, q.1 j ≤ q.2.1})
    refine (measurableSet_lt (measurable_fst.comp measurable_snd)
      ((measurable_pi_apply i).comp measurable_fst)).inter ?_
    have hset : {q : (Fin n → ℝ) × ℝ × ℝ | ∀ j < i, q.1 j ≤ q.2.1} =
        ⋂ j ∈ Finset.Iio i, {q : (Fin n → ℝ) × ℝ × ℝ | q.1 j ≤ q.2.1} := by
      ext q
      simp
    rw [hset]
    exact Finset.measurableSet_biInter (Finset.Iio i) fun j _ ↦
      measurableSet_le ((measurable_pi_apply j).comp measurable_fst)
        (measurable_fst.comp measurable_snd)
  have hB0_indep : IndepFun (fun ω ↦ if B ω then (0 : ℝ) else 1) (thresholdAlg X τ₀) P := by
    have h1 : (fun ω ↦ if B ω then (0 : ℝ) else 1) =
        (fun b : Bool ↦ if b then (0 : ℝ) else 1) ∘ B := rfl
    have h2 : thresholdAlg X τ₀ =
        (fun q : (Fin n → ℝ) × ℝ × ℝ ↦
          thresholdAlg (fun i (v : Fin n → ℝ) ↦ v i) (fun _ ↦ q.2.2) q.1) ∘
          (fun ω ↦ (fun i ↦ X i ω, τ₁ ω, τ₀ ω)) := rfl
    rw [h1, h2]
    refine hB_indep.comp (measurable_of_countable _) ?_
    refine Finset.measurable_sum Finset.univ fun i _ ↦
      ((measurable_pi_apply i).comp measurable_fst).mul ?_
    have heq : (fun q : (Fin n → ℝ) × ℝ × ℝ ↦
        stopIndicator (fun j (v : Fin n → ℝ) ↦ v j) (fun _ ↦ q.2.2) i q.1) =
        Set.indicator {q : (Fin n → ℝ) × ℝ × ℝ | q.2.2 < q.1 i ∧ ∀ j < i, q.1 j ≤ q.2.2}
          (fun _ ↦ (1 : ℝ)) := rfl
    rw [heq]
    refine measurable_const.indicator ?_
    change MeasurableSet ({q : (Fin n → ℝ) × ℝ × ℝ | q.2.2 < q.1 i} ∩
      {q : (Fin n → ℝ) × ℝ × ℝ | ∀ j < i, q.1 j ≤ q.2.2})
    refine (measurableSet_lt (measurable_snd.comp measurable_snd)
      ((measurable_pi_apply i).comp measurable_fst)).inter ?_
    have hset : {q : (Fin n → ℝ) × ℝ × ℝ | ∀ j < i, q.1 j ≤ q.2.2} =
        ⋂ j ∈ Finset.Iio i, {q : (Fin n → ℝ) × ℝ × ℝ | q.1 j ≤ q.2.2} := by
      ext q
      simp
    rw [hset]
    exact Finset.measurableSet_biInter (Finset.Iio i) fun j _ ↦
      measurableSet_le ((measurable_pi_apply j).comp measurable_fst)
        (measurable_snd.comp measurable_snd)
  let α : ℝ := P.real (B ⁻¹' {true})
  have hα0 : 0 ≤ α := ENNReal.toReal_nonneg
  have hα1 : α ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  have h_ind1 : (fun ω ↦ if B ω then (1 : ℝ) else 0) =
      Set.indicator (B ⁻¹' {true}) (fun _ ↦ (1 : ℝ)) := by
    ext ω
    simp [Set.indicator]
  have h_ind0 : (fun ω ↦ if B ω then (0 : ℝ) else 1) =
      Set.indicator ((B ⁻¹' {true})ᶜ) (fun _ ↦ (1 : ℝ)) := by
    ext ω
    by_cases hb : B ω = true <;> simp [Set.indicator, hb]
  have hm_ind1 : Measurable (fun ω ↦ if B ω then (1 : ℝ) else 0) := by
    rw [h_ind1]
    exact measurable_const.indicator (hB_meas (measurableSet_singleton true))
  have hm_ind0 : Measurable (fun ω ↦ if B ω then (0 : ℝ) else 1) := by
    rw [h_ind0]
    exact measurable_const.indicator (hB_meas (measurableSet_singleton true)).compl
  have hint1 : Integrable (fun ω ↦ (if B ω then (1 : ℝ) else 0) * thresholdAlg X τ₁ ω) P := by
    refine Integrable.mono' (integrable_thresholdAlg hX_meas hX_nn hX_int hτ₁_meas hτ₁_nn)
      (hm_ind1.mul (measurable_thresholdAlg hX_meas hτ₁_meas)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    by_cases hb : B ω = true
    · simp [hb, Real.norm_of_nonneg (thresholdAlg_nonneg hX_nn τ₁ ω)]
    · simp [hb, thresholdAlg_nonneg hX_nn τ₁ ω]
  have hint0 : Integrable (fun ω ↦ (if B ω then (0 : ℝ) else 1) * thresholdAlg X τ₀ ω) P := by
    refine Integrable.mono' (integrable_thresholdAlg hX_meas hX_nn hX_int hτ₀_meas hτ₀_nn)
      (hm_ind0.mul (measurable_thresholdAlg hX_meas hτ₀_meas)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    by_cases hb : B ω = true
    · simp [hb, thresholdAlg_nonneg hX_nn τ₀ ω]
    · simp [hb, Real.norm_of_nonneg (thresholdAlg_nonneg hX_nn τ₀ ω)]
  have h_e1 : (∫ ω, (if B ω then (1 : ℝ) else 0) ∂P) = α := by
    rw [h_ind1, integral_indicator (hB_meas (measurableSet_singleton true))]
    simp [α, Measure.real]
  have h_e0 : (∫ ω, (if B ω then (0 : ℝ) else 1) ∂P) = 1 - α := by
    rw [h_ind0, integral_indicator (hB_meas (measurableSet_singleton true)).compl,
      setIntegral_const, smul_eq_mul, mul_one]
    exact probReal_compl_eq_one_sub (hB_meas (measurableSet_singleton true))
  have hpt_fn : (fun ω ↦ thresholdAlg X τ ω) = fun ω ↦
      (if B ω then (1 : ℝ) else 0) * thresholdAlg X τ₁ ω +
        (if B ω then (0 : ℝ) else 1) * thresholdAlg X τ₀ ω := funext hpt
  have hprod1 := hB1_indep.integral_mul_eq_mul_integral hm_ind1.aestronglyMeasurable
    (measurable_thresholdAlg hX_meas hτ₁_meas).aestronglyMeasurable
  have hprod0 := hB0_indep.integral_mul_eq_mul_integral hm_ind0.aestronglyMeasurable
    (measurable_thresholdAlg hX_meas hτ₀_meas).aestronglyMeasurable
  dsimp [Pi.mul_apply] at hprod1 hprod0
  rw [hpt_fn, integral_add hint1 hint0, hprod1, hprod0, h_e1, h_e0]
  nlinarith

end OtherRandomizedThresholds

section Implementations

/-- Equivalence of distributions: when $S_1, \dots, S_n$ are independent with
$S_i \overset{d}{=} X_i$ and $X_1, \dots, X_n$ are independent,
$\max_i S_i \overset{d}{=} \max_i X_i = \mathsf{M}$. -/
theorem identDistrib_sampleMaxThreshold {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {X S : Fin n → Ω → ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X P)
    (hS_meas : ∀ i, Measurable (S i)) (hS_indep : iIndepFun S P)
    (h_id : ∀ i, IdentDistrib (S i) (X i) P P) :
    IdentDistrib (sampleMaxThreshold S) (prophetMax X) P P := by
  have hM_S : Measurable (sampleMaxThreshold S) := measurable_prophetMax hS_meas
  have hM_X : Measurable (prophetMax X) := measurable_prophetMax hX_meas
  have : IsProbabilityMeasure (P.map (sampleMaxThreshold S)) :=
    ⟨by rw [Measure.map_apply hM_S MeasurableSet.univ, Set.preimage_univ]; exact measure_univ⟩
  have : IsProbabilityMeasure (P.map (prophetMax X)) :=
    ⟨by rw [Measure.map_apply hM_X MeasurableSet.univ, Set.preimage_univ]; exact measure_univ⟩
  refine ⟨hM_S.aemeasurable, hM_X.aemeasurable, ?_⟩
  refine Measure.eq_of_cdf _ _ ?_
  ext x
  by_cases hx : 0 ≤ x
  · rw [sampleMaxThreshold_def, ← jointProdCdf_eq_cdf_prophetMax hS_meas hS_indep hx,
      ← jointProdCdf_eq_cdf_prophetMax hX_meas hX_indep hx,
      jointProdCdf_def, jointProdCdf_def]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [marginalCdf_def, marginalCdf_def, (h_id i).map_eq]
  · push Not at hx
    have h1 : cdf (P.map (sampleMaxThreshold S)) x = 0 := by
      rw [cdf_eq_real, Measure.real, Measure.map_apply hM_S measurableSet_Iic]
      have hemp : sampleMaxThreshold S ⁻¹' Set.Iic x = ∅ := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
        exact lt_of_lt_of_le hx (prophetMax_nonneg S ω)
      rw [hemp]
      simp
    have h2 : cdf (P.map (prophetMax X)) x = 0 := by
      rw [cdf_eq_real, Measure.real, Measure.map_apply hM_X measurableSet_Iic]
      have hemp : prophetMax X ⁻¹' Set.Iic x = ∅ := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
        exact lt_of_lt_of_le hx (prophetMax_nonneg X ω)
      rw [hemp]
      simp
    rw [h1, h2]

/-- Sample-max threshold rule guarantee (Section 4.4): drawing independent samples
$S_i \overset{d}{=} X_i$ independent of $(X_1, \dots, X_n)$ and setting $\tau := \max_i S_i$ yields
$\mathbb{E}[\mathsf{ALG}(\tau)] \ge \frac{1}{2}\mathbb{E}[\mathsf{M}]$. -/
theorem sampleMax_threshold_prophet_ineq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {X S : Fin n → Ω → ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (hX_nn : ∀ i ω, 0 ≤ X i ω)
    (hX_int : ∀ i, Integrable (X i) P) (hX_indep : iIndepFun X P)
    (hS_meas : ∀ i, Measurable (S i)) (hS_indep : iIndepFun S P)
    (h_id : ∀ i, IdentDistrib (S i) (X i) P P)
    (hSX_indep : IndepFun (fun ω (i : Fin n) ↦ S i ω) (fun ω (i : Fin n) ↦ X i ω) P)
    (h_noties : P {ω | prophetMax X ω = sampleMaxThreshold S ω} = 0) :
    (1 / 2) * (∫ ω, prophetMax X ω ∂P) ≤
      ∫ ω, thresholdAlg X (sampleMaxThreshold S) ω ∂P := by
  have hτ_indep : IndepFun (sampleMaxThreshold S) (fun ω (i : Fin n) ↦ X i ω) P := by
    have hcomp : sampleMaxThreshold S =
        (fun v : Fin n → ℝ ↦ Finset.fold max 0 (fun i ↦ v i) Finset.univ) ∘
          (fun ω (i : Fin n) ↦ S i ω) := rfl
    rw [hcomp]
    refine hSX_indep.comp ?_ measurable_id
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp_rw [Finset.fold_insert ha]
      exact (measurable_pi_apply a).max ih
  exact random_median_threshold_prophet_ineq hX_meas hX_nn hX_int hX_indep
    (measurable_prophetMax hS_meas) (prophetMax_nonneg S)
    (identDistrib_sampleMaxThreshold hX_meas hX_indep hS_meas hS_indep h_id)
    hτ_indep h_noties

/-- Helper probability measure instance on the pushforward law of `prophetMax X`. -/
private lemma isProbabilityMeasure_map_prophetMax {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {X : Fin n → Ω → ℝ} (hX_meas : ∀ i, Measurable (X i)) :
    IsProbabilityMeasure (P.map (prophetMax X)) :=
  ⟨by
    rw [Measure.map_apply (measurable_prophetMax hX_meas) MeasurableSet.univ, Set.preimage_univ]
    exact measure_univ⟩

/-- Helper agreement of `genInvCdf (jointProdCdf P X)` and `(P.map (prophetMax X)).quantile` on
`(0, 1)`. -/
private lemma genInvCdf_jointProdCdf_eq_quantile {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {X : Fin n → Ω → ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (hX_nn : ∀ i ω, 0 ≤ X i ω) (hX_indep : iIndepFun X P)
    {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    genInvCdf (jointProdCdf P X) u = (P.map (prophetMax X)).quantile u := by
  have : IsProbabilityMeasure (P.map (prophetMax X)) := isProbabilityMeasure_map_prophetMax hX_meas
  have hM_meas : Measurable (prophetMax X) := measurable_prophetMax hX_meas
  rw [← genInvCdf_cdf (P.map (prophetMax X)) u, genInvCdf_def, genInvCdf_def]
  dsimp only
  rcases eq_or_ne n 0 with rfl | hn
  · have hset1 : {x : ℝ | u ≤ jointProdCdf P X x} = Set.univ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, jointProdCdf_def, Finset.univ_eq_empty,
        Finset.prod_empty]
      exact le_of_lt hu.2
    have hset2 : {x : ℝ | u ≤ cdf (P.map (prophetMax X)) x} = Set.Ici 0 := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_Ici]
      by_cases hx : 0 ≤ x
      · simp only [hx, iff_true]
        have h1 : cdf (P.map (prophetMax X)) x = 1 := by
          rw [cdf_eq_real, Measure.real, Measure.map_apply hM_meas measurableSet_Iic]
          have huniv : prophetMax X ⁻¹' Set.Iic x = Set.univ := by
            ext ω
            rw [Set.mem_preimage, Set.mem_Iic, prophetMax_def]
            simp only [Finset.univ_eq_empty, Finset.fold_empty, Set.mem_univ, iff_true]
            exact hx
          rw [huniv, measure_univ, ENNReal.toReal_one]
        rw [h1]
        exact le_of_lt hu.2
      · simp only [hx, iff_false, not_le]
        push Not at hx
        have h0 : cdf (P.map (prophetMax X)) x = 0 := by
          rw [cdf_eq_real, Measure.real, Measure.map_apply hM_meas measurableSet_Iic]
          have hemp : prophetMax X ⁻¹' Set.Iic x = ∅ := by
            ext ω
            simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
            exact lt_of_lt_of_le hx (prophetMax_nonneg X ω)
          rw [hemp]
          simp
        rw [h0]
        exact hu.1
    rw [hset1, hset2, Real.sInf_univ, csInf_Ici]
  · refine congrArg sInf ?_
    ext x
    simp only [Set.mem_ofPred_eq]
    by_cases hx : 0 ≤ x
    · rw [jointProdCdf_eq_cdf_prophetMax hX_meas hX_indep hx]
    · push Not at hx
      have hcdf0 : cdf (P.map (prophetMax X)) x = 0 := by
        rw [cdf_eq_real, Measure.real, Measure.map_apply hM_meas measurableSet_Iic]
        have hemp : prophetMax X ⁻¹' Set.Iic x = ∅ := by
          ext ω
          simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
          exact lt_of_lt_of_le hx (prophetMax_nonneg X ω)
        rw [hemp]
        simp
      have hF0 : jointProdCdf P X x = 0 := by
        let i₀ : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
        rw [jointProdCdf_def]
        refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
        rw [marginalCdf_def]
        dsimp only
        rw [cdf_eq_real, Measure.real, Measure.map_apply (hX_meas i₀) measurableSet_Iic]
        have hemp_i : X i₀ ⁻¹' Set.Iic x = ∅ := by
          ext ω
          simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
          exact lt_of_lt_of_le hx (hX_nn i₀ ω)
        rw [hemp_i]
        simp
      rw [hcdf0, hF0]

/-- Helper measurability of `genInvCdf (jointProdCdf P X)`. -/
private lemma measurable_genInvCdf_jointProdCdf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {X : Fin n → Ω → ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (hX_nn : ∀ i ω, 0 ≤ X i ω) (hX_indep : iIndepFun X P) :
    Measurable (genInvCdf (jointProdCdf P X)) := by
  have : IsProbabilityMeasure (P.map (prophetMax X)) := isProbabilityMeasure_map_prophetMax hX_meas
  have h_eq_piecewise : genInvCdf (jointProdCdf P X) = fun u : ℝ ↦
      if u ∈ Set.Ioo (0 : ℝ) 1 then (P.map (prophetMax X)).quantile u
      else if u = 1 then genInvCdf (jointProdCdf P X) 1 else 0 := by
    ext u
    by_cases hu : u ∈ Set.Ioo (0 : ℝ) 1
    · simp only [hu, ↓reduceIte]
      exact genInvCdf_jointProdCdf_eq_quantile hX_meas hX_nn hX_indep hu
    · simp only [hu, ↓reduceIte]
      by_cases hu1 : u = 1
      · simp [hu1]
      · simp only [hu1, ↓reduceIte]
        rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hu
        rcases hu with hle0 | hge1
        · rw [genInvCdf_def]
          dsimp only
          have hset : {x : ℝ | u ≤ jointProdCdf P X x} = Set.univ := by
            ext x
            simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
            exact le_trans hle0 (Finset.prod_nonneg fun j _ ↦ cdf_nonneg (P.map (X j)) x)
          rw [hset, Real.sInf_univ]
        · have hgt1 : 1 < u := lt_of_le_of_ne hge1 (Ne.symm hu1)
          rw [genInvCdf_def]
          dsimp only
          have hemp : {x : ℝ | u ≤ jointProdCdf P X x} = ∅ := by
            ext x
            simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
            rw [jointProdCdf_def]
            exact lt_of_le_of_lt (prod_cdf_le_one P X Finset.univ x) hgt1
          rw [hemp, Real.sInf_empty]
  rw [h_eq_piecewise]
  exact Measurable.ite measurableSet_Ioo (P.map (prophetMax X)).measurable_quantile
    (Measurable.ite (measurableSet_singleton 1) measurable_const measurable_const)

/-- Inverse-CDF transform equivalence (Section 4.4): if $U$ is uniformly distributed on $(0, 1)$,
then $\tau := F^{-1}(U)$ satisfies $\tau \overset{d}{=} \mathsf{M}$. -/
theorem identDistrib_quantileThreshold {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {X : Fin n → Ω → ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (hX_nn : ∀ i ω, 0 ≤ X i ω) (hX_indep : iIndepFun X P)
    {U : Ω → ℝ} (hU_meas : Measurable U)
    (hU_unif : P.map U = volume.restrict (Set.Ioo 0 1)) :
    IdentDistrib (quantileThreshold P X U) (prophetMax X) P P := by
  have : IsProbabilityMeasure (P.map (prophetMax X)) := isProbabilityMeasure_map_prophetMax hX_meas
  have h_gen_meas := measurable_genInvCdf_jointProdCdf hX_meas hX_nn hX_indep
  refine ⟨(h_gen_meas.comp hU_meas).aemeasurable,
    (measurable_prophetMax hX_meas).aemeasurable, ?_⟩
  change Measure.map (genInvCdf (jointProdCdf P X) ∘ U) P = P.map (prophetMax X)
  rw [← Measure.map_map h_gen_meas hU_meas, hU_unif]
  have h_ae : (genInvCdf (jointProdCdf P X)) =ᵐ[volume.restrict (Set.Ioo 0 1)]
      (P.map (prophetMax X)).quantile :=
    ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦
      genInvCdf_jointProdCdf_eq_quantile hX_meas hX_nn hX_indep hu
  rw [Measure.map_congr h_ae, (P.map (prophetMax X)).map_quantile_volume_Ioo]

/-- Inverse-CDF quantile threshold rule guarantee (Section 4.4): drawing
$U \sim \mathrm{Uniform}(0, 1)$ independent of $(X_1, \dots, X_n)$ and setting $\tau := F^{-1}(U)$
yields $\mathbb{E}[\mathsf{ALG}(\tau)] \ge \frac{1}{2}\mathbb{E}[\mathsf{M}]$. -/
theorem quantile_threshold_prophet_ineq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {X : Fin n → Ω → ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (hX_nn : ∀ i ω, 0 ≤ X i ω)
    (hX_int : ∀ i, Integrable (X i) P) (hX_indep : iIndepFun X P)
    {U : Ω → ℝ} (hU_meas : Measurable U)
    (hU_unif : P.map U = volume.restrict (Set.Ioo 0 1))
    (hU_indep : IndepFun U (fun ω (i : Fin n) ↦ X i ω) P)
    (h_noties : P {ω | prophetMax X ω = quantileThreshold P X U ω} = 0) :
    (1 / 2) * (∫ ω, prophetMax X ω ∂P) ≤
      ∫ ω, thresholdAlg X (quantileThreshold P X U) ω ∂P := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hi₀ : 0 < n := Nat.pos_of_ne_zero hn
    let i₀ : Fin n := ⟨0, hi₀⟩
    have hF_neg : ∀ x < 0, jointProdCdf P X x = 0 := by
      intro x hx
      rw [jointProdCdf_def]
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      rw [marginalCdf_def]
      dsimp only
      rw [cdf_eq_real, Measure.real, Measure.map_apply (hX_meas i₀) measurableSet_Iic]
      have hemp : X i₀ ⁻¹' Set.Iic x = ∅ := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
        exact lt_of_lt_of_le hx (hX_nn i₀ ω)
      rw [hemp]
      simp
    have hτ_nn : ∀ ω, 0 ≤ quantileThreshold P X U ω := by
      intro ω
      rw [quantileThreshold_def, genInvCdf_def]
      dsimp only
      by_cases hU_pos : 0 < U ω
      · by_cases hne : {x : ℝ | U ω ≤ jointProdCdf P X x}.Nonempty
        · by_cases hbdd : BddBelow {x : ℝ | U ω ≤ jointProdCdf P X x}
          · refine le_csInf hne fun x hx ↦ ?_
            by_contra hlt
            push Not at hlt
            have h0 : jointProdCdf P X x = 0 := hF_neg x hlt
            linarith [show U ω ≤ jointProdCdf P X x from hx]
          · rw [Real.sInf_of_not_bddBelow hbdd]
        · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]
      · push Not at hU_pos
        have huniv : {x : ℝ | U ω ≤ jointProdCdf P X x} = Set.univ := by
          ext x
          simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
          exact le_trans hU_pos (Finset.prod_nonneg fun j _ ↦ cdf_nonneg (P.map (X j)) x)
        rw [huniv, Real.sInf_univ]
    have h_gen_meas := measurable_genInvCdf_jointProdCdf hX_meas hX_nn hX_indep
    have hτ_meas : Measurable (quantileThreshold P X U) := h_gen_meas.comp hU_meas
    have hτ_indep : IndepFun (quantileThreshold P X U) (fun ω (i : Fin n) ↦ X i ω) P :=
      hU_indep.comp h_gen_meas measurable_id
    exact random_median_threshold_prophet_ineq hX_meas hX_nn hX_int hX_indep hτ_meas hτ_nn
      (identDistrib_quantileThreshold hX_meas hX_nn hX_indep hU_meas hU_unif) hτ_indep h_noties

/-- Full-instance simulator threshold rule guarantee (Section 4.4): drawing an independent copy
$(\widetilde{X}_1, \dots, \widetilde{X}_n) \overset{d}{=} (X_1, \dots, X_n)$ from a simulator and
setting $\tau := \max_i \widetilde{X}_i$ yields
$\mathbb{E}[\mathsf{ALG}(\tau)] \ge \frac{1}{2}\mathbb{E}[\mathsf{M}]$. -/
theorem simulator_threshold_prophet_ineq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {X Xsim : Fin n → Ω → ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (hX_nn : ∀ i ω, 0 ≤ X i ω)
    (hX_int : ∀ i, Integrable (X i) P) (hX_indep : iIndepFun X P)
    (hXsim_meas : ∀ i, Measurable (Xsim i))
    (hXsim_id : IdentDistrib (fun ω (i : Fin n) ↦ Xsim i ω) (fun ω (i : Fin n) ↦ X i ω) P P)
    (hXsim_indep : IndepFun (fun ω (i : Fin n) ↦ Xsim i ω) (fun ω (i : Fin n) ↦ X i ω) P)
    (h_noties : P {ω | prophetMax X ω = sampleMaxThreshold Xsim ω} = 0) :
    (1 / 2) * (∫ ω, prophetMax X ω ∂P) ≤
      ∫ ω, thresholdAlg X (sampleMaxThreshold Xsim) ω ∂P := by
  have hmax_meas :
      Measurable (fun v : Fin n → ℝ ↦ Finset.fold max 0 (fun i ↦ v i) Finset.univ) := by
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp_rw [Finset.fold_insert ha]
      exact (measurable_pi_apply a).max ih
  have hτ_id : IdentDistrib (sampleMaxThreshold Xsim) (prophetMax X) P P :=
    hXsim_id.comp hmax_meas
  have hτ_indep : IndepFun (sampleMaxThreshold Xsim) (fun ω (i : Fin n) ↦ X i ω) P :=
    hXsim_indep.comp hmax_meas measurable_id
  exact random_median_threshold_prophet_ineq hX_meas hX_nn hX_int hX_indep
    (measurable_prophetMax hXsim_meas) (prophetMax_nonneg Xsim) hτ_id hτ_indep h_noties

end Implementations

end Papers.arxiv_2605_19871
