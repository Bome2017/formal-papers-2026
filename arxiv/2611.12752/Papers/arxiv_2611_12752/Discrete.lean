module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andre Bertolace, Konstantinos Gatsis,
   Kostas Margellos, "Transport, Entropy, and the Cost of Dependence: Maximum Conditional
   Entropy under Transport Constraints", arXiv:2611.12752 (v1),
   https://arxiv.org/abs/2611.12752. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2611_12752.GapAnalysis

import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference

/-!
# Discretely Supported Nominal Distributions and Gap Decomposition

Formalization of `sections/discrete.tex` from `arXiv:2611.12752v1`:
semi-discrete A-MEP and W-MEP representations (`proposition:semi_discrete`),
fully discrete probability-simplex specialization (`corollary:fully_discrete`),
the KL / mutual-information decomposition of the entropy gap (`proposition:gap_decomposition`),
and a formalization note on the printed formula discrepancy in the Jensen–Shannon remark
(`aᵢ ∑ Pⱼ` vs. `∑ aⱼ Pⱼ`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real InformationTheory Set Finset
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2611_12752

section FinsetMeasureHelpers

private theorem finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih => simp [Finset.sum_insert hi, ih]

private theorem lintegral_finset_sum_measure' {α ι : Type*} [MeasurableSpace α]
    (f : α → ℝ≥0∞) (s : Finset ι) (μ : ι → Measure α) :
    ∫⁻ x, f x ∂(∑ i ∈ s, μ i) = ∑ i ∈ s, ∫⁻ x, f x ∂(μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih => simp [Finset.sum_insert hi, lintegral_add_measure, ih]

private theorem integrable_finset_sum_measure' {α ι E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {f : α → E} {s : Finset ι} {μ : ι → Measure α} :
    Integrable f (∑ i ∈ s, μ i) ↔ ∀ i ∈ s, Integrable f (μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [integrable_zero_measure]
  | @insert i t hi ih =>
    simp [Finset.sum_insert hi, integrable_add_measure, ih]

private theorem integral_finset_sum_measure' {α ι E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : α → E} {s : Finset ι} {μ : ι → Measure α}
    (hf : ∀ i ∈ s, Integrable f (μ i)) :
    ∫ x, f x ∂(∑ i ∈ s, μ i) = ∑ i ∈ s, ∫ x, f x ∂(μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    have hi_int : Integrable f (μ i) := hf i (Finset.mem_insert_self i t)
    have ht_int : Integrable f (∑ j ∈ t, μ j) :=
      integrable_finset_sum_measure'.mpr fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, integral_add_measure hi_int ht_int, Finset.sum_insert hi,
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private theorem ereal_coe_ennreal_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞) :
    ((∑ i ∈ s, f i : ℝ≥0∞) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih => simp [Finset.sum_insert hi, EReal.coe_ennreal_add, ih]

private theorem ereal_coe_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih => simp [Finset.sum_insert hi, EReal.coe_add, ih]

end FinsetMeasureHelpers

section SemiDiscrete

variable {d n : ℕ}

/-- Finitely supported nominal distribution `P_X = ∑ i, aᵢ δ_{xᵢ}` (`equation:discrete_nominal`). -/
def discreteNominal (x : Fin n → (Fin d → ℝ)) (a : Fin n → ℝ) : Measure (Fin d → ℝ) :=
  ∑ i : Fin n, ENNReal.ofReal (a i) • Measure.dirac (x i)

theorem discreteNominal_def (x : Fin n → (Fin d → ℝ)) (a : Fin n → ℝ) :
    discreteNominal x a = ∑ i : Fin n, ENNReal.ofReal (a i) • Measure.dirac (x i) := by
  rw [discreteNominal]

theorem discreteNominal_isProbabilityMeasure (x : Fin n → (Fin d → ℝ)) {a : Fin n → ℝ}
    (ha_nonneg : ∀ i, 0 ≤ a i) (ha_sum : ∑ i, a i = 1) :
    IsProbabilityMeasure (discreteNominal x a) := by
  refine ⟨?_⟩
  rw [discreteNominal_def, finset_sum_measure_apply]
  simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ ha_nonneg i), ha_sum, ENNReal.ofReal_one]

theorem discreteNominal_hasLpMoment {p : ℝ} (_hp : 0 ≤ p) (x : Fin n → (Fin d → ℝ))
    {a : Fin n → ℝ} (ha_nonneg : ∀ i, 0 ≤ a i) (ha_sum : ∑ i, a i = 1) :
    HasLpMoment p (discreteNominal x a) := by
  have hP := discreteNominal_isProbabilityMeasure x ha_nonneg ha_sum
  refine hasLpMoment_iff.mpr ⟨hP, ?_⟩
  rw [discreteNominal_def]
  refine integrable_finset_sum_measure'.mpr fun i _ ↦ ?_
  have hint : Integrable (lpVecNormPow p : (Fin d → ℝ) → ℝ) (Measure.dirac (x i)) :=
    integrable_dirac' (measurable_lpVecNormPow p).stronglyMeasurable eNorm_lt_top
  exact hint.smul_measure ENNReal.ofReal_ne_top

/-- Markov kernel interpolating a finite family `{Pᵢ}_{i : Fin n}` at distinct support points
`{xᵢ}_{i : Fin n}`. -/
def discreteCondKernel (x : Fin n → (Fin d → ℝ)) (P : Fin n → Measure (Fin d → ℝ)) :
    Kernel (Fin d → ℝ) (Fin d → ℝ) where
  toFun y := if h : ∃ i, y = x i then P h.choose else Measure.dirac 0
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have hfun : (fun y : Fin d → ℝ ↦
        (if h : ∃ i, y = x i then P h.choose else Measure.dirac 0) s) =
        fun y ↦ ∑ i : Fin n,
          (if h : ∃ j, y = x j then
            if h.choose = i then P i s else 0
          else 0) +
          Set.indicator (Set.range x)ᶜ (fun _ ↦ Measure.dirac 0 s) y := by
      funext y
      by_cases hy : ∃ i, y = x i
      · have hyr : y ∈ Set.range x := by rcases hy with ⟨i, rfl⟩; exact ⟨i, rfl⟩
        simp only [hy, ↓reduceDIte, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hyr),
          add_zero]
        rw [Finset.sum_eq_single hy.choose]
        · simp
        · intro i _ hne
          simp [hne.symm]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · have hyr : y ∉ Set.range x := fun ⟨i, hi⟩ ↦ hy ⟨i, hi.symm⟩
        simp only [hy, ↓reduceDIte, Finset.sum_const_zero, zero_add,
          Set.indicator_of_mem (Set.mem_compl hyr)]
    have hmeas_term : ∀ i : Fin n, Measurable (fun y : Fin d → ℝ ↦
        if h : ∃ j, y = x j then if h.choose = i then P i s else 0 else 0) := fun i ↦ by
      let S : Set (Fin d → ℝ) :=
        {y | ∃ h : ∃ j, y = x j, h.choose = i}
      have hS_fin : S.Finite := (Set.finite_range x).subset fun y ⟨⟨j, hj⟩, _⟩ ↦ ⟨j, hj.symm⟩
      have hS_meas : MeasurableSet S := hS_fin.measurableSet
      have heq : (fun y : Fin d → ℝ ↦
          if h : ∃ j, y = x j then if h.choose = i then P i s else 0 else 0) =
          Set.indicator S (fun _ ↦ P i s) := by
        funext y
        by_cases hyS : y ∈ S
        · rcases hyS with ⟨h, hh⟩
          rw [Set.indicator_of_mem (show y ∈ S from ⟨h, hh⟩)]
          simp [h, hh]
        · rw [Set.indicator_of_notMem hyS]
          by_cases h : ∃ j, y = x j
          · have hne : h.choose ≠ i := fun hh ↦ hyS ⟨h, hh⟩
            simp [h, hne]
          · simp [h]
      rw [heq]
      exact measurable_const.indicator hS_meas
    rw [hfun]
    refine (Finset.measurable_sum _ fun i _ ↦ hmeas_term i).add ?_
    exact measurable_const.indicator (Set.finite_range x).measurableSet.compl

theorem discreteCondKernel_apply_of_injective {x : Fin n → (Fin d → ℝ)}
    (hx : Function.Injective x) (P : Fin n → Measure (Fin d → ℝ)) (i : Fin n) :
    discreteCondKernel x P (x i) = P i := by
  change (if h : ∃ j, x i = x j then P h.choose else Measure.dirac 0) = P i
  split_ifs with hex
  · exact congrArg P (hx hex.choose_spec.symm)
  · exact absurd ⟨i, rfl⟩ hex

theorem isMarkovKernel_discreteCondKernel (x : Fin n → (Fin d → ℝ))
    (P : Fin n → Measure (Fin d → ℝ)) [hP : ∀ i, IsProbabilityMeasure (P i)] :
    IsMarkovKernel (discreteCondKernel x P) := by
  refine ⟨fun y ↦ ⟨?_⟩⟩
  change (if h : ∃ i, y = x i then P h.choose else Measure.dirac 0) univ = 1
  split_ifs with h
  · exact (hP h.choose).measure_univ
  · simp

/-- Feasible family of conditional perturbation laws `{Pᵢ}_{i : Fin n}` in `𝒫ₚ(ℝᵈ)` satisfying
the semi-discrete average transport constraint (`proposition:semi_discrete`). -/
def DiscreteProbFeasible (x : Fin n → (Fin d → ℝ)) (a : Fin n → ℝ) (p ζ : ℝ) :
    Set (Fin n → Measure (Fin d → ℝ)) :=
  {P | (∀ i, HasLpMoment p (P i)) ∧
    ∑ i : Fin n, a i * ∫ v, lpVecNormPow p (x i - v) ∂(P i) ≤ ζ ^ p}

theorem discreteProbFeasible_def (x : Fin n → (Fin d → ℝ)) (a : Fin n → ℝ) (p ζ : ℝ) :
    DiscreteProbFeasible x a p ζ =
      {P | (∀ i, HasLpMoment p (P i)) ∧
        ∑ i : Fin n, a i * ∫ v, lpVecNormPow p (x i - v) ∂(P i) ≤ ζ ^ p} := by
  rw [DiscreteProbFeasible]

@[simp] theorem mem_discreteProbFeasible_iff {x : Fin n → (Fin d → ℝ)} {a : Fin n → ℝ}
    {p ζ : ℝ} {P : Fin n → Measure (Fin d → ℝ)} :
    P ∈ DiscreteProbFeasible x a p ζ ↔
      (∀ i, HasLpMoment p (P i)) ∧
      ∑ i : Fin n, a i * ∫ v, lpVecNormPow p (x i - v) ∂(P i) ≤ ζ ^ p := by
  rw [DiscreteProbFeasible]; rfl

theorem discreteNominal_comp {x : Fin n → (Fin d → ℝ)} {a : Fin n → ℝ}
    (ha_nonneg : ∀ i, 0 ≤ a i) (ha_sum : ∑ i, a i = 1)
    (κ : Kernel (Fin d → ℝ) (Fin d → ℝ)) :
    κ ∘ₘ discreteNominal x a = ∑ i : Fin n, ENNReal.ofReal (a i) • κ (x i) := by
  have _ := discreteNominal_isProbabilityMeasure x ha_nonneg ha_sum
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.bind_apply hs κ.aemeasurable, discreteNominal_def, finset_sum_measure_apply,
    lintegral_finset_sum_measure']
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_apply, smul_eq_mul, lintegral_smul_measure,
    lintegral_dirac' _ (κ.measurable_coe hs), smul_eq_mul]

theorem discreteNominal_avgTransportCost {p : ℝ} (hp : 0 ≤ p) {x : Fin n → (Fin d → ℝ)}
    {a : Fin n → ℝ} (ha_pos : ∀ i, 0 < a i) (ha_sum : ∑ i, a i = 1)
    {κ : Kernel (Fin d → ℝ) (Fin d → ℝ)}
    (hκ : HasKernelLpMoment p (discreteNominal x a) κ) :
    avgTransportCost p (discreteNominal x a) κ =
      ∑ i : Fin n, a i * ∫ v, lpVecNormPow p (x i - v) ∂(κ (x i)) := by
  have hμP := discreteNominal_isProbabilityMeasure x (fun i ↦ (ha_pos i).le) ha_sum
  have hμ_mom := discreteNominal_hasLpMoment hp x (fun i ↦ (ha_pos i).le) ha_sum
  have _ := hκ.isMarkovKernel
  have hint_joint := integrable_lpVecNormPow_sub_of_hasKernelLpMoment hp hμ_mom hκ
  rw [avgTransportCost_def, MeasureTheory.Measure.integral_compProd hint_joint]
  rw [discreteNominal_def, integral_finset_sum_measure']
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_smul_measure, ENNReal.toReal_ofReal (ha_pos i).le, smul_eq_mul,
      integral_dirac _ (x i)]
  · intro i _
    have hm : StronglyMeasurable (fun y : Fin d → ℝ ↦
        ∫ v : Fin d → ℝ, lpVecNormPow p (y - v) ∂(κ y)) :=
      ((continuous_lpVecNormPow p hp).comp
        (continuous_fst.sub continuous_snd)).stronglyMeasurable.integral_kernel_prod_right'
    exact (integrable_dirac' hm eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top

theorem discreteNominal_hasKernelLpMoment_iff {p : ℝ} (_hp : 0 ≤ p) {x : Fin n → (Fin d → ℝ)}
    {a : Fin n → ℝ} (ha_pos : ∀ i, 0 < a i) (ha_sum : ∑ i, a i = 1)
    {κ : Kernel (Fin d → ℝ) (Fin d → ℝ)} [hκM : IsMarkovKernel κ] :
    HasKernelLpMoment p (discreteNominal x a) κ ↔ ∀ i, HasLpMoment p (κ (x i)) := by
  have _ := discreteNominal_isProbabilityMeasure x (fun i ↦ (ha_pos i).le) ha_sum
  rw [hasKernelLpMoment_iff, and_iff_right hκM,
    discreteNominal_comp (fun i ↦ (ha_pos i).le) ha_sum κ]
  constructor
  · intro hcomp i
    refine hasLpMoment_iff.mpr ⟨hκM.isProbabilityMeasure _, ?_⟩
    have hint_sum := hcomp.integrable_lpVecNormPow
    have hint_i := (integrable_finset_sum_measure'.mp hint_sum) i (Finset.mem_univ i)
    have hc : ENNReal.ofReal (a i) ≠ 0 := (ENNReal.ofReal_pos.mpr (ha_pos i)).ne'
    exact (integrable_smul_measure hc ENNReal.ofReal_ne_top).mp hint_i
  · intro hPi
    have _ : IsProbabilityMeasure (∑ i : Fin n, ENNReal.ofReal (a i) • κ (x i)) := ⟨by
      rw [finset_sum_measure_apply]
      simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ (ha_pos i).le), ha_sum, ENNReal.ofReal_one]⟩
    refine hasLpMoment_iff.mpr ⟨inferInstance, ?_⟩
    refine integrable_finset_sum_measure'.mpr fun i _ ↦ ?_
    exact (hPi i).integrable_lpVecNormPow.smul_measure ENNReal.ofReal_ne_top

private theorem integrable_lpVecNormPow_one_of_lp {p : ℝ} (hp : 1 ≤ p)
    {ν : Measure (Fin d → ℝ)} (hν : HasLpMoment p ν) :
    Integrable (fun v ↦ lpVecNormPow 1 v) ν := by
  have hνP : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  refine ((hν.integrable_lpVecNormPow).add (integrable_const (d : ℝ))).mono'
    (measurable_lpVecNormPow 1).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (lpVecNormPow_nonneg 1 _)]
  simp only [Pi.add_apply, lpVecNormPow_def]
  have hterm : ∀ i : Fin d, |x i| ^ (1 : ℝ) ≤ |x i| ^ p + 1 := fun i ↦ by
    rw [Real.rpow_one]
    rcases le_or_gt |x i| 1 with hle | hgt
    · linarith [Real.rpow_nonneg (abs_nonneg (x i)) p]
    · have := Real.rpow_le_rpow_of_exponent_le hgt.le hp
      rw [Real.rpow_one] at this
      linarith
  calc ∑ i : Fin d, |x i| ^ (1 : ℝ) ≤ ∑ i : Fin d, (|x i| ^ p + 1) :=
        Finset.sum_le_sum fun i _ ↦ hterm i
    _ = (∑ i : Fin d, |x i| ^ p) + (d : ℝ) := by simp [Finset.sum_add_distrib]

theorem discreteNominal_condDiffEnt {p : ℝ} (hp : 1 ≤ p) {x : Fin n → (Fin d → ℝ)}
    {a : Fin n → ℝ} (ha_pos : ∀ i, 0 < a i) (ha_sum : ∑ i, a i = 1)
    {κ : Kernel (Fin d → ℝ) (Fin d → ℝ)}
    (hκ : HasKernelLpMoment p (discreteNominal x a) κ) :
    condDiffEnt (discreteNominal x a) κ = ∑ i : Fin n, (a i : EReal) * diffEnt (κ (x i)) := by
  have hp0 : 0 ≤ p := by linarith
  have hμP := discreteNominal_isProbabilityMeasure x (fun i ↦ (ha_pos i).le) ha_sum
  have _ := hκ.isMarkovKernel
  have hPi := (discreteNominal_hasKernelLpMoment_iff hp0 ha_pos ha_sum).mp hκ
  let μ := discreteNominal x a
  let f : (Fin d → ℝ) → ℝ := fun v ↦ -lpVecNormPow 1 v
  let F : (Fin d → ℝ) × (Fin d → ℝ) → ℝ := fun z ↦ f z.2
  have hf_vol : Integrable (fun v ↦ Real.exp (f v)) volume := integrable_exp_neg_lpVecNormPow
  have hZ_pos : 0 < ∫ v : Fin d → ℝ, Real.exp (f v) ∂volume :=
    integral_pos_of_integrable_nonneg_ne_zero (x := (0 : Fin d → ℝ))
      (Real.continuous_exp.comp (continuous_lpVecNormPow 1 zero_le_one).neg) hf_vol
      (fun _ ↦ (Real.exp_pos _).le) (Real.exp_pos _).ne'
  have hF_prod : Integrable (fun z : (Fin d → ℝ) × (Fin d → ℝ) ↦ Real.exp (F z))
      (μ.prod volume) :=
    hf_vol.comp_snd μ
  have hZ_eq : ∫ z : (Fin d → ℝ) × (Fin d → ℝ), Real.exp (F z) ∂(μ.prod volume) =
      ∫ v : Fin d → ℝ, Real.exp (f v) ∂volume := by
    rw [show (fun z : (Fin d → ℝ) × (Fin d → ℝ) ↦ Real.exp (F z)) =
        fun z ↦ (1 : ℝ) * Real.exp (f z.2) from funext fun z ↦ (one_mul _).symm,
      MeasureTheory.integral_prod_mul (f := fun _ : Fin d → ℝ ↦ (1 : ℝ))
        (g := fun v ↦ Real.exp (f v))]
    simp
  have hf_comp : Integrable f (κ ∘ₘ μ) :=
    (integrable_lpVecNormPow_one_of_lp hp hκ.hasLpMoment_comp).neg
  have hF_comp : Integrable F (μ ⊗ₘ κ) := by
    rw [← Measure.snd_compProd] at hf_comp
    exact (integrable_map_measure hf_comp.aestronglyMeasurable
      measurable_snd.aemeasurable).mp hf_comp
  have hf_i : ∀ i, Integrable f (κ (x i)) := fun i ↦
    (integrable_lpVecNormPow_one_of_lp hp (hPi i)).neg
  have hI_eq : ∫ z, F z ∂(μ ⊗ₘ κ) = ∑ i : Fin n, a i * ∫ v, f v ∂(κ (x i)) := by
    rw [MeasureTheory.Measure.integral_compProd hF_comp]
    dsimp only [μ]
    rw [discreteNominal_def, integral_finset_sum_measure']
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_smul_measure, ENNReal.toReal_ofReal (ha_pos i).le, smul_eq_mul,
        integral_dirac _ (x i)]
    · intro i _
      have hm : StronglyMeasurable (fun y : Fin d → ℝ ↦ ∫ v : Fin d → ℝ, f v ∂(κ y)) :=
        ((continuous_lpVecNormPow 1 zero_le_one).neg.comp
          continuous_snd).stronglyMeasurable.integral_kernel_prod_right'
      exact (integrable_dirac' hm eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  let R := (volume : Measure (Fin d → ℝ)).tilted f
  have hR_prob : IsProbabilityMeasure R := isProbabilityMeasure_tilted hf_vol
  have hμR_tilt : (μ.prod volume).tilted F = μ.prod R := by
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.prod_apply hs, tilted_apply' _ _ hs, hZ_eq, ← lintegral_indicator hs,
      MeasureTheory.lintegral_prod _
        ((Measurable.ennreal_ofReal (by fun_prop)).indicator hs).aemeasurable]
    refine lintegral_congr fun x ↦ ?_
    rw [tilted_apply' _ _ (hs.preimage measurable_prodMk_left),
      ← lintegral_indicator (hs.preimage measurable_prodMk_left)]
    refine lintegral_congr fun v ↦ ?_
    by_cases hmem : (x, v) ∈ s <;>
      simp [F, hmem, div_eq_mul_inv]
  have hkl_prod : (klDiv (μ ⊗ₘ κ) (μ.prod R) : EReal) =
      (∑ i : Fin n, (a i : EReal) * (klDiv (κ (x i)) R : EReal)) := by
    have hcomp_prod : μ.prod R = μ ⊗ₘ Kernel.const (Fin d → ℝ) R := Measure.compProd_const.symm
    rw [hcomp_prod, TauCeti.klDiv_compProd_right]
    simp only [Kernel.const_apply]
    dsimp only [μ]
    rw [discreteNominal_def, lintegral_finset_sum_measure', ereal_coe_ennreal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [lintegral_smul_measure, smul_eq_mul,
      lintegral_dirac (x i) (fun y ↦ klDiv (κ y) R),
      EReal.coe_ennreal_mul, EReal.coe_ennreal_ofReal, max_eq_left (ha_pos i).le]
  have _ : NeZero (μ.prod (volume : Measure (Fin d → ℝ))) := ⟨fun h0 ↦ by
    have h := congrArg (fun m ↦ m Set.univ) h0
    rw [← Set.univ_prod_univ, Measure.prod_prod, measure_univ, one_mul] at h
    exact (NeZero.ne (volume : Measure (Fin d → ℝ))) (Measure.measure_univ_eq_zero.mp h)⟩
  have hcond_tilt : condDiffEnt μ κ =
      ((-(∫ z, F z ∂(μ ⊗ₘ κ)) + Real.log (∫ v, Real.exp (f v) ∂volume) : ℝ) : EReal) -
        (klDiv (μ ⊗ₘ κ) (μ.prod R) : EReal) := by
    rw [condDiffEnt_def, relDiffEntropy_eq_sub_klDiv_tilted hF_prod hF_comp, hZ_eq, hμR_tilt]
  have hi_tilt : ∀ i, diffEnt (κ (x i)) =
      ((-(∫ v, f v ∂(κ (x i))) + Real.log (∫ v, Real.exp (f v) ∂volume) : ℝ) : EReal) -
        (klDiv (κ (x i)) R : EReal) := fun i ↦ by
    have _ := (hPi i).isProbabilityMeasure
    rw [diffEnt_def, relDiffEntropy_eq_sub_klDiv_tilted hf_vol (hf_i i)]
  have hlt_top_i : ∀ i, diffEnt (κ (x i)) < ⊤ := fun i ↦ diffEnt_lt_top_of_hasLpMoment hp (hPi i)
  have hsum_ne_bot : ∀ (s : Finset (Fin n)) (g : Fin n → EReal),
      (∀ j ∈ s, g j ≠ ⊥) → ∑ j ∈ s, g j ≠ ⊥ := fun s g hg ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j t hj ih =>
      rw [Finset.sum_insert hj]
      intro hbot
      rcases EReal.add_eq_bot_iff.mp hbot with h1 | h2
      · exact hg j (Finset.mem_insert_self j t) h1
      · exact ih (fun k hk ↦ hg k (Finset.mem_insert_of_mem hk)) h2
  by_cases hbot_ex : ∃ i, diffEnt (κ (x i)) = ⊥
  · rcases hbot_ex with ⟨i₀, hi₀⟩
    have hkl_top_i0 : klDiv (κ (x i₀)) R = ⊤ := by
      by_contra hntop
      have hcoe : (klDiv (κ (x i₀)) R : EReal) = ((klDiv (κ (x i₀)) R).toReal : EReal) :=
        (EReal.coe_ennreal_toReal hntop).symm
      have h1 := hi_tilt i₀
      rw [hi₀, hcoe, ← EReal.coe_sub] at h1
      exact EReal.bot_ne_coe _ h1
    have hkl_prod_top : klDiv (μ ⊗ₘ κ) (μ.prod R) = ⊤ := by
      rw [← EReal.coe_ennreal_eq_top_iff, hkl_prod]
      have hterm_top : (a i₀ : EReal) * (klDiv (κ (x i₀)) R : EReal) = ⊤ := by
        rw [hkl_top_i0, EReal.coe_ennreal_top, EReal.coe_mul_top_of_pos (ha_pos i₀)]
      have hne_bot : ∀ j, (a j : EReal) * (klDiv (κ (x j)) R : EReal) ≠ ⊥ := fun j ↦ by
        have h0 : (0 : EReal) ≤ (a j : EReal) * (klDiv (κ (x j)) R : EReal) :=
          mul_nonneg (EReal.coe_nonneg.mpr (ha_pos j).le) (EReal.coe_ennreal_nonneg _)
        exact ne_of_gt (lt_of_lt_of_le (by norm_num) h0)
      have hsplit := Finset.add_sum_erase Finset.univ
        (fun i ↦ (a i : EReal) * (klDiv (κ (x i)) R : EReal)) (Finset.mem_univ i₀)
      rw [← hsplit, hterm_top]
      exact EReal.top_add_of_ne_bot (hsum_ne_bot _ _ fun j _ ↦ hne_bot j)
    have hcond_bot : condDiffEnt μ κ = ⊥ := by
      rw [hcond_tilt, hkl_prod_top, EReal.coe_ennreal_top, EReal.sub_top]
    rw [hcond_bot]
    have hrhs_bot : ∑ i : Fin n, (a i : EReal) * diffEnt (κ (x i)) = ⊥ := by
      have hterm_bot : (a i₀ : EReal) * diffEnt (κ (x i₀)) = ⊥ := by
        rw [hi₀, EReal.coe_mul_bot_of_pos (ha_pos i₀)]
      have hsplit := Finset.add_sum_erase Finset.univ
        (fun i ↦ (a i : EReal) * diffEnt (κ (x i))) (Finset.mem_univ i₀)
      rw [← hsplit, hterm_bot, EReal.bot_add]
    exact hrhs_bot.symm
  · push Not at hbot_ex
    have hfin_i : ∀ i, ∃ r : ℝ, diffEnt (κ (x i)) = (r : EReal) := fun i ↦
      ⟨(diffEnt (κ (x i))).toReal, (EReal.coe_toReal (hlt_top_i i).ne (hbot_ex i)).symm⟩
    choose r hr using hfin_i
    have hkl_fin_i : ∀ i, ∃ k : ℝ, (klDiv (κ (x i)) R : EReal) = (k : EReal) ∧
        k = -r i - (∫ v, f v ∂(κ (x i))) + Real.log (∫ v, Real.exp (f v) ∂volume) := fun i ↦ by
      have hne_top_k : klDiv (κ (x i)) R ≠ ⊤ := by
        intro htop
        have h1 := hi_tilt i
        rw [htop, EReal.coe_ennreal_top, EReal.sub_top, hr i] at h1
        exact EReal.coe_ne_bot _ h1
      set k := (klDiv (κ (x i)) R).toReal
      have hk_coe : (klDiv (κ (x i)) R : EReal) = (k : EReal) :=
        (EReal.coe_ennreal_toReal hne_top_k).symm
      refine ⟨k, hk_coe, ?_⟩
      have h1 := hi_tilt i
      rw [hr i, hk_coe, ← EReal.coe_sub, EReal.coe_eq_coe_iff] at h1
      linarith
    choose k hk_coe hk_eq using hkl_fin_i
    have hmul_k : ∀ i, (a i : EReal) * (klDiv (κ (x i)) R : EReal) = ((a i * k i : ℝ) : EReal) :=
      fun i ↦ by rw [hk_coe i, ← EReal.coe_mul]
    have hkl_prod_coe : (klDiv (μ ⊗ₘ κ) (μ.prod R) : EReal) =
        ((∑ i : Fin n, a i * k i : ℝ) : EReal) := by
      rw [hkl_prod]
      simp_rw [hmul_k]
      exact (ereal_coe_sum Finset.univ fun i ↦ a i * k i).symm
    have hsum_k : ∑ i : Fin n, a i * k i =
        -(∑ i : Fin n, a i * r i) - (∑ i : Fin n, a i * ∫ v, f v ∂(κ (x i))) +
          Real.log (∫ v, Real.exp (f v) ∂volume) := by
      calc ∑ i : Fin n, a i * k i
          = ∑ i : Fin n, (-(a i * r i) - a i * (∫ v, f v ∂(κ (x i))) +
              a i * Real.log (∫ v, Real.exp (f v) ∂volume)) :=
            Finset.sum_congr rfl fun i _ ↦ by rw [hk_eq i]; ring
        _ = -(∑ i : Fin n, a i * r i) - (∑ i : Fin n, a i * ∫ v, f v ∂(κ (x i))) +
              (∑ i : Fin n, a i) * Real.log (∫ v, Real.exp (f v) ∂volume) := by
            simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
              Finset.sum_mul]
        _ = _ := by rw [ha_sum, one_mul]
    rw [hcond_tilt, hkl_prod_coe, ← EReal.coe_sub, hI_eq, hsum_k]
    have hmul_r : ∀ i, (a i : EReal) * diffEnt (κ (x i)) = ((a i * r i : ℝ) : EReal) :=
      fun i ↦ by rw [hr i, ← EReal.coe_mul]
    simp_rw [hmul_r, ← ereal_coe_sum]
    congr 1
    ring

/-- **Semi-discrete representation** (`proposition:semi_discrete`):
when `μ = ∑ i, aᵢ δ_{xᵢ}` has distinct support points `x₁, …, xₙ` and `aᵢ > 0`, `∑ aᵢ = 1`,
A-MEP maximizes `∑ i, aᵢ h(Pᵢ)` and W-MEP maximizes `h(∑ i, aᵢ Pᵢ)` over
`P ∈ DiscreteProbFeasible x a p ζ`. -/
theorem semi_discrete_representation {p ζ : ℝ} (hp : 1 ≤ p) (hζ : 0 ≤ ζ)
    {x : Fin n → (Fin d → ℝ)} (hx : Function.Injective x) {a : Fin n → ℝ}
    (ha_pos : ∀ i, 0 < a i) (ha_sum : ∑ i, a i = 1) :
    let μ := discreteNominal x a
    amapValue μ p ζ =
      (⨆ P ∈ DiscreteProbFeasible x a p ζ, ∑ i : Fin n, (a i : EReal) * diffEnt (P i)) ∧
      wmepValue μ p ζ =
        (⨆ P ∈ DiscreteProbFeasible x a p ζ,
          diffEnt (∑ i : Fin n, ENNReal.ofReal (a i) • P i)) := by
  intro μ
  have hp0 : 0 ≤ p := by linarith
  have hμ_mom := discreteNominal_hasLpMoment hp0 x (fun i ↦ (ha_pos i).le) ha_sum
  have hrep := common_representation hp hζ hμ_mom
  refine ⟨?_, ?_⟩
  · rw [amapValue_def]
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun κ hκ ↦ ?_
      have hκ_mem := mem_avgFeasible_iff.mp hκ
      have _ := hκ_mem.1.isMarkovKernel
      let P : Fin n → Measure (Fin d → ℝ) := fun i ↦ κ (x i)
      have hP_feas : P ∈ DiscreteProbFeasible x a p ζ := by
        refine mem_discreteProbFeasible_iff.mpr
          ⟨(discreteNominal_hasKernelLpMoment_iff hp0 ha_pos ha_sum).mp hκ_mem.1, ?_⟩
        rw [← discreteNominal_avgTransportCost hp0 ha_pos ha_sum hκ_mem.1]
        exact hκ_mem.2
      rw [discreteNominal_condDiffEnt hp ha_pos ha_sum hκ_mem.1]
      exact le_trans
        (le_iSup (fun _ : P ∈ DiscreteProbFeasible x a p ζ ↦
          ∑ i : Fin n, (a i : EReal) * diffEnt (P i)) hP_feas)
        (le_iSup (fun P' ↦ ⨆ _ : P' ∈ DiscreteProbFeasible x a p ζ,
          ∑ i : Fin n, (a i : EReal) * diffEnt (P' i)) P)
    · refine iSup₂_le fun P hP ↦ ?_
      have hP_mem := mem_discreteProbFeasible_iff.mp hP
      have _ : ∀ i, IsProbabilityMeasure (P i) := fun i ↦ (hP_mem.1 i).isProbabilityMeasure
      let κ := discreteCondKernel x P
      have _ := isMarkovKernel_discreteCondKernel x P
      have hκ_mom : HasKernelLpMoment p μ κ :=
        (discreteNominal_hasKernelLpMoment_iff hp0 ha_pos ha_sum).mpr fun i ↦ by
          simpa [κ, discreteCondKernel_apply_of_injective hx P i] using hP_mem.1 i
      have hκ_feas : κ ∈ AvgFeasible μ p ζ := by
        refine mem_avgFeasible_iff.mpr ⟨hκ_mom, ?_⟩
        rw [discreteNominal_avgTransportCost hp0 ha_pos ha_sum hκ_mom]
        simpa [κ, discreteCondKernel_apply_of_injective hx P] using hP_mem.2
      have hcond : condDiffEnt μ κ = ∑ i : Fin n, (a i : EReal) * diffEnt (P i) := by
        rw [discreteNominal_condDiffEnt hp ha_pos ha_sum hκ_mom]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [discreteCondKernel_apply_of_injective hx P i]
      rw [← hcond]
      exact le_trans (le_iSup (fun _ : κ ∈ AvgFeasible μ p ζ ↦ condDiffEnt μ κ) hκ_feas)
        (le_iSup (fun κ' ↦ ⨆ _ : κ' ∈ AvgFeasible μ p ζ, condDiffEnt μ κ') κ)
  · rw [hrep.1]
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun κ hκ ↦ ?_
      have hκ_mem := mem_avgFeasible_iff.mp hκ
      have _ := hκ_mem.1.isMarkovKernel
      let P : Fin n → Measure (Fin d → ℝ) := fun i ↦ κ (x i)
      have hP_feas : P ∈ DiscreteProbFeasible x a p ζ := by
        refine mem_discreteProbFeasible_iff.mpr
          ⟨(discreteNominal_hasKernelLpMoment_iff hp0 ha_pos ha_sum).mp hκ_mem.1, ?_⟩
        rw [← discreteNominal_avgTransportCost hp0 ha_pos ha_sum hκ_mem.1]
        exact hκ_mem.2
      rw [discreteNominal_comp (fun i ↦ (ha_pos i).le) ha_sum κ]
      exact le_trans
        (le_iSup (fun _ : P ∈ DiscreteProbFeasible x a p ζ ↦
          diffEnt (∑ i : Fin n, ENNReal.ofReal (a i) • P i)) hP_feas)
        (le_iSup (fun P' ↦ ⨆ _ : P' ∈ DiscreteProbFeasible x a p ζ,
          diffEnt (∑ i : Fin n, ENNReal.ofReal (a i) • P' i)) P)
    · refine iSup₂_le fun P hP ↦ ?_
      have hP_mem := mem_discreteProbFeasible_iff.mp hP
      have _ : ∀ i, IsProbabilityMeasure (P i) := fun i ↦ (hP_mem.1 i).isProbabilityMeasure
      let κ := discreteCondKernel x P
      have _ := isMarkovKernel_discreteCondKernel x P
      have hκ_mom : HasKernelLpMoment p μ κ :=
        (discreteNominal_hasKernelLpMoment_iff hp0 ha_pos ha_sum).mpr fun i ↦ by
          simpa [κ, discreteCondKernel_apply_of_injective hx P i] using hP_mem.1 i
      have hκ_feas : κ ∈ AvgFeasible μ p ζ := by
        refine mem_avgFeasible_iff.mpr ⟨hκ_mom, ?_⟩
        rw [discreteNominal_avgTransportCost hp0 ha_pos ha_sum hκ_mom]
        simpa [κ, discreteCondKernel_apply_of_injective hx P] using hP_mem.2
      have hcomp : κ ∘ₘ μ = ∑ i : Fin n, ENNReal.ofReal (a i) • P i := by
        rw [discreteNominal_comp (fun i ↦ (ha_pos i).le) ha_sum κ]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [discreteCondKernel_apply_of_injective hx P i]
      rw [← hcomp]
      exact le_trans (le_iSup (fun _ : κ ∈ AvgFeasible μ p ζ ↦ diffEnt (κ ∘ₘ μ)) hκ_feas)
        (le_iSup (fun κ' ↦ ⨆ _ : κ' ∈ AvgFeasible μ p ζ, diffEnt (κ' ∘ₘ μ)) κ)

end SemiDiscrete

section FullyDiscrete

variable {d n m : ℕ}

/-- Probability simplex `Δₘ = {b ∈ ℝ₊ᵐ : ∑ j, bⱼ = 1}` (`corollary:fully_discrete`). -/
def Simplex (m : ℕ) : Set (Fin m → ℝ) :=
  {b | (∀ j, 0 ≤ b j) ∧ ∑ j, b j = 1}

theorem simplex_def (m : ℕ) : Simplex m = {b | (∀ j, 0 ≤ b j) ∧ ∑ j, b j = 1} := by
  rw [Simplex]

@[simp] theorem mem_simplex_iff {m : ℕ} {b : Fin m → ℝ} :
    b ∈ Simplex m ↔ (∀ j, 0 ≤ b j) ∧ ∑ j, b j = 1 := by
  rw [Simplex]; rfl

/-- Discrete Shannon entropy `H(b) = -∑ j, bⱼ log bⱼ` (`corollary:fully_discrete`). -/
def shannonEnt (b : Fin m → ℝ) : ℝ :=
  -∑ j : Fin m, b j * Real.log (b j)

theorem shannonEnt_def (b : Fin m → ℝ) :
    shannonEnt b = -∑ j : Fin m, b j * Real.log (b j) := by
  rw [shannonEnt]

/-- Discrete measure on `{v₁, …, vₘ}` with weights `b ∈ Δₘ`. -/
def discreteTargetMeasure (v : Fin m → (Fin d → ℝ)) (b : Fin m → ℝ) : Measure (Fin d → ℝ) :=
  discreteNominal v b

theorem discreteTargetMeasure_def (v : Fin m → (Fin d → ℝ)) (b : Fin m → ℝ) :
    discreteTargetMeasure v b = discreteNominal v b := by
  rw [discreteTargetMeasure]

/-- Counting reference measure `ν₀ = ∑ j, δ_{vⱼ}` on the finite target alphabet `{v₁, …, vₘ}`. -/
def discreteCountingMeasure (v : Fin m → (Fin d → ℝ)) : Measure (Fin d → ℝ) :=
  ∑ j : Fin m, Measure.dirac (v j)

theorem discreteCountingMeasure_def (v : Fin m → (Fin d → ℝ)) :
    discreteCountingMeasure v = ∑ j : Fin m, Measure.dirac (v j) := by
  rw [discreteCountingMeasure]

/-- Feasible simplex family `{bᵢ ∈ Δₘ}` satisfying the fully discrete average transport
constraint `∑ i, ∑ j, aᵢ bᵢⱼ ‖xᵢ - vⱼ‖_p^p ≤ ζ^p` (`corollary:fully_discrete`). -/
def DiscreteSimplexFeasible (x : Fin n → (Fin d → ℝ)) (v : Fin m → (Fin d → ℝ))
    (a : Fin n → ℝ) (p ζ : ℝ) : Set (Fin n → (Fin m → ℝ)) :=
  {b | (∀ i, b i ∈ Simplex m) ∧
    ∑ i : Fin n, ∑ j : Fin m, a i * b i j * lpVecNormPow p (x i - v j) ≤ ζ ^ p}

theorem discreteSimplexFeasible_def (x : Fin n → (Fin d → ℝ)) (v : Fin m → (Fin d → ℝ))
    (a : Fin n → ℝ) (p ζ : ℝ) :
    DiscreteSimplexFeasible x v a p ζ =
      {b | (∀ i, b i ∈ Simplex m) ∧
        ∑ i : Fin n, ∑ j : Fin m, a i * b i j * lpVecNormPow p (x i - v j) ≤ ζ ^ p} := by
  rw [DiscreteSimplexFeasible]

@[simp] theorem mem_discreteSimplexFeasible_iff {x : Fin n → (Fin d → ℝ)}
    {v : Fin m → (Fin d → ℝ)} {a : Fin n → ℝ} {p ζ : ℝ} {b : Fin n → (Fin m → ℝ)} :
    b ∈ DiscreteSimplexFeasible x v a p ζ ↔
      (∀ i, b i ∈ Simplex m) ∧
      ∑ i : Fin n, ∑ j : Fin m, a i * b i j * lpVecNormPow p (x i - v j) ≤ ζ ^ p := by
  rw [DiscreteSimplexFeasible]; rfl

/-- **Fully discrete representation** (`corollary:fully_discrete`):
when conditional laws are supported on distinct points `{v₁, …, vₘ}`, the induced marginal,
transport cost, discrete Shannon entropies, and A-MEP / W-MEP problems reduce to finite-dimensional
simplex optimization over `DiscreteSimplexFeasible x v a p ζ`. -/
theorem fully_discrete_representation {p ζ : ℝ} (hp : 0 ≤ p)
    (x : Fin n → (Fin d → ℝ)) {v : Fin m → (Fin d → ℝ)} (hv : Function.Injective v)
    {a : Fin n → ℝ} (ha_nonneg : ∀ i, 0 ≤ a i) (_ha_sum : ∑ i, a i = 1)
    {b : Fin n → (Fin m → ℝ)} (hb : ∀ i, b i ∈ Simplex m) :
    let P : Fin n → Measure (Fin d → ℝ) := fun i ↦ discreteTargetMeasure v (b i)
    let ν₀ := discreteCountingMeasure v
    (∀ i j, (P i {v j}).toReal = b i j) ∧
      (∑ i : Fin n, ENNReal.ofReal (a i) • P i =
        discreteTargetMeasure v (fun j ↦ ∑ i : Fin n, a i * b i j)) ∧
      (∑ i : Fin n, a i * ∫ w, lpVecNormPow p (x i - w) ∂(P i) =
        ∑ i : Fin n, ∑ j : Fin m, a i * b i j * lpVecNormPow p (x i - v j)) ∧
      ((∀ i, HasLpMoment p (P i)) ∧
        (P ∈ DiscreteProbFeasible x a p ζ ↔ b ∈ DiscreteSimplexFeasible x v a p ζ)) ∧
      (∀ i, -TauCeti.boltzmannEntropy ν₀ (P i) = (shannonEnt (b i) : EReal)) ∧
      (-TauCeti.boltzmannEntropy ν₀ (∑ i : Fin n, ENNReal.ofReal (a i) • P i) =
        (shannonEnt (fun j ↦ ∑ i : Fin n, a i * b i j) : EReal)) := by
  intro P ν₀
  have hP_eval : ∀ (c : Fin m → ℝ), (∀ j, 0 ≤ c j) → ∀ j,
      (discreteTargetMeasure v c {v j}).toReal = c j := fun c hc j ↦ by
    rw [discreteTargetMeasure_def, discreteNominal_def, finset_sum_measure_apply]
    rw [Finset.sum_eq_single j]
    · simp [ENNReal.toReal_ofReal (hc j)]
    · intro k _ hkj
      simp [hv.ne hkj]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hbij : ∀ i j, (P i {v j}).toReal = b i j := fun i j ↦
    hP_eval (b i) (hb i).1 j
  have hmix : ∑ i : Fin n, ENNReal.ofReal (a i) • P i =
      discreteTargetMeasure v (fun j ↦ ∑ i : Fin n, a i * b i j) := by
    refine Measure.ext fun s hs ↦ ?_
    simp only [P, discreteTargetMeasure_def, discreteNominal_def]
    rw [finset_sum_measure_apply, finset_sum_measure_apply]
    simp only [smul_apply, smul_eq_mul, finset_sum_measure_apply]
    calc ∑ i : Fin n, ENNReal.ofReal (a i) *
            ∑ j : Fin m, ENNReal.ofReal (b i j) * Measure.dirac (v j) s
        = ∑ i : Fin n, ∑ j : Fin m,
            ENNReal.ofReal (a i * b i j) * Measure.dirac (v j) s := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← mul_assoc, ← ENNReal.ofReal_mul (ha_nonneg i)]
      _ = ∑ j : Fin m, (∑ i : Fin n, ENNReal.ofReal (a i * b i j)) * Measure.dirac (v j) s := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_mul]
      _ = ∑ j : Fin m, ENNReal.ofReal (∑ i : Fin n, a i * b i j) * Measure.dirac (v j) s := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ mul_nonneg (ha_nonneg i) ((hb i).1 j))]
  have hcost : ∑ i : Fin n, a i * ∫ w, lpVecNormPow p (x i - w) ∂(P i) =
      ∑ i : Fin n, ∑ j : Fin m, a i * b i j * lpVecNormPow p (x i - v j) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hint_i : ∀ j ∈ (Finset.univ : Finset (Fin m)),
        Integrable (fun w ↦ lpVecNormPow p (x i - w))
          (ENNReal.ofReal (b i j) • Measure.dirac (v j)) := fun j _ ↦
      (integrable_dirac' ((measurable_lpVecNormPow p).comp
        (measurable_const.sub measurable_id)).stronglyMeasurable eNorm_lt_top).smul_measure
        ENNReal.ofReal_ne_top
    rw [show P i = ∑ j : Fin m, ENNReal.ofReal (b i j) • Measure.dirac (v j) from rfl,
      integral_finset_sum_measure' hint_i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_smul_measure, ENNReal.toReal_ofReal ((hb i).1 j), smul_eq_mul,
      integral_dirac _ (v j)]
    ring
  have hmom : ∀ i, HasLpMoment p (P i) := fun i ↦
    discreteNominal_hasLpMoment hp v (hb i).1 (hb i).2
  have hfeas : P ∈ DiscreteProbFeasible x a p ζ ↔ b ∈ DiscreteSimplexFeasible x v a p ζ := by
    rw [mem_discreteProbFeasible_iff, mem_discreteSimplexFeasible_iff, hcost]
    exact ⟨fun h ↦ ⟨hb, h.2⟩, fun h ↦ ⟨hmom, h.2⟩⟩
  have hboltz : ∀ (c : Fin m → ℝ), (∀ j, 0 ≤ c j) →
      -TauCeti.boltzmannEntropy ν₀ (discreteTargetMeasure v c) = (shannonEnt c : EReal) :=
    fun c hc ↦ by
      have _ : IsFiniteMeasure ν₀ := ⟨by
        dsimp only [ν₀]
        rw [discreteCountingMeasure_def, finset_sum_measure_apply]
        simp⟩
      let gNN : (Fin d → ℝ) → ℝ≥0 := fun y ↦
        ∑ j : Fin m, if y = v j then Real.toNNReal (c j) else 0
      have hgNN_meas : Measurable gNN := by
        refine Finset.measurable_sum _ fun j _ ↦ ?_
        exact Measurable.ite ((measurableSet_singleton (v j)).preimage measurable_id)
          measurable_const measurable_const
      have hwith : ν₀.withDensity (fun y ↦ (gNN y : ℝ≥0∞)) = discreteTargetMeasure v c := by
        refine Measure.ext fun s hs ↦ ?_
        rw [withDensity_apply _ hs, ← lintegral_indicator hs]
        dsimp only [ν₀]
        rw [discreteCountingMeasure_def, lintegral_finset_sum_measure',
          discreteTargetMeasure_def, discreteNominal_def, finset_sum_measure_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [smul_apply, smul_eq_mul,
          lintegral_dirac' _ ((hgNN_meas.coe_nnreal_ennreal).indicator hs)]
        by_cases hmem : v j ∈ s
        · have hg_vj : gNN (v j) = Real.toNNReal (c j) := by
            dsimp only [gNN]
            rw [Finset.sum_eq_single j]
            · exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h
            · intro k _ hkj; simp [hv.ne hkj.symm]
            · intro hk; exact absurd (Finset.mem_univ _) hk
          simp [Set.indicator_of_mem hmem, hg_vj]
          rfl
        · simp [hmem]
      have h_pe : TauCeti.potentialEnergy (fun y ↦ (gNN y : ℝ) * Real.log (gNN y)) ν₀ =
          ((∑ j : Fin m, c j * Real.log (c j) : ℝ) : EReal) := by
        have hmeas_pe : Measurable (fun y : Fin d → ℝ ↦ (gNN y : ℝ) * Real.log (gNN y)) :=
          (NNReal.continuous_coe.measurable.comp hgNN_meas).mul
            (Real.measurable_log.comp (NNReal.continuous_coe.measurable.comp hgNN_meas))
        have hint : Integrable (fun y : Fin d → ℝ ↦ (gNN y : ℝ) * Real.log (gNN y)) ν₀ := by
          dsimp only [ν₀]
          rw [discreteCountingMeasure_def]
          exact integrable_finset_sum_measure'.mpr fun j _ ↦
            integrable_dirac' hmeas_pe.stronglyMeasurable eNorm_lt_top
        rw [TauCeti.potentialEnergy_of_integrable hint]
        dsimp only [ν₀]
        rw [discreteCountingMeasure_def, integral_finset_sum_measure']
        · congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [integral_dirac _ (v j)]
          have hg_vj : (gNN (v j) : ℝ) = c j := by
            dsimp only [gNN]
            rw [Finset.sum_eq_single j]
            · simp [Real.coe_toNNReal _ (hc j)]
            · intro k _ hkj; simp [hv.ne hkj.symm]
            · intro hk; exact absurd (Finset.mem_univ _) hk
          rw [hg_vj]
        · intro j _
          exact integrable_dirac' hmeas_pe.stronglyMeasurable eNorm_lt_top
      rw [← hwith, TauCeti.boltzmannEntropy_withDensity hgNN_meas.aemeasurable, h_pe,
        shannonEnt_def, EReal.coe_neg]
  exact ⟨hbij, hmix, hcost, ⟨hmom, hfeas⟩, fun i ↦ hboltz (b i) (hb i).1,
    by rw [hmix]; exact hboltz (fun j ↦ ∑ i, a i * b i j) fun j ↦
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (ha_nonneg i) ((hb i).1 j)⟩

/-- Feasible conditional perturbation laws in `DiscreteProbFeasible x a p ζ` supported on
`{v₁, …, vₘ}`. -/
def DiscreteTargetProbFeasible (x : Fin n → (Fin d → ℝ)) (v : Fin m → (Fin d → ℝ))
    (a : Fin n → ℝ) (p ζ : ℝ) : Set (Fin n → Measure (Fin d → ℝ)) :=
  {P | P ∈ DiscreteProbFeasible x a p ζ ∧
    ∃ b : Fin n → Fin m → ℝ, (∀ i, b i ∈ Simplex m) ∧ ∀ i, P i = discreteTargetMeasure v (b i)}

theorem discreteTargetProbFeasible_def (x : Fin n → (Fin d → ℝ)) (v : Fin m → (Fin d → ℝ))
    (a : Fin n → ℝ) (p ζ : ℝ) :
    DiscreteTargetProbFeasible x v a p ζ = {P | P ∈ DiscreteProbFeasible x a p ζ ∧
      ∃ b : Fin n → Fin m → ℝ,
        (∀ i, b i ∈ Simplex m) ∧ ∀ i, P i = discreteTargetMeasure v (b i)} := by
  rw [DiscreteTargetProbFeasible]

@[simp] theorem mem_discreteTargetProbFeasible_iff {x : Fin n → (Fin d → ℝ)}
    {v : Fin m → (Fin d → ℝ)} {a : Fin n → ℝ} {p ζ : ℝ} {P : Fin n → Measure (Fin d → ℝ)} :
    P ∈ DiscreteTargetProbFeasible x v a p ζ ↔ P ∈ DiscreteProbFeasible x a p ζ ∧
      ∃ b : Fin n → Fin m → ℝ,
        (∀ i, b i ∈ Simplex m) ∧ ∀ i, P i = discreteTargetMeasure v (b i) := by
  rw [DiscreteTargetProbFeasible]; rfl

/-- **Fully discrete optimization-supremum representation** (`corollary:fully_discrete`):
for conditional laws supported on distinct `{v₁, …, vₘ}` (relative to `ν₀ = ∑ j, δ_{vⱼ}`), the
A-MEP and W-MEP suprema over `DiscreteTargetProbFeasible x v a p ζ` equal the simplex suprema
over `DiscreteSimplexFeasible x v a p ζ`. -/
theorem fully_discrete_sup_representation {p ζ : ℝ} (hp : 0 ≤ p)
    (x : Fin n → (Fin d → ℝ)) {v : Fin m → (Fin d → ℝ)} (hv : Function.Injective v)
    {a : Fin n → ℝ} (ha_nonneg : ∀ i, 0 ≤ a i) (ha_sum : ∑ i, a i = 1) :
    let ν₀ := discreteCountingMeasure v
    (⨆ P ∈ DiscreteTargetProbFeasible x v a p ζ,
        ∑ i : Fin n, (a i : EReal) * (-TauCeti.boltzmannEntropy ν₀ (P i))) =
      (⨆ b ∈ DiscreteSimplexFeasible x v a p ζ,
        ((∑ i : Fin n, a i * shannonEnt (b i) : ℝ) : EReal)) ∧
    (⨆ P ∈ DiscreteTargetProbFeasible x v a p ζ,
        -TauCeti.boltzmannEntropy ν₀ (∑ i : Fin n, ENNReal.ofReal (a i) • P i)) =
      (⨆ b ∈ DiscreteSimplexFeasible x v a p ζ,
        ((shannonEnt (fun j ↦ ∑ i : Fin n, a i * b i j) : ℝ) : EReal)) := by
  intro ν₀
  have hsup : ∀ (f : (Fin n → Measure (Fin d → ℝ)) → EReal) (g : (Fin n → Fin m → ℝ) → EReal),
      (∀ b, (∀ i, b i ∈ Simplex m) → f (fun i ↦ discreteTargetMeasure v (b i)) = g b) →
      (⨆ P ∈ DiscreteTargetProbFeasible x v a p ζ, f P) =
        ⨆ b ∈ DiscreteSimplexFeasible x v a p ζ, g b := fun f g hfg ↦ by
    refine le_antisymm (iSup₂_le fun P hP ↦ ?_) (iSup₂_le fun b hb ↦ ?_)
    · rcases mem_discreteTargetProbFeasible_iff.mp hP with ⟨hP_feas, b, hb, hPb⟩
      have hP_eq : P = fun i ↦ discreteTargetMeasure v (b i) := funext hPb
      have hrep := fully_discrete_representation (ζ := ζ) hp x hv ha_nonneg ha_sum hb
      rw [hP_eq, hfg b hb]
      exact le_iSup₂_of_le b (hrep.2.2.2.1.2.mp (hP_eq ▸ hP_feas)) le_rfl
    · have hb_s : ∀ i, b i ∈ Simplex m := (mem_discreteSimplexFeasible_iff.mp hb).1
      have hrep := fully_discrete_representation (ζ := ζ) hp x hv ha_nonneg ha_sum hb_s
      rw [← hfg b hb_s]
      exact le_iSup₂_of_le (fun i ↦ discreteTargetMeasure v (b i))
        (mem_discreteTargetProbFeasible_iff.mpr ⟨hrep.2.2.2.1.2.mpr hb, b, hb_s, fun _ ↦ rfl⟩)
        le_rfl
  refine ⟨hsup _ _ fun b hb ↦ ?_, hsup _ _ fun b hb ↦
    (fully_discrete_representation (ζ := ζ) hp x hv ha_nonneg ha_sum hb).2.2.2.2.2⟩
  have hrep := fully_discrete_representation (ζ := ζ) hp x hv ha_nonneg ha_sum hb
  rw [ereal_coe_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hrep.2.2.2.2.1 i, ← EReal.coe_mul]

end FullyDiscrete

section GapDecomposition

variable {d n : ℕ}

/-- Weighted Jensen–Shannon divergence `JS_a(P₁, …, Pₙ) = ∑ i, aᵢ KL(Pᵢ ‖ ∑ j, aⱼ Pⱼ)`.
This matches the mutual-information term in `proposition:gap_decomposition` (formalization note on
the printed formula discrepancy in the Jensen–Shannon remark). -/
def weightedJS (a : Fin n → ℝ) (P : Fin n → Measure (Fin d → ℝ)) : ℝ≥0∞ :=
  ∑ i : Fin n, ENNReal.ofReal (a i) * klDiv (P i) (∑ j : Fin n, ENNReal.ofReal (a j) • P j)

theorem weightedJS_def (a : Fin n → ℝ) (P : Fin n → Measure (Fin d → ℝ)) :
    weightedJS a P =
      ∑ i : Fin n,
        ENNReal.ofReal (a i) * klDiv (P i) (∑ j : Fin n, ENNReal.ofReal (a j) • P j) := by
  rw [weightedJS]

/-- Formula printed in the Jensen–Shannon remark of `sections/discrete.tex` (printed formula
discrepancy): `∑ i, aᵢ KL(Pᵢ ‖ aᵢ ∑ j, Pⱼ)`, which uses the unnormalized `aᵢ ∑ j, Pⱼ` instead of
the mixture `∑ j, aⱼ Pⱼ`. -/
def printedJS (a : Fin n → ℝ) (P : Fin n → Measure (Fin d → ℝ)) : ℝ≥0∞ :=
  ∑ i : Fin n, ENNReal.ofReal (a i) * klDiv (P i) (ENNReal.ofReal (a i) • ∑ j : Fin n, P j)

theorem printedJS_def (a : Fin n → ℝ) (P : Fin n → Measure (Fin d → ℝ)) :
    printedJS a P =
      ∑ i : Fin n,
        ENNReal.ofReal (a i) * klDiv (P i) (ENNReal.ofReal (a i) • ∑ j : Fin n, P j) := by
  rw [printedJS]

/-- **Entropy-gap decomposition for discretely supported nominal distributions**
(`proposition:gap_decomposition`):
when `P_A` and `P_W` induce finite entropies `h(P_A i)`, `h(P̄_A)`, `h(P̄_W)`,
the gap `Δ = h(P̄_W) - ∑ i, aᵢ h(P_A i)` equals
`(h(P̄_W) - h(P̄_A)) + ∑ i, aᵢ KL(P_A i ‖ P̄_A)` and
`(h(P̄_W) - h(P̄_A)) + I(X; V^A)`. -/
theorem gap_decomposition {p : ℝ} (hp : 1 ≤ p)
    {x : Fin n → (Fin d → ℝ)} (hx : Function.Injective x)
    {a : Fin n → ℝ} (ha_pos : ∀ i, 0 < a i) (ha_sum : ∑ i, a i = 1)
    {P_A : Fin n → Measure (Fin d → ℝ)} (hPA_mom : ∀ i, HasLpMoment p (P_A i))
    (hPA_fin : ∀ i, diffEnt (P_A i) ≠ ⊥)
    (hPbarA_fin : diffEnt (∑ i : Fin n, ENNReal.ofReal (a i) • P_A i) ≠ ⊥)
    (PbarW : Measure (Fin d → ℝ)) :
    let PbarA := ∑ i : Fin n, ENNReal.ofReal (a i) • P_A i
    let μ := discreteNominal x a
    let κA := discreteCondKernel x P_A
    let Δ := diffEnt PbarW - ∑ i : Fin n, (a i : EReal) * diffEnt (P_A i)
    (jointMutualInfo μ κA : EReal) = (weightedJS a P_A : EReal) ∧
      (weightedJS a P_A : EReal) = diffEnt PbarA - ∑ i : Fin n, (a i : EReal) * diffEnt (P_A i) ∧
      Δ = (diffEnt PbarW - diffEnt PbarA) + (weightedJS a P_A : EReal) ∧
      Δ = (diffEnt PbarW - diffEnt PbarA) + (jointMutualInfo μ κA : EReal) := by
  intro PbarA μ κA Δ
  have hp0 : 0 ≤ p := by linarith
  have hμP := discreteNominal_isProbabilityMeasure x (fun i ↦ (ha_pos i).le) ha_sum
  have hPi_prob : ∀ i, IsProbabilityMeasure (P_A i) := fun i ↦ (hPA_mom i).isProbabilityMeasure
  have _ : IsMarkovKernel κA := isMarkovKernel_discreteCondKernel x P_A
  have hκA_mom : HasKernelLpMoment p μ κA :=
    (discreteNominal_hasKernelLpMoment_iff hp0 ha_pos ha_sum).mpr fun i ↦ by
      simpa [κA, discreteCondKernel_apply_of_injective hx P_A i] using hPA_mom i
  have hκA_comp : κA ∘ₘ μ = PbarA := by
    rw [discreteNominal_comp (fun i ↦ (ha_pos i).le) ha_sum κA]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [discreteCondKernel_apply_of_injective hx P_A i]
  have hPbarA_mom : HasLpMoment p PbarA := by
    rw [← hκA_comp]; exact hκA_mom.hasLpMoment_comp
  have hPbarA_prob : IsProbabilityMeasure PbarA := hPbarA_mom.isProbabilityMeasure
  have hI_eq : (jointMutualInfo μ κA : EReal) = (weightedJS a P_A : EReal) := by
    rw [jointMutualInfo_def, mutualInfo_def, Measure.fst_compProd, Measure.snd_compProd, hκA_comp]
    have hcomp_prod : μ.prod PbarA = μ ⊗ₘ Kernel.const (Fin d → ℝ) PbarA :=
      Measure.compProd_const.symm
    rw [hcomp_prod, TauCeti.klDiv_compProd_right]
    simp only [Kernel.const_apply]
    dsimp only [μ]
    rw [discreteNominal_def, lintegral_finset_sum_measure', ereal_coe_ennreal_sum,
      weightedJS_def, ereal_coe_ennreal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [lintegral_smul_measure, smul_eq_mul, lintegral_dirac (x i),
      discreteCondKernel_apply_of_injective hx P_A i]
  have hPi_lt_top : ∀ i, diffEnt (P_A i) < ⊤ := fun i ↦
    diffEnt_lt_top_of_hasLpMoment hp (hPA_mom i)
  have hPi_coe : ∀ i, ∃ r : ℝ, diffEnt (P_A i) = (r : EReal) := fun i ↦
    ⟨(diffEnt (P_A i)).toReal, (EReal.coe_toReal (hPi_lt_top i).ne (hPA_fin i)).symm⟩
  choose r hr using hPi_coe
  have hmul_coe : ∀ i, (a i : EReal) * diffEnt (P_A i) = ((a i * r i : ℝ) : EReal) := fun i ↦ by
    rw [hr i, ← EReal.coe_mul]
  have hsum_coe : ∑ i : Fin n, (a i : EReal) * diffEnt (P_A i) =
      ((∑ i : Fin n, a i * r i : ℝ) : EReal) := by
    simp_rw [hmul_coe]
    exact (ereal_coe_sum Finset.univ fun i ↦ a i * r i).symm
  have hPbar_lt_top : diffEnt PbarA < ⊤ := diffEnt_lt_top_of_hasLpMoment hp hPbarA_mom
  set pA : ℝ := (diffEnt PbarA).toReal
  have hpA_coe : diffEnt PbarA = (pA : EReal) :=
    (EReal.coe_toReal hPbar_lt_top.ne hPbarA_fin).symm
  have hJS_eq : (weightedJS a P_A : EReal) =
      diffEnt PbarA - ∑ i : Fin n, (a i : EReal) * diffEnt (P_A i) := by
    have hcond_eq := condDiffEnt_eq_diffEnt_sub_mutualInfo hp hκA_mom
    rw [discreteNominal_condDiffEnt hp ha_pos ha_sum hκA_mom] at hcond_eq
    have hcond_eq_sum : (∑ i : Fin n, (a i : EReal) * diffEnt (κA (x i))) =
        ∑ i : Fin n, (a i : EReal) * diffEnt (P_A i) :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [discreteCondKernel_apply_of_injective hx P_A i]
    rw [hκA_comp, hcond_eq_sum] at hcond_eq
    have hI_lt_top : jointMutualInfo μ κA ≠ ⊤ := by
      intro htop
      rw [htop, EReal.coe_ennreal_top, hpA_coe, EReal.sub_top, hsum_coe] at hcond_eq
      exact EReal.bot_ne_coe _ hcond_eq.symm
    set mI : ℝ := (jointMutualInfo μ κA).toReal
    have hmI_coe : (jointMutualInfo μ κA : EReal) = (mI : EReal) :=
      (EReal.coe_ennreal_toReal hI_lt_top).symm
    rw [hpA_coe, hmI_coe, ← EReal.coe_sub, hsum_coe, EReal.coe_eq_coe_iff] at hcond_eq
    rw [← hI_eq, hmI_coe, hpA_coe, hsum_coe, ← EReal.coe_sub, EReal.coe_eq_coe_iff]
    linarith
  have hΔ_eq : Δ = (diffEnt PbarW - diffEnt PbarA) + (weightedJS a P_A : EReal) := by
    dsimp only [Δ]
    rw [hJS_eq, hpA_coe, hsum_coe, ← EReal.coe_sub]
    rcases eq_or_ne (diffEnt PbarW) ⊤ with htop | hntop
    · rw [htop, EReal.top_sub_coe, EReal.top_sub_coe, EReal.top_add_coe]
    · rcases eq_or_ne (diffEnt PbarW) ⊥ with hbot | hnbot
      · rw [hbot, EReal.bot_sub, EReal.bot_sub, EReal.bot_add]
      · set pW : ℝ := (diffEnt PbarW).toReal
        have hpW_coe : diffEnt PbarW = (pW : EReal) :=
          (EReal.coe_toReal hntop hnbot).symm
        rw [hpW_coe, ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_add, EReal.coe_eq_coe_iff]
        ring
  exact ⟨hI_eq, hJS_eq, hΔ_eq, by rwa [← hI_eq] at hΔ_eq⟩

/-- **Formalization note (printed formula discrepancy in the Jensen–Shannon remark of
`sections/discrete.tex`)**: for non-uniform weights `a = ![1/4, 3/4]` and
`P₀ = P₁ = gaussianReal 0 1` (embedded in `Fin 1 → ℝ`), the true weighted Jensen–Shannon
divergence `weightedJS a P` is `0`, whereas the printed expression
`printedJS a P = ∑ i, aᵢ KL(Pᵢ ‖ aᵢ ∑ⱼ Pⱼ)` is strictly positive (`≠ 0`), so the printed formula
disagrees with `∑ i, aᵢ KL(Pᵢ ‖ ∑ⱼ aⱼ Pⱼ)`. -/
theorem erratum_jensen_shannon :
    let ν : Measure (Fin 1 → ℝ) :=
      (ProbabilityTheory.gaussianReal 0 1).map (fun x : ℝ ↦ fun _ : Fin 1 ↦ x)
    let a : Fin 2 → ℝ := ![1 / 4, 3 / 4]
    let P : Fin 2 → Measure (Fin 1 → ℝ) := ![ν, ν]
    (∀ i, 0 < a i) ∧ (∑ i : Fin 2, a i = 1) ∧
      (∀ i, IsProbabilityMeasure (P i)) ∧
      weightedJS a P = 0 ∧ printedJS a P ≠ 0 ∧ printedJS a P ≠ weightedJS a P := by
  intro ν a P
  have ha_pos : ∀ i, 0 < a i := fun i ↦ by fin_cases i <;> norm_num [a]
  have ha_sum : ∑ i : Fin 2, a i = 1 := by simp [a, Fin.sum_univ_two]; norm_num
  have hmap_meas : Measurable (fun x : ℝ ↦ fun _ : Fin 1 ↦ x) :=
    Measurable.of_eval fun _ ↦ measurable_id
  have hνP : IsProbabilityMeasure ν :=
    ⟨by rw [Measure.map_apply hmap_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hPP : ∀ i, IsProbabilityMeasure (P i) := fun i ↦ by fin_cases i <;> exact hνP
  have hmix_eq : ∑ j : Fin 2, ENNReal.ofReal (a j) • P j = ν := by
    rw [Fin.sum_univ_two]
    simp only [a, P, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← add_smul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hw_zero : weightedJS a P = 0 := by
    rw [weightedJS_def, hmix_eq, Fin.sum_univ_two]
    simp [P, InformationTheory.klDiv_self]
  have hprinted_ne : printedJS a P ≠ 0 := by
    intro h0
    rw [printedJS_def, Fin.sum_univ_two, add_eq_zero] at h0
    have hterm0 := h0.1
    rw [mul_eq_zero] at hterm0
    have ha0_ne : ENNReal.ofReal (a 0) ≠ 0 := by simp [a]
    have hkl0 : klDiv (P 0) (ENNReal.ofReal (a 0) • ∑ j : Fin 2, P j) = 0 :=
      hterm0.resolve_left ha0_ne
    have hsumP : ∑ j : Fin 2, P j = (2 : ℝ≥0∞) • ν := by
      rw [Fin.sum_univ_two]
      simp only [P, Matrix.cons_val_zero, Matrix.cons_val_one]
      ext s
      simp [two_mul]
    rw [hsumP] at hkl0
    have hfin1 : IsFiniteMeasure (P 0) := inferInstance
    have hfin2 : IsFiniteMeasure (ENNReal.ofReal (a 0) • ((2 : ℝ≥0∞) • ν)) := by
      refine ⟨?_⟩
      simp only [a, Matrix.cons_val_zero, smul_apply, smul_eq_mul, measure_univ, mul_one]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by norm_num)
    have heq := (InformationTheory.klDiv_eq_zero_iff).mp hkl0
    have huniv := congrArg (fun m : Measure (Fin 1 → ℝ) ↦ m univ) heq
    simp only [P, Matrix.cons_val_zero, measure_univ, smul_apply, smul_eq_mul, a, mul_one] at huniv
    have hreal := congrArg ENNReal.toReal huniv
    simp only [ENNReal.toReal_one, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 4), ENNReal.toReal_ofNat] at hreal
    norm_num at hreal
  exact ⟨ha_pos, ha_sum, hPP, hw_zero, hprinted_ne, by simp [hw_zero, hprinted_ne]⟩

end GapDecomposition

end Papers.arxiv_2611_12752
