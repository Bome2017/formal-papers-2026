module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianyi Ma, Kabir A. Verchand, Chao Gao,
   Richard J. Samworth, "Adaptive confidence intervals with missing data", arXiv:2609.28336v1,
   https://arxiv.org/abs/2609.28336. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Moments.Covariance
public import Papers.arxiv_2609_28336.Causal
public import Papers.arxiv_2609_28336.CausalModel
public import Papers.arxiv_2609_28336.GaussianMinimaxRates
public import Papers.arxiv_2609_28336.GaussianWarmupAdaptive
public import Papers.arxiv_2609_28336.NonparametricBounded
public import Papers.arxiv_2609_28336.NonparametricSymmetric
public import Papers.arxiv_2609_28336.NonparametricTailLower
public import Papers.arxiv_2609_28336.NonparametricTailUpper

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2609_28336.Auxiliary
import Papers.arxiv_2609_28336.Basic
import Papers.arxiv_2609_28336.ConfidenceIntervals
import Papers.arxiv_2609_28336.ExtremeValues
import Papers.arxiv_2609_28336.NonparametricClasses
import Papers.arxiv_2609_28336.SampleStats
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Genuine-Carrier Counterexamples for Source Discrepancies (`arXiv:2609.28336v1`)

Genuine-carrier formal counterexamples for all eight mathematical errata in
`README.md#formalization-notes` for `arXiv:2609.28336v1`:
1. `erratum_hat_t_argmin_empty`: `eq:hat-t` (`main.tex:1088`), empty `argmin` under `ε = 0`.
2. `ciExt`, `erratum_all_unknown_lb_boundary`: boundary breakdown at `σ = σ_max` (`main.tex:1793`).
3. `erratum_nonparam_eps_condition`: inverted contamination condition (`main.tex:594`).
4. `erratum_ATE_lb_det_vs_rand`: deterministic vs. randomized `prop:ATE-lower-bound` (`766–776`).
5. `erratum_BD_asymp_sharp_no_delta`: `eq:BD-CI-asym-length` without `+ δ` (`main.tex:616, 1918`).
6. `erratum_FV_asymp_missing_factor_two_and_delta`: missing factor `2` & `+ δ` (`620, 2214`).
7. `erratum_tail_adapt_eps_zero`: `prop:tail-adapt` breakdown at `ε₁ = ε₂ = 0` (`2228–2242`).
8. `erratum_symmetric_sign_typo` (`2333`) and `erratum_causal_cov_stddev_units_*` (`779–807`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2609_28336

/-! ### Shared Analytical & Probability Helpers -/

section Helpers

private lemma log_8_lt_4 : Real.log 8 < 4 := by
  have hpow := pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9] : (2 : ℝ) < Real.exp 1)
    (by norm_num) (by norm_num : 4 ≠ 0)
  rw [← Real.exp_nat_mul] at hpow
  exact (Real.log_lt_log (by norm_num) (by norm_num at hpow; linarith)).trans_eq
    (by rw [Real.log_exp])

private lemma exists_gaussianQ_eq {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1 / 2) :
    ∃ t : ℝ, 0 ≤ t ∧ gaussianQ t = y := by
  rcases eq_or_lt_of_le hy1 with rfl | hlt
  · exact ⟨0, le_rfl, gaussianQ_zero⟩
  · obtain ⟨B, hB0, hB⟩ :=
      ((eventually_gt_atTop 0).and (tendsto_gaussianQ_atTop.eventually (Iio_mem_nhds hy0))).exists
    have hmem : -y ∈ Set.Icc (-gaussianQ 0) (-gaussianQ B) := by
      rw [gaussianQ_zero]; exact ⟨by linarith, by linarith⟩
    obtain ⟨t, ht, hqt⟩ :=
      intermediate_value_Icc hB0.le continuous_gaussianQ.neg.continuousOn hmem
    exact ⟨t, ht.1, by have hqt' : -gaussianQ t = -y := hqt; linarith⟩

private lemma gaussianQ_gaussianQInv_eq {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1 / 2) :
    0 ≤ gaussianQInv y ∧ gaussianQ (gaussianQInv y) = y := by
  have h : ∃ s : ℝ, 0 ≤ s ∧ gaussianQ s = y := exists_gaussianQ_eq hy0 hy1
  rw [gaussianQInv_def]; simp only [h, ↓reduceDIte]; exact h.choose_spec

/-- Two-point discrete probability measure `(1 - p) δ_a + p δ_b` on `ℝ`. -/
def twoPointMeasure (p a b : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - p) • Measure.dirac a + ENNReal.ofReal p • Measure.dirac b

lemma twoPointMeasure_def (p a b : ℝ) :
    twoPointMeasure p a b =
      ENNReal.ofReal (1 - p) • Measure.dirac a + ENNReal.ofReal p • Measure.dirac b := by rfl

lemma isProb_twoPointMeasure {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (a b : ℝ) :
    IsProbabilityMeasure (twoPointMeasure p a b) := ⟨by
  simp only [twoPointMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr hp1) hp0, sub_add_cancel, ENNReal.ofReal_one]⟩

lemma integral_twoPointMeasure (f : ℝ → ℝ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (a b : ℝ) : ∫ x, f x ∂twoPointMeasure p a b = (1 - p) * f a + p * f b := by
  have h1 := (integrable_dirac (a := a) (f := f) (by simp)).smul_measure
    (ENNReal.ofReal_ne_top (r := 1 - p))
  have h2 := (integrable_dirac (a := b) (f := f) (by simp)).smul_measure
    (ENNReal.ofReal_ne_top (r := p))
  rw [twoPointMeasure, integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, ENNReal.toReal_ofReal (sub_nonneg.mpr hp1),
    ENNReal.toReal_ofReal hp0, smul_eq_mul, smul_eq_mul]

/-- Symmetric half-MCAR missingness measure `(1 / 2) P_⋆ + (1 / 2) δ_⋆` on `RStar`. -/
def mHalf (P : Measure ℝ) : Measure RStar :=
  ENNReal.ofReal (1 / 2) • P.map RStar.ofReal + ENNReal.ofReal (1 / 2) • Measure.dirac RStar.star

lemma mHalf_mem_realisableModel (P : Measure ℝ) [IsProbabilityMeasure P] :
    mHalf P ∈ realisableModel P (1 / 2) 0 := by
  refine ⟨by norm_num, le_rfl, by norm_num, Measure.dirac RStar.star, dirac_star_mem_mnar P, ?_⟩
  rw [show (1 - (1 / 2 : ℝ) - 0 : ℝ) = 1 / 2 by norm_num, ENNReal.ofReal_zero, zero_smul, add_zero]
  rfl

lemma prob_ge_one_sub_of_compl_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {S : Set Ω} (hS : MeasurableSet S) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) (hcompl : μ Sᶜ ≤ ENNReal.ofReal α) : ENNReal.ofReal (1 - α) ≤ μ S := by
  rw [prob_compl_eq_one_sub hS, tsub_le_iff_right] at hcompl
  have h1 : ENNReal.ofReal (1 - α) + ENNReal.ofReal α = 1 := by
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hα1) hα0, sub_add_cancel, ENNReal.ofReal_one]
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp
    (by rw [h1]; exact hcompl.trans (by rw [add_comm]))

lemma prob_compl_le_of_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {S : Set Ω} (hS : MeasurableSet S) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) (hle : ENNReal.ofReal (1 - α) ≤ μ S) : μ Sᶜ ≤ ENNReal.ofReal α := by
  rw [prob_compl_eq_one_sub hS, tsub_le_iff_right]
  have h1 : ENNReal.ofReal (1 - α) + ENNReal.ofReal α = 1 := by
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hα1) hα0, sub_add_cancel, ENNReal.ofReal_one]
  rw [← h1, add_comm (ENNReal.ofReal (1 - α))]
  exact add_le_add le_rfl hle

private lemma bool_sym_of_half {μ : Measure Bool} [IsProbabilityMeasure μ]
    (htrue : μ {true} = ENNReal.ofReal (1 / 2)) : μ.map (!·) = μ := by
  have hfalse : μ {false} = ENNReal.ofReal (1 / 2) := by
    have hc : ({false} : Set Bool) = ({true} : Set Bool)ᶜ := by ext b; cases b <;> simp
    rw [hc, prob_compl_eq_one_sub (measurableSet_singleton true), htrue]
    have h1 : (1 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) := by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
    rw [h1, ENNReal.add_sub_cancel_left ENNReal.ofReal_ne_top]
  refine Measure.ext_iff_singleton.mpr fun b ↦ ?_
  have hnot : Measurable (!· : Bool → Bool) := measurable_of_countable _
  cases b <;> rw [Measure.map_apply hnot (measurableSet_singleton _)]
  · rw [show ((!· : Bool → Bool) ⁻¹' {false}) = {true} from by ext x; cases x <;> simp,
      htrue, hfalse]
  · rw [show ((!· : Bool → Bool) ⁻¹' {true}) = {false} from by ext x; cases x <;> simp,
      hfalse, htrue]

lemma pi_bool_map_ge_half {n : ℕ} (hn : 1 ≤ n) {M : Measure RStar}
    [IsProbabilityMeasure M] {g : RStar → Bool} (hg : Measurable g)
    (hg_half : M (g ⁻¹' {true}) = ENNReal.ofReal (1 / 2)) :
    (1 / 2 : ℝ) ≤ (Measure.pi fun _ : Fin n ↦ M).real
      {z | (1 / 2 : ℝ) ≤ ((Finset.univ.filter fun i ↦ g (z i) = true).card : ℝ) / n} := by
  let μBool : Measure Bool := M.map g
  have : IsProbabilityMeasure μBool :=
    (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr inferInstance
  have hsym := bool_sym_of_half (by rwa [Measure.map_apply hg (measurableSet_singleton true)])
  let flip : (Fin n → Bool) → (Fin n → Bool) := fun b i ↦ !(b i)
  have hnot : Measurable (!· : Bool → Bool) := measurable_of_countable _
  have hflip_meas : Measurable flip :=
    measurable_pi_iff.mpr fun i ↦ hnot.comp (measurable_pi_apply i)
  have hflip_map :
      (Measure.pi fun _ : Fin n ↦ μBool).map flip = Measure.pi fun _ : Fin n ↦ μBool := by
    dsimp [flip]; rw [Measure.pi_map_pi (μ := fun _ ↦ μBool) (fun _ ↦ hnot.aemeasurable)]
    have hsym' : μBool.map (fun x : Bool ↦ !x) = μBool := hsym
    simp_rw [hsym']
  let frac : (Fin n → Bool) → ℝ := fun b ↦ ((Finset.univ.filter fun i ↦ b i = true).card : ℝ) / n
  have hfrac_flip : ∀ b : Fin n → Bool, frac (flip b) = 1 - frac b := fun b ↦ by
    have hn_pos : (0 : ℝ) < n := by positivity
    have hdisj : Disjoint (Finset.univ.filter fun i ↦ b i = true)
        (Finset.univ.filter fun i ↦ b i = false) :=
      Finset.disjoint_filter.mpr fun i _ h1 h2 ↦ by simp [h1] at h2
    have hunion : (Finset.univ.filter fun i ↦ b i = true) ∪
        (Finset.univ.filter fun i ↦ b i = false) = Finset.univ := by
      ext i; cases hb : b i <;> simp [hb]
    have hcard : (Finset.univ.filter fun i ↦ b i = false).card +
        (Finset.univ.filter fun i ↦ b i = true).card = n := by
      rw [add_comm, ← Finset.card_union_of_disjoint hdisj, hunion,
        Finset.card_univ, Fintype.card_fin]
    have hfilt : (Finset.univ.filter fun i ↦ flip b i = true) =
        Finset.univ.filter fun i ↦ b i = false := by
      ext i; simp [flip]
    have hcardR : ((Finset.univ.filter fun i ↦ b i = false).card : ℝ) +
        ((Finset.univ.filter fun i ↦ b i = true).card : ℝ) = n := by exact_mod_cast hcard
    dsimp [frac]; rw [hfilt]; field_simp [hn_pos.ne']; linarith
  let S_ge : Set (Fin n → Bool) := {b | (1 / 2 : ℝ) ≤ frac b}
  have hS_ge_meas : MeasurableSet S_ge := (measurable_of_countable frac) measurableSet_Ici
  have hsub_flip : {b : Fin n → Bool | frac b < 1 / 2} ⊆ flip ⁻¹' S_ge := fun b hb ↦ by
    change frac b < 1 / 2 at hb
    change (1 / 2 : ℝ) ≤ frac (flip b); rw [hfrac_flip b]; linarith
  have hlt_le : (Measure.pi fun _ : Fin n ↦ μBool).real {b | frac b < 1 / 2} ≤
      (Measure.pi fun _ : Fin n ↦ μBool).real S_ge := by
    calc (Measure.pi fun _ : Fin n ↦ μBool).real {b | frac b < 1 / 2}
        ≤ (Measure.pi fun _ : Fin n ↦ μBool).real (flip ⁻¹' S_ge) := measureReal_mono hsub_flip
      _ = (Measure.pi fun _ : Fin n ↦ μBool).real S_ge := by
          rw [measureReal_def, ← Measure.map_apply hflip_meas hS_ge_meas, hflip_map]; rfl
  have htot : (Measure.pi fun _ : Fin n ↦ μBool).real S_ge +
      (Measure.pi fun _ : Fin n ↦ μBool).real {b | frac b < 1 / 2} = 1 := by
    rw [show {b : Fin n → Bool | frac b < 1 / 2} = S_geᶜ from Set.ext fun b ↦ by simp [S_ge],
      probReal_compl_eq_one_sub hS_ge_meas]; ring
  let f : (Fin n → RStar) → (Fin n → Bool) := fun z i ↦ g (z i)
  have hf : Measurable f := measurable_pi_iff.mpr fun i ↦ hg.comp (measurable_pi_apply i)
  have hf_map : (Measure.pi fun _ : Fin n ↦ M).map f = Measure.pi fun _ : Fin n ↦ μBool :=
    Measure.pi_map_pi (μ := fun _ ↦ M) (fun _ ↦ hg.aemeasurable)
  rw [show {z | (1 / 2 : ℝ) ≤ ((Finset.univ.filter fun i ↦ g (z i) = true).card : ℝ) / n} =
      f ⁻¹' S_ge from rfl,
    measureReal_def, ← Measure.map_apply hf hS_ge_meas, hf_map]
  change (1 / 2 : ℝ) ≤ (Measure.pi fun _ : Fin n ↦ μBool).real S_ge; linarith

lemma pi_prob_pHat_le_half_ge_half {n : ℕ} (hn : 1 ≤ n) (P : Measure ℝ)
    [IsProbabilityMeasure P] :
    (1 / 2 : ℝ) ≤ (Measure.pi fun _ : Fin n ↦ mHalf P).real
      {z : Fin n → RStar | pHat z ≤ 1 / 2} := by
  have : IsProbabilityMeasure (P.map RStar.ofReal) :=
    (Measure.isProbabilityMeasure_map_iff RStar.measurable_ofReal.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (mHalf P) :=
    realisableModel.isProbabilityMeasure (mHalf_mem_realisableModel P)
  let g : RStar → Bool := fun x ↦ !x.isReal
  have hg : Measurable g := (measurable_of_countable (!·)).comp RStar.measurable_isReal
  have hg_half : (mHalf P) (g ⁻¹' {true}) = ENNReal.ofReal (1 / 2) := by
    have hpre : g ⁻¹' {true} = {RStar.star} := by ext x; cases x <;> simp [g]
    have hmap0 : (P.map RStar.ofReal) {RStar.star} = 0 := by
      rw [Measure.map_apply RStar.measurable_ofReal RStar.measurableSet_singleton_star,
        show RStar.ofReal ⁻¹' {RStar.star} = ∅ from by ext x; simp, measure_empty]
    simp [mHalf, hpre, hmap0]
  have heq : {z : Fin n → RStar | pHat z ≤ 1 / 2} =
      {z | (1 / 2 : ℝ) ≤ ((Finset.univ.filter fun i ↦ g (z i) = true).card : ℝ) / n} := by
    ext z; have hn_pos : (0 : ℝ) < n := by positivity
    have hdisj : Disjoint (obsSet z) (Finset.univ.filter fun i ↦ g (z i) = true) := by
      rw [obsSet_def, Finset.disjoint_filter]; intro i _ h1 h2; simp [g, h1] at h2
    have hunion : obsSet z ∪ (Finset.univ.filter fun i ↦ g (z i) = true) = Finset.univ := by
      ext i; rw [Finset.mem_union, mem_obsSet, Finset.mem_filter]
      cases z i <;> simp [g]
    have hcard : ((obsSet z).card : ℝ) +
        ((Finset.univ.filter fun i ↦ g (z i) = true).card : ℝ) = n := by
      exact_mod_cast (by rw [← Finset.card_union_of_disjoint hdisj, hunion,
        Finset.card_univ, Fintype.card_fin] :
        (obsSet z).card + (Finset.univ.filter fun i ↦ g (z i) = true).card = n)
    have hsum : pHat z + ((Finset.univ.filter fun i ↦ g (z i) = true).card : ℝ) / n = 1 := by
      rw [pHat_def, ← add_div, hcard, div_self hn_pos.ne']
    simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith
  rw [heq]; exact pi_bool_map_ge_half hn hg hg_half

lemma measureReal_pi_le_iSup₂ {n : ℕ} {PSet : Set (Measure ℝ)}
    (hprob : ∀ P ∈ PSet, IsProbabilityMeasure P) {ε₁ ε₂ : ℝ} {S : Set (Fin n → RStar)}
    {P : Measure ℝ} (hP : P ∈ PSet) {M : Measure RStar} (hM : M ∈ realisableModel P ε₁ ε₂) :
    (Measure.pi fun _ : Fin n ↦ M).real S ≤
      ⨆ P' ∈ PSet, ⨆ M' ∈ realisableModel P' ε₁ ε₂, (Measure.pi fun _ : Fin n ↦ M').real S := by
  have hbdM : ∀ P' ∈ PSet, BddAbove (Set.range fun M' : Measure RStar ↦
      ⨆ (_ : M' ∈ realisableModel P' ε₁ ε₂), (Measure.pi fun _ : Fin n ↦ M').real S) :=
    fun P' hP' ↦ ⟨1, by
      rintro _ ⟨M', rfl⟩
      have := hprob P' hP'
      exact Real.iSup_le (fun hM' ↦ by
        have := realisableModel.isProbabilityMeasure hM'
        exact measureReal_le_one) zero_le_one⟩
  have hbdP : BddAbove (Set.range fun P' : Measure ℝ ↦
      ⨆ (_ : P' ∈ PSet), ⨆ M' ∈ realisableModel P' ε₁ ε₂,
        (Measure.pi fun _ : Fin n ↦ M').real S) := ⟨1, by
    rintro _ ⟨P', rfl⟩
    exact Real.iSup_le (fun hP' ↦ Real.iSup_le (fun M' ↦ Real.iSup_le
      (fun hM' ↦ by
        have := hprob P' hP'
        have := realisableModel.isProbabilityMeasure hM'
        exact measureReal_le_one) zero_le_one) zero_le_one) zero_le_one⟩
  have h1 : (Measure.pi fun _ : Fin n ↦ M).real S ≤
      ⨆ (_ : M ∈ realisableModel P ε₁ ε₂), (Measure.pi fun _ : Fin n ↦ M).real S :=
    le_ciSup (f := fun _ : M ∈ realisableModel P ε₁ ε₂ ↦ (Measure.pi fun _ : Fin n ↦ M).real S)
      (Set.Finite.bddAbove (Set.finite_range _)) hM
  have h3 : (⨆ M' ∈ realisableModel P ε₁ ε₂, (Measure.pi fun _ : Fin n ↦ M').real S) ≤
      ⨆ (_ : P ∈ PSet), ⨆ M' ∈ realisableModel P ε₁ ε₂,
        (Measure.pi fun _ : Fin n ↦ M').real S :=
    le_ciSup (f := fun _ : P ∈ PSet ↦
        ⨆ M' ∈ realisableModel P ε₁ ε₂, (Measure.pi fun _ : Fin n ↦ M').real S)
      (Set.Finite.bddAbove (Set.finite_range _)) hP
  exact ((h1.trans (le_ciSup (hbdM P hP) M)).trans h3).trans (le_ciSup hbdP P)

private lemma dirac_mem_ci_of_star_gt {n : ℕ} {α ε₁ ε₂ c : ℝ} {PSet : Set (Measure ℝ)}
    {I : Set (ℝ × ℝ)} {ci : ConfidenceInterval n} (hci : ci ∈ ciClassNonparam n α PSet I)
    (_hε : (ε₁, ε₂) ∈ epsFull) (hε_mem : (ε₁, ε₂) ∈ I) {a : ℝ} (ha : Measure.dirac a ∈ PSet)
    {M : Measure RStar} (hM : M ∈ realisableModel (Measure.dirac a) ε₁ ε₂)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hc : α < c) (hstar : ENNReal.ofReal c ≤ (Measure.pi fun _ : Fin n ↦ M) {fun _ ↦ RStar.star}) :
    a ∈ ci.set (fun _ ↦ RStar.star) := by
  let zStar : Fin n → RStar := fun _ ↦ RStar.star
  by_contra hnot
  have : IsProbabilityMeasure M := realisableModel.isProbabilityMeasure hM
  have hcov := (mem_ciClassNonparam_iff.mp hci) (Measure.dirac a) ha inferInstance
    ε₁ ε₂ hε_mem M hM
  rw [integral_dirac] at hcov
  have hstar_gt : ENNReal.ofReal α < (Measure.pi fun _ : Fin n ↦ M) {zStar} :=
    ((ENNReal.ofReal_lt_ofReal_iff (hα0.trans_lt hc)).mpr hc).trans_le hstar
  have hcov_c : ENNReal.ofReal (1 - α) ≤ (Measure.pi fun _ : Fin n ↦ M) ({zStar} : Set _)ᶜ :=
    hcov.trans (measure_mono fun z hz heq ↦ by rw [heq] at hz; exact hnot hz)
  have hlt := ENNReal.add_lt_add_of_le_of_lt ENNReal.ofReal_ne_top hcov_c hstar_gt
  have h1 : ENNReal.ofReal (1 - α) + ENNReal.ofReal α = 1 := by
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hα1) hα0, sub_add_cancel, ENNReal.ofReal_one]
  have h2 : (Measure.pi fun _ : Fin n ↦ M) ({zStar} : Set _)ᶜ +
      (Measure.pi fun _ : Fin n ↦ M) {zStar} = 1 := by
    rw [add_comm, measure_add_measure_compl (measurableSet_singleton zStar), measure_univ]
  rw [h1, h2] at hlt; exact hlt.false

lemma minimaxLengthATE_le_of_marginals {n : ℕ} {α q η R : ℝ}
    {PSet : Set (Measure (ℝ × ℝ))} {I : Set (ℝ × ℝ)} {ci₀ ci₁ : ConfidenceInterval n}
    (hα0 : 0 < α) (hR : 0 ≤ R) (hci : ciDiff ci₀ ci₁ ∈ ciClassATE n α PSet I)
    (hb0 : ∀ P ∈ PSet, IsProbabilityMeasure P → ∀ M ∈ causalRealisableModel P q η,
      (Measure.pi fun _ : Fin n ↦ M.map Prod.fst) {z₀ | ENNReal.ofReal R < ci₀.length z₀} ≤
        ENNReal.ofReal (α / 2))
    (hb1 : ∀ P ∈ PSet, IsProbabilityMeasure P → ∀ M ∈ causalRealisableModel P q η,
      (Measure.pi fun _ : Fin n ↦ M.map Prod.snd) {z₁ | ENNReal.ofReal R < ci₁.length z₁} ≤
        ENNReal.ofReal (α / 2)) :
    minimaxLengthATE n α PSet (ciClassATE n α PSet I) q η ≤ ENNReal.ofReal (2 * R) := by
  rw [minimaxLengthATE_def]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hr_pos : 0 < 2 * R + (ε : ℝ) := by positivity
  refine (iInf₂_le (2 * R + (ε : ℝ)) ⟨hr_pos, iInf₂_le_of_le (ciDiff ci₀ ci₁) hci ?_⟩).trans
    (by rw [ENNReal.ofReal_add (by positivity) (NNReal.coe_nonneg ε), ENNReal.ofReal_coe_nnreal])
  refine iSup₂_le fun P hP ↦ iSup_le fun hPprob ↦ iSup₂_le fun M hM ↦ ?_
  have : IsProbabilityMeasure M := causalRealisableModel.isProbabilityMeasure hM
  have : IsProbabilityMeasure (M.map Prod.fst) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (M.map Prod.snd) :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr inferInstance
  let p0 : (Fin n → RStar × RStar) → Fin n → RStar := fun z i ↦ (z i).1
  let p1 : (Fin n → RStar × RStar) → Fin n → RStar := fun z i ↦ (z i).2
  have hp0m : Measurable p0 :=
    measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i)
  have hp1m : Measurable p1 :=
    measurable_pi_iff.mpr fun i ↦ measurable_snd.comp (measurable_pi_apply i)
  let S0 : Set (Fin n → RStar) := {z₀ | ENNReal.ofReal R < ci₀.length z₀}
  let S1 : Set (Fin n → RStar) := {z₁ | ENNReal.ofReal R < ci₁.length z₁}
  have hsub : {z : Fin n → RStar × RStar | ENNReal.ofReal (2 * R + (ε : ℝ)) ≤
      (ciDiff ci₀ ci₁).length z} ⊆ p0 ⁻¹' S0 ∪ p1 ⁻¹' S1 := by
    intro z hz; by_contra hnot; simp only [Set.mem_union, Set.mem_preimage, not_or] at hnot
    have hsum : (ciDiff ci₀ ci₁).length z ≤ ENNReal.ofReal (2 * R) :=
      (ciDiff_length_le ci₀ ci₁ z).trans ((add_le_add (not_lt.mp hnot.1)
        (not_lt.mp hnot.2)).trans_eq (by rw [← ENNReal.ofReal_add hR hR, two_mul]))
    exact not_lt_of_ge (hz.trans hsum)
      ((ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr (by linarith [NNReal.coe_pos.mpr hε]))
  have hp0_eq : (Measure.pi fun _ : Fin n ↦ M) (p0 ⁻¹' S0) =
      (Measure.pi fun _ : Fin n ↦ M.map Prod.fst) S0 := by
    change (Measure.pi fun _ : Fin n ↦ M) ((ci₀.length ∘ p0) ⁻¹' Set.Ioi (ENNReal.ofReal R)) = _
    rw [← Measure.pi_map_pi (μ := fun _ ↦ M) (fun _ ↦ measurable_fst.aemeasurable)]
    change (Measure.pi fun _ ↦ M) (p0 ⁻¹' (ci₀.length ⁻¹' Set.Ioi (ENNReal.ofReal R))) =
      ((Measure.pi fun _ ↦ M).map p0) (ci₀.length ⁻¹' Set.Ioi (ENNReal.ofReal R))
    exact (Measure.map_apply hp0m (ci₀.measurable_length measurableSet_Ioi)).symm
  have hp1_eq : (Measure.pi fun _ : Fin n ↦ M) (p1 ⁻¹' S1) =
      (Measure.pi fun _ : Fin n ↦ M.map Prod.snd) S1 := by
    rw [← Measure.pi_map_pi (μ := fun _ ↦ M) (fun _ ↦ measurable_snd.aemeasurable)]
    change (Measure.pi fun _ ↦ M) (p1 ⁻¹' (ci₁.length ⁻¹' Set.Ioi (ENNReal.ofReal R))) =
      ((Measure.pi fun _ ↦ M).map p1) (ci₁.length ⁻¹' Set.Ioi (ENNReal.ofReal R))
    exact (Measure.map_apply hp1m (ci₁.measurable_length measurableSet_Ioi)).symm
  calc (Measure.pi fun _ : Fin n ↦ M)
        {z | ENNReal.ofReal (2 * R + (ε : ℝ)) ≤ (ciDiff ci₀ ci₁).length z}
      ≤ (Measure.pi fun _ : Fin n ↦ M) (p0 ⁻¹' S0) +
          (Measure.pi fun _ : Fin n ↦ M) (p1 ⁻¹' S1) :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (α / 2) + ENNReal.ofReal (α / 2) := by
        rw [hp0_eq, hp1_eq]
        exact add_le_add (hb0 P hP hPprob M hM) (hb1 P hP hPprob M hM)
    _ = ENNReal.ofReal α := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf

end Helpers

/-! ### Finding 1: Empty `argmin` in `eq:hat-t` (`main.tex:1088`) -/

section HatTArgminEmpty

/-- Counterexample to `eq:hat-t` (`main.tex:1088`): at `n = 8, α = 1/2`, with
`tStar := gaussianQInv (1/2 - √(log 8 / 16))` and `σ := (3/16) / tStar`, there is an open event
`U` of strictly positive probability under clean `ε = 0` Gaussian data on which the infimum length
over `t ≥ 0` is `0`, yet `{t ≥ 0 | (ciWarmup 8 σ (1/2) t).length z = 0} ⊆ Ioi tStar` has no
minimum element. -/
theorem erratum_hat_t_argmin_empty :
    let n : ℕ := 8
    let α : ℝ := 1 / 2
    let tStar : ℝ := gaussianQInv (1 / 2 - Real.sqrt (Real.log 8 / 16))
    let σ : ℝ := (3 / 16) / tStar
    let U : Set (Fin 8 → RStar) := Set.pi Set.univ fun j : Fin 8 ↦
      if j.1 < 4 then RStar.ofReal '' Set.Ioo 0 (1 / 4) else RStar.ofReal '' Set.Ioo (3 / 4) 1
    0 < tStar ∧ 0 < σ ∧ MeasurableSet U ∧
      0 < (Measure.pi fun _ : Fin 8 ↦ (normalDist 0 σ).map RStar.ofReal) U ∧
      ∀ z ∈ U,
        sInf {L : ℝ≥0∞ | ∃ t : ℝ, 0 ≤ t ∧ (ciWarmup n σ α t).length z = L} = 0 ∧
        ¬ ∃ t_min : ℝ, 0 ≤ t_min ∧ (ciWarmup n σ α t_min).length z = 0 ∧
          ∀ t : ℝ, 0 ≤ t → (ciWarmup n σ α t).length z = 0 → t_min ≤ t := by
  intro n α tStar σ U
  have hlog8_pos : 0 < Real.log 8 := Real.log_pos (by norm_num)
  have hsqrt_lt : Real.sqrt (Real.log 8 / 16) < 1 / 2 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by linarith [log_8_lt_4])
  let yStar : ℝ := 1 / 2 - Real.sqrt (Real.log 8 / 16)
  have hyStar_lt : yStar < 1 / 2 := by
    dsimp [yStar]; linarith [Real.sqrt_pos.mpr (by positivity : 0 < Real.log 8 / 16)]
  obtain ⟨htStar_nn, hqtStar⟩ := gaussianQ_gaussianQInv_eq (sub_pos.mpr hsqrt_lt) hyStar_lt.le
  have htStar_pos : 0 < tStar := lt_of_le_of_ne htStar_nn fun h0 ↦ by
    have hq_half : gaussianQ tStar = 1 / 2 := by rw [← h0, gaussianQ_zero]
    have hy_eq : yStar = 1 / 2 := by rw [← hq_half]; exact hqtStar.symm
    linarith [hyStar_lt]
  have hσ_pos : 0 < σ := div_pos (by norm_num) htStar_pos
  have hU_meas : MeasurableSet U := MeasurableSet.univ_pi fun j ↦ by
    split_ifs <;> exact RStar.measurableEmbedding_ofReal.measurableSet_image.mpr measurableSet_Ioo
  let μ₀ : Measure RStar := (normalDist 0 σ).map RStar.ofReal
  have : IsProbabilityMeasure (normalDist 0 σ) := by
    rw [normalDist_def]; exact ProbabilityTheory.instIsProbabilityMeasureGaussianReal _ _
  have : IsProbabilityMeasure μ₀ :=
    (Measure.isProbabilityMeasure_map_iff RStar.measurable_ofReal.aemeasurable).mpr inferInstance
  have hpos_Ioo : ∀ {a b : ℝ}, a < b → 0 < μ₀ (RStar.ofReal '' Set.Ioo a b) := fun {a b} hab ↦ by
    rw [Measure.map_apply RStar.measurable_ofReal
        (RStar.measurableEmbedding_ofReal.measurableSet_image.mpr measurableSet_Ioo),
      Set.preimage_image_eq _ RStar.ofReal_injective]
    let c := (3 * a + b) / 4; let d := (a + 3 * b) / 4
    have hcd : c < d := by dsimp [c, d]; linarith
    have hIoc_pos : 0 < (normalDist 0 σ).real (Set.Ioc c d) := by
      rw [show Set.Ioc c d = Set.Iic d \ Set.Iic c from by ext x; simp,
        measureReal_sdiff (Set.Iic_subset_Iic.mpr hcd.le) measurableSet_Iic,
        normalDist_real_Iic 0 hσ_pos d, normalDist_real_Iic 0 hσ_pos c]
      linarith [strictAnti_gaussianQ (div_lt_div_of_pos_right (sub_lt_sub_right hcd 0) hσ_pos)]
    rw [← ENNReal.ofReal_pos, ofReal_measureReal] at hIoc_pos
    exact lt_of_lt_of_le hIoc_pos (measure_mono fun x hx ↦
      ⟨by dsimp [c] at hx; linarith [hx.1], by dsimp [d] at hx; linarith [hx.2]⟩)
  have hU_pos : 0 < (Measure.pi fun _ : Fin 8 ↦ μ₀) U := by
    rw [Measure.pi_pi, pos_iff_ne_zero, Finset.prod_ne_zero_iff]
    intro j _; split_ifs <;> exact (hpos_Ioo (by norm_num)).ne'
  refine ⟨htStar_pos, hσ_pos, hU_meas, hU_pos, fun z hz ↦ ?_⟩
  have hcoords : ∀ j : Fin 8, (z j).isReal = true ∧
      (j.1 < 4 → (z j).toReal ∈ Set.Ioo (0 : ℝ) (1 / 4)) ∧
      (4 ≤ j.1 → (z j).toReal ∈ Set.Ioo (3 / 4 : ℝ) 1) := fun j ↦ by
    have hzi := hz j (Set.mem_univ _); dsimp only at hzi; split_ifs at hzi with hj
    · rcases hzi with ⟨x, hx, hzx⟩; rw [← hzx]; exact ⟨rfl, fun _ ↦ hx, fun h ↦ by omega⟩
    · rcases hzi with ⟨x, hx, hzx⟩; rw [← hzx]; exact ⟨rfl, fun h ↦ by omega, fun _ ↦ hx⟩
  have hpHat1 : pHat z = 1 := by
    rw [pHat_def, Finset.eq_univ_iff_forall.mpr fun j ↦ mem_obsSet.mpr (hcoords j).1,
      Finset.card_univ, Fintype.card_fin]; norm_num
  have hobs_ne : (obsSet z).Nonempty := ⟨0, mem_obsSet.mpr (hcoords 0).1⟩
  have hcdf_quarter : empCdf z (1 / 4) = 1 / 2 := by
    have hfilt : (Finset.univ.filter fun j : Fin 8 ↦ (z j).isReal = true ∧ (z j).toReal ≤ 1 / 4) =
        Finset.univ.filter fun j : Fin 8 ↦ j.1 < 4 := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, (hcoords j).1]
      by_cases hj : j.1 < 4
      · simpa [hj] using ((hcoords j).2.1 hj).2.le
      · have := ((hcoords j).2.2 (by omega)).1; simp [hj]; linarith
    rw [empCdf_def, hfilt,
      show (Finset.univ.filter fun j : Fin 8 ↦ j.1 < 4).card = 4 by decide]; norm_num
  have hsurv_34 : empSurv z (3 / 4) = 1 / 2 := by
    have hfilt : (Finset.univ.filter fun j : Fin 8 ↦ (z j).isReal = true ∧ 3 / 4 < (z j).toReal) =
        Finset.univ.filter fun j : Fin 8 ↦ 4 ≤ j.1 := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, (hcoords j).1]
      by_cases hj : 4 ≤ j.1
      · simpa [hj] using ((hcoords j).2.2 hj).1
      · have := ((hcoords j).2.1 (by omega)).2; simp [hj]; linarith
    rw [empSurv_def, hfilt,
      show (Finset.univ.filter fun j : Fin 8 ↦ 4 ≤ j.1).card = 4 by decide]; norm_num
  have hq_tStar : qWarmup n α tStar = 1 / 2 := by
    rw [qWarmup_def, show Real.sqrt (Real.log (4 / α) / (2 * (n : ℝ))) =
      Real.sqrt (Real.log 8 / 16) from by dsimp [α, n]; norm_num, hqtStar]
    ring
  have hlen_zero_of_btwn : ∀ t : ℝ, tStar < t → t < (4 / 3) * tStar →
      (ciWarmup n σ α t).length z = 0 := fun t ht1 ht2 ↦ by
    have hqt_pos := zero_lt_qWarmup n α t
    have hqt_lt : qWarmup n α t < 1 / 2 := by
      rw [← hq_tStar, qWarmup_def, qWarmup_def]; linarith [strictAnti_gaussianQ ht1]
    have hqm_le : QnMinus z (qWarmup n α t) ≤ ((1 / 4 : ℝ) : EReal) := by
      rw [QnMinus_le_coe_iff hqt_pos (1 / 4), hpHat1, hcdf_quarter]
      exact Or.inl ⟨by linarith, by linarith⟩
    have hqp_gt : ((3 / 4 : ℝ) : EReal) < QnPlus z (qWarmup n α t) := by
      rw [coe_lt_QnPlus_iff hqt_pos.le (3 / 4), hpHat1, hsurv_34]
      exact Or.inl ⟨by linarith, by linarith⟩
    have hσt_lt : σ * t < 1 / 4 := by
      have : σ * ((4 / 3) * tStar) = 1 / 4 := by dsimp [σ]; field_simp [htStar_pos.ne']; norm_num
      linarith [mul_lt_mul_of_pos_left ht2 hσ_pos]
    obtain ⟨_, hqp_p⟩ := Qn_eq_coe_toReal_of_nonempty hobs_ne hqt_pos
    have hupper_lt : (ciWarmup n σ α t).upper z < (ciWarmup n σ α t).lower z := by
      rw [ciWarmup_upper, ciWarmup_lower, hqp_p]; rw [hqp_p, EReal.coe_lt_coe_iff] at hqp_gt
      calc QnMinus z (qWarmup n α t) + ((σ * t : ℝ) : EReal)
          ≤ ((1 / 4 + σ * t : ℝ) : EReal) := by
            rw [EReal.coe_add]; exact add_le_add hqm_le le_rfl
        _ < ((3 / 4 - σ * t : ℝ) : EReal) := EReal.coe_lt_coe_iff.mpr (by linarith)
        _ < _ := by rw [← EReal.coe_sub, EReal.coe_lt_coe_iff]; linarith
    rw [ConfidenceInterval.length_def, intervalLength_of_gt hupper_lt]
  have hlen_pos_of_le : ∀ t : ℝ, 0 ≤ t → t ≤ tStar →
      0 < (ciWarmup n σ α t).length z := fun t ht0 ht_le ↦ by
    have hqt_pos := zero_lt_qWarmup n α t
    have hqt_ge : 1 / 2 ≤ qWarmup n α t := by
      rw [← hq_tStar, qWarmup_def, qWarmup_def]; linarith [antitone_gaussianQ ht_le]
    obtain ⟨hqm_r, hqp_r⟩ := Qn_eq_coe_toReal_of_nonempty hobs_ne hqt_pos
    have hqp_le_qm : (QnPlus z (qWarmup n α t)).toReal ≤ (QnMinus z (qWarmup n α t)).toReal := by
      rw [← EReal.coe_le_coe_iff, ← hqp_r, ← hqm_r]; exact QnPlus_le_QnMinus hqt_pos hqt_ge
    rw [ConfidenceInterval.length_def, ciWarmup_lower, ciWarmup_upper, hqp_r, hqm_r,
      ← EReal.coe_sub, ← EReal.coe_add, intervalLength_coe_coe,
      show (QnMinus z (qWarmup n α t)).toReal + σ * t -
          ((QnPlus z (qWarmup n α t)).toReal - σ * t) =
        (QnMinus z (qWarmup n α t)).toReal - (QnPlus z (qWarmup n α t)).toReal +
          2 * σ * t by ring,
      ENNReal.ofReal_pos]
    rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · have hsq_eq : Real.sqrt (Real.log (4 / α) / (2 * (n : ℝ))) =
          Real.sqrt (Real.log 8 / 16) := by dsimp [α, n]; norm_num
      have hqt0_gt : 1 / 2 < qWarmup n α 0 := by
        rw [qWarmup_def, gaussianQ_zero, hsq_eq]
        linarith [Real.sqrt_pos.mpr (by positivity : 0 < Real.log 8 / 16)]
      have hqt0_lt1 : qWarmup n α 0 < 1 := by rw [qWarmup_def, gaussianQ_zero, hsq_eq]; linarith
      have hnot_qm : ¬ QnMinus z (qWarmup n α 0) ≤ ((3 / 4 : ℝ) : EReal) := by
        rw [QnMinus_le_coe_iff hqt_pos (3 / 4), hpHat1,
          show empCdf z (3 / 4) = 1 / 2 by
            linarith [empCdf_add_empSurv z (3 / 4), hpHat1, hsurv_34]]
        rintro (⟨_, h1⟩ | ⟨h2, _⟩) <;> linarith
      have hnot_qp : ¬ ((1 / 4 : ℝ) : EReal) < QnPlus z (qWarmup n α 0) := by
        rw [coe_lt_QnPlus_iff hqt_pos.le (1 / 4), hpHat1,
          show empSurv z (1 / 4) = 1 / 2 by
            linarith [empCdf_add_empSurv z (1 / 4), hpHat1, hcdf_quarter]]
        rintro (⟨_, h1⟩ | ⟨h2, _⟩) <;> linarith
      have h34_lt : 3 / 4 < (QnMinus z (qWarmup n α 0)).toReal := by
        rw [← EReal.coe_lt_coe_iff, ← hqm_r]; exact not_le.mp hnot_qm
      have h14_ge : (QnPlus z (qWarmup n α 0)).toReal ≤ 1 / 4 := by
        rw [← EReal.coe_le_coe_iff, ← hqp_r]; exact not_lt.mp hnot_qp
      linarith
    · nlinarith [mul_pos hσ_pos ht_pos]
  have htMid_zero := hlen_zero_of_btwn ((7 / 6) * tStar) (by linarith) (by linarith)
  refine ⟨le_antisymm (csInf_le (OrderBot.bddBelow _) ⟨(7 / 6) * tStar, by positivity, htMid_zero⟩)
    bot_le, ?_⟩
  rintro ⟨t_min, ht_min_nn, ht_min_zero, hle_all⟩
  have ht_min_gt : tStar < t_min := by
    by_contra hle; exact (hlen_pos_of_le t_min ht_min_nn (not_lt.mp hle)).ne' ht_min_zero
  let t' := (tStar + min t_min ((4 / 3) * tStar)) / 2
  have ht'_gt : tStar < t' := by
    dsimp [t']; linarith [lt_min ht_min_gt (by linarith : tStar < (4 / 3) * tStar)]
  exact (hle_all t' (htStar_pos.le.trans ht'_gt.le) (hlen_zero_of_btwn t' ht'_gt
    (by dsimp [t']; linarith [min_le_right t_min ((4 / 3) * tStar)]))).not_gt
    (by dsimp [t']; linarith [min_le_left t_min ((4 / 3) * tStar)])

end HatTArgminEmpty

/-! ### Finding 2: Boundary Breakdown of `prop:all-unknown-lb` at `σ = σ_max` -/

section AllUnknownBoundary

/-- Extreme-value confidence interval `[Zmax - σ_max * Q⁻¹(α/(2n)), Zmin + σ_max * Q⁻¹(α/(2n))]`,
falling back to `(⊥, ⊤)` when all observations are `⋆`. -/
def ciExt (n : ℕ) (σ_max α : ℝ) : ConfidenceInterval n where
  lower z :=
    if 0 < pHat z then Zmax z - ((σ_max * gaussianQInv (α / (2 * n)) : ℝ) : EReal) else ⊥
  upper z :=
    if 0 < pHat z then Zmin z + ((σ_max * gaussianQInv (α / (2 * n)) : ℝ) : EReal) else ⊤
  measurable_lower := Measurable.ite (measurable_pHat measurableSet_Ioi)
    (measurable_Zmax.sub measurable_const) measurable_const
  measurable_upper := Measurable.ite (measurable_pHat measurableSet_Ioi)
    (measurable_Zmin.add measurable_const) measurable_const

lemma ciExt_lower_def (n : ℕ) (σ_max α : ℝ) (z : Fin n → RStar) :
    (ciExt n σ_max α).lower z = if 0 < pHat z
      then Zmax z - ((σ_max * gaussianQInv (α / (2 * n)) : ℝ) : EReal) else ⊥ := by
  unfold ciExt; rfl

lemma ciExt_upper_def (n : ℕ) (σ_max α : ℝ) (z : Fin n → RStar) :
    (ciExt n σ_max α).upper z = if 0 < pHat z
      then Zmin z + ((σ_max * gaussianQInv (α / (2 * n)) : ℝ) : EReal) else ⊤ := by
  unfold ciExt; rfl

private lemma pHat_pos_iff_obsSet_nonempty {n : ℕ} (z : Fin n → RStar) :
    0 < pHat z ↔ (obsSet z).Nonempty := by
  rw [pHat_def]; constructor
  · intro h; by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp; simp [hemp] at h
  · rintro ⟨i, hi⟩; exact div_pos (Nat.cast_pos.mpr (Finset.Nonempty.card_pos ⟨i, hi⟩))
      (Nat.cast_pos.mpr (Fin.pos i))

/-- Universal `(1 - α)` coverage of `ciExt n σ_max α` over `σ ∈ (0, σ_max]` and `epsFull`. -/
lemma ciExt_mem_ciClassGaussian {n : ℕ} (hn : 1 ≤ n) {σ_max α : ℝ} (_hσmax : 0 < σ_max)
    (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ciExt n σ_max α ∈ ciClassGaussian n α (Set.Ioc 0 σ_max) epsFull := by
  rw [mem_ciClassGaussian_iff]; intro θ σ hσ ε₁ ε₂ _hε M hM
  have : IsProbabilityMeasure M := realisableModel.isProbabilityMeasure hM
  let μ : Measure (Fin n → RStar) := Measure.pi fun _ : Fin n ↦ M
  let u : ℝ := gaussianQInv (α / (2 * n))
  have hqn_le : α / (2 * (n : ℝ)) ≤ 1 / 2 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [div_le_div_iff₀ (by positivity) two_pos]; nlinarith
  obtain ⟨hu_nn, hqu⟩ := gaussianQ_gaussianQInv_eq (by positivity) hqn_le
  let B₁ := ⋃ i : Fin n, (Function.eval i) ⁻¹' (RStar.ofReal '' Set.Ioi (θ + σ_max * u))
  let B₂ := ⋃ i : Fin n, (Function.eval i) ⁻¹' (RStar.ofReal '' Set.Iio (θ - σ_max * u))
  have hsub : {z : Fin n → RStar | θ ∈ (ciExt n σ_max α).set z}ᶜ ⊆ B₁ ∪ B₂ := by
    intro z hz; change ¬ θ ∈ (ciExt n σ_max α).set z at hz
    rw [ConfidenceInterval.mem_set_iff, ciExt_lower_def, ciExt_upper_def] at hz
    by_cases hpos : 0 < pHat z
    · simp only [hpos, ↓reduceIte, not_and_or, not_le] at hz
      have hobs := (pHat_pos_iff_obsSet_nonempty z).mp hpos
      rcases hz with hlo | hhi
      · refine Or.inl ?_
        have hlt_zmax : ((θ + σ_max * u : ℝ) : EReal) < Zmax z := by
          simp only [Zmax_def, hobs, ↓reduceDIte] at hlo ⊢
          rw [← EReal.coe_sub, EReal.coe_lt_coe_iff] at hlo; rw [EReal.coe_lt_coe_iff]; linarith
        have hnot : ¬ ∀ i ∈ obsSet z, (z i).toReal ≤ θ + σ_max * u := fun hle ↦
          not_le_of_gt hlt_zmax ((Zmax_le_coe_iff z _).mpr ⟨hobs, hle⟩)
        push Not at hnot; obtain ⟨i, hi, hix⟩ := hnot; refine Set.mem_iUnion.mpr ⟨i, ?_⟩
        cases hzi : z i with
        | star => rw [mem_obsSet, hzi] at hi; simp at hi
        | ofReal x => rw [hzi, RStar.toReal_ofReal] at hix; exact ⟨x, hix, hzi.symm⟩
      · refine Or.inr ?_
        have hlt_zmin : Zmin z < ((θ - σ_max * u : ℝ) : EReal) := by
          simp only [Zmin_def, hobs, ↓reduceDIte] at hhi ⊢
          rw [← EReal.coe_add, EReal.coe_lt_coe_iff] at hhi; rw [EReal.coe_lt_coe_iff]; linarith
        have hnot : ¬ ∀ i ∈ obsSet z, θ - σ_max * u ≤ (z i).toReal := fun hge ↦
          not_le_of_gt hlt_zmin ((coe_le_Zmin_iff z _).mpr ⟨hobs, hge⟩)
        push Not at hnot; obtain ⟨i, hi, hix⟩ := hnot; refine Set.mem_iUnion.mpr ⟨i, ?_⟩
        cases hzi : z i with
        | star => rw [mem_obsSet, hzi] at hi; simp at hi
        | ofReal x => rw [hzi, RStar.toReal_ofReal] at hix; exact ⟨x, hix, hzi.symm⟩
    · simp only [hpos, ↓reduceIte, bot_le, le_top, and_self, not_true_eq_false] at hz
  have hm_bounds :=
    (mem_realisableModel_iff_measure (normalDist θ σ) hM.1 hM.2.1 hM.2.2.1).mp hM |>.2
  have hqu_scale : gaussianQ ((σ_max * u) / σ) ≤ α / (2 * n) := by
    rw [← hqu]; exact antitone_gaussianQ
      ((le_div_iff₀ hσ.1).mpr ((mul_le_mul_of_nonneg_left hσ.2 hu_nn).trans_eq (mul_comm _ _)))
  have hunion_bound : ∀ {S : Set ℝ}, MeasurableSet S →
      normalDist θ σ S ≤ ENNReal.ofReal (α / (2 * n)) →
      μ (⋃ i : Fin n, (Function.eval i) ⁻¹' (RStar.ofReal '' S)) ≤ ENNReal.ofReal (α / 2) := by
    intro S hS hprobS; refine (measure_iUnion_le _).trans ?_; rw [tsum_fintype]
    have hterm : ∀ i : Fin n,
        μ ((Function.eval i) ⁻¹' (RStar.ofReal '' S)) ≤ ENNReal.ofReal (α / (2 * n)) := fun i ↦ by
      rw [← Measure.map_apply (measurable_pi_apply i)
          (RStar.measurableEmbedding_ofReal.measurableSet_image.mpr hS),
        (measurePreserving_eval (fun _ : Fin n ↦ M) i).map_eq]
      exact ((hm_bounds S hS).2.trans (mul_le_of_le_one_left zero_le
        (ENNReal.ofReal_le_one.mpr (by linarith [hM.1])))).trans hprobS
    calc ∑ i : Fin n, μ ((Function.eval i) ⁻¹' (RStar.ofReal '' S))
        ≤ ∑ _i : Fin n, ENNReal.ofReal (α / (2 * n)) := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = ENNReal.ofReal (α / 2) := by
          have hn_pos : (0 : ℝ) < n := by positivity
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul hn_pos.le]
          congr 1; field_simp [hn_pos.ne']
  have hB1 : μ B₁ ≤ ENNReal.ofReal (α / 2) := hunion_bound measurableSet_Ioi (by
    rw [← ofReal_measureReal, normalDist_real_Ioi θ hσ.1, add_sub_cancel_left]
    exact ENNReal.ofReal_le_ofReal hqu_scale)
  have hB2 : μ B₂ ≤ ENNReal.ofReal (α / 2) := hunion_bound measurableSet_Iio (by
    rw [← ofReal_measureReal, normalDist_real_Iio θ hσ.1, sub_sub_cancel]
    exact ENNReal.ofReal_le_ofReal hqu_scale)
  have hbad : μ {z | θ ∈ (ciExt n σ_max α).set z}ᶜ ≤ ENNReal.ofReal α :=
    (measure_mono hsub).trans ((measure_union_le B₁ B₂).trans ((add_le_add hB1 hB2).trans_eq (by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring)))
  exact prob_ge_one_sub_of_compl_le ((ciExt n σ_max α).measurableSet_mem θ) hα0.le hα1 hbad

/-- Convergence to `0` of the Gaussian minimax quantile length at the upper boundary `σ = σ_max`
(`prop:all-unknown-lb`, `main.tex:1793–1833`, and `thm:gaussian-minimax-rates`(d),
`main.tex:416`). -/
theorem erratum_all_unknown_lb_boundary_tendsto {σ_max α : ℝ} (hσmax : 0 < σ_max)
    (hα0 : 0 < α) (hα1 : α ≤ 1 / 2) :
    Tendsto
      (fun n : ℕ ↦
        minimaxLengthGaussian n α (ciClassGaussian n α (Set.Ioc 0 σ_max) (epsPrimeSet n))
          σ_max (1 / 2) 0)
      atTop (𝓝 0) := by
  rw [ENNReal.tendsto_atTop_zero]; intro ε hε
  by_cases hε_top : ε = ⊤
  · subst hε_top; exact ⟨1, fun _ _ ↦ le_top⟩
  · have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top
    let δ : ℝ := ε.toReal / (2 * σ_max)
    have hδ_pos : 0 < δ := div_pos hε_pos (by positivity)
    let K : ℝ := max δ (2 * Real.log (4 * Real.sqrt 2 * Real.log (4 / α) / α) / δ)
    have hN1 : ∀ᶠ n : ℕ in atTop, α / (2 * (n : ℝ)) < gaussianQ K :=
      (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two)).eventually
        (Iio_mem_nhds (gaussianQ_pos K))
    have hN2 : ∀ᶠ n : ℕ in atTop, (1 / 2 : ℝ) ^ n ≤ α / 2 :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).eventually
        (Iic_mem_nhds (by linarith))
    obtain ⟨N, hN⟩ := ((eventually_ge_atTop 1).and (hN1.and hN2)).exists_forall_of_atTop
    refine ⟨N, fun n hn ↦ ?_⟩
    rcases hN n hn with ⟨hn1, hαn_lt, hpow_le⟩
    have hn_pos : (0 : ℝ) < n := by positivity
    have hqn_le : α / (2 * (n : ℝ)) ≤ 1 / 2 := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      rw [div_le_div_iff₀ (by positivity) two_pos]; nlinarith
    let u := gaussianQInv (α / (2 * n))
    obtain ⟨_, hqu⟩ := gaussianQ_gaussianQInv_eq (by positivity) hqn_le
    have hKu : K < u := by
      by_contra hle; have hq := antitone_gaussianQ (not_lt.mp hle); rw [hqu] at hq; linarith
    have hδ_le_u : δ ≤ u := (le_max_left _ _).trans hKu.le
    have hlog_pos : 0 < Real.log (4 / α) := Real.log_pos (by rw [one_lt_div hα0]; linarith)
    have hexp_ge : 4 * Real.sqrt 2 * Real.log (4 / α) / α ≤ Real.exp (u * δ / 2) := by
      have h1 : (2 * Real.log (4 * Real.sqrt 2 * Real.log (4 / α) / α) / δ) * δ / 2 =
          Real.log (4 * Real.sqrt 2 * Real.log (4 / α) / α) := by field_simp [hδ_pos.ne']
      calc 4 * Real.sqrt 2 * Real.log (4 / α) / α
          = Real.exp (Real.log (4 * Real.sqrt 2 * Real.log (4 / α) / α)) :=
            (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp (u * δ / 2) := Real.exp_le_exp.mpr (by
            have hK2 := (le_max_right δ _).trans hKu.le
            nlinarith [mul_le_mul_of_nonneg_right hK2 hδ_pos.le])
    have hq_sub_ge : Real.log (4 / α) / n ≤ (1 - 1 / 2 - 0) * gaussianQ (u - δ) := by
      have hmul : (1 / Real.sqrt 2) * Real.exp (u * δ / 2) * gaussianQ u ≤ gaussianQ (u - δ) :=
        (le_div_iff₀ (gaussianQ_pos u)).mp (gaussian_cdf_ratio_b hδ_pos.le hδ_le_u)
      rw [hqu] at hmul
      have h2 := (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hexp_ge (by positivity))
        (by positivity : 0 ≤ α / (2 * (n : ℝ)))).trans hmul
      have h3 :
          1 / Real.sqrt 2 * (4 * Real.sqrt 2 * Real.log (4 / α) / α) * (α / (2 * (n : ℝ))) =
          2 * Real.log (4 / α) / n := by
        have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
        field_simp [hs2, hα0.ne', hn_pos.ne']; ring
      have h2' : 2 * Real.log (4 / α) / n ≤ gaussianQ (u - δ) := h3 ▸ h2
      have hlog_div_pos : 0 < Real.log (4 / α) / (n : ℝ) := div_pos hlog_pos hn_pos
      calc Real.log (4 / α) / (n : ℝ) = (1 / 2 : ℝ) * (2 * Real.log (4 / α) / n) := by ring
        _ ≤ (1 - 1 / 2 - 0) * gaussianQ (u - δ) := by linarith [h2']
    have hci_mem : ciExt n σ_max α ∈ ciClassGaussian n α (Set.Ioc 0 σ_max) (epsPrimeSet n) :=
      fun θ σ hσ ε₁ ε₂ hε' M hM ↦ ciExt_mem_ciClassGaussian hn1 hσmax hα0 (hα1.trans (by norm_num))
        θ σ hσ ε₁ ε₂ (epsPrimeSet_subset_epsFull hε') M hM
    refine (minimaxLengthGaussian_le_of_ci (R := 2 * σ_max * δ) hα0.le (hα1.trans (by norm_num))
      (by positivity) hci_mem ?_).trans ?_
    · intro θ M hM
      have : IsProbabilityMeasure M := realisableModel.isProbabilityMeasure hM
      let μ := Measure.pi fun _ : Fin n ↦ M
      let G : Set (Fin n → RStar) :=
        {z | (ciExt n σ_max α).length z ≤ ENNReal.ofReal (2 * σ_max * δ)}
      let B_empty := {z : Fin n → RStar | ¬ (obsSet z).Nonempty}
      let B_max := {z : Fin n → RStar | Zmax z ≤ ((θ + σ_max * (u - δ) : ℝ) : EReal)}
      let B_min := {z : Fin n → RStar | ((θ - σ_max * (u - δ) : ℝ) : EReal) ≤ Zmin z}
      have hsub_len : Gᶜ ⊆ B_empty ∪ (B_max ∪ B_min) := by
        intro z hz; change ¬ (ciExt n σ_max α).length z ≤ ENNReal.ofReal (2 * σ_max * δ) at hz
        by_contra hnot; simp only [Set.mem_union, not_or] at hnot
        rcases hnot with ⟨hobs_d, hzmax_d, hzmin_d⟩
        have hobs : (obsSet z).Nonempty := not_not.mp hobs_d
        have hpos := (pHat_pos_iff_obsSet_nonempty z).mpr hobs
        have hzmax_lt : ((θ + σ_max * (u - δ) : ℝ) : EReal) < Zmax z := not_le.mp hzmax_d
        have hzmin_lt : Zmin z < ((θ - σ_max * (u - δ) : ℝ) : EReal) := not_le.mp hzmin_d
        simp only [Zmax_def, Zmin_def, hobs, ↓reduceDIte,
          EReal.coe_lt_coe_iff] at hzmax_lt hzmin_lt
        apply hz
        rw [ConfidenceInterval.length_def, ciExt_lower_def, ciExt_upper_def]
        simp only [hpos, ↓reduceIte, Zmax_def, Zmin_def, hobs, ↓reduceDIte, ← EReal.coe_sub,
          ← EReal.coe_add, intervalLength_coe_coe]
        exact ENNReal.ofReal_le_ofReal (by nlinarith)
      have hM_star : M {RStar.star} = ENNReal.ofReal (1 / 2) := by
        have hm := (mem_realisableModel_iff_measure (normalDist θ σ_max)
          (by norm_num) le_rfl (by norm_num)).mp hM |>.2 Set.univ MeasurableSet.univ
        simp only [measure_univ, mul_one, sub_zero] at hm
        have hadd := measure_add_measure_compl (μ := M) RStar.measurableSet_singleton_star
        rw [measure_univ, show ({RStar.star} : Set RStar)ᶜ = RStar.ofReal '' Set.univ by
          ext z; cases z <;> simp, le_antisymm hm.2 hm.1] at hadd
        have hhalf : ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 - 1 / 2) = 1 := by
          rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
        have hadd' : ENNReal.ofReal (1 - 1 / 2) + M {RStar.star} =
            ENNReal.ofReal (1 - 1 / 2) + ENNReal.ofReal (1 / 2) := by
          rw [add_comm, hadd, ← hhalf, add_comm]
        exact (ENNReal.add_right_inj ENNReal.ofReal_ne_top).mp hadd'
      have hB_empty : μ B_empty ≤ ENNReal.ofReal (α / 2) := by
        have heq : B_empty = Set.pi Set.univ fun _ : Fin n ↦ ({RStar.star} : Set RStar) := by
          ext z; simp only [B_empty, Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_singleton_iff]
          exact ⟨fun hemp i ↦ by cases hzi : z i with
              | star => rfl
              | ofReal _ => exact (hemp ⟨i, mem_obsSet.mpr (by rw [hzi]; rfl)⟩).elim,
            fun hstar ⟨i, hi⟩ ↦ by rw [mem_obsSet, hstar i] at hi; simp at hi⟩
        rw [heq, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hM_star,
          ← ENNReal.ofReal_pow (by norm_num)]
        exact ENNReal.ofReal_le_ofReal hpow_le
      have hexp : Real.exp (-Real.log (4 / α)) = α / 4 := by
        rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
      have hB_max : μ B_max ≤ ENNReal.ofReal (α / 4) := by
        have hq_prob : ENNReal.ofReal (gaussianQ (u - δ)) ≤
            normalDist θ σ_max (Set.Ioi (θ + σ_max * (u - δ))) := by
          rw [← ofReal_measureReal, normalDist_real_Ioi θ hσmax, add_sub_cancel_left,
            mul_div_cancel_left₀ _ hσmax.ne']
        exact hexp ▸ realisableModel_Zmax_le_of_prob hn1 hM hq_prob (gaussianQ_nonneg _) hq_sub_ge
      have hB_min : μ B_min ≤ ENNReal.ofReal (α / 4) := by
        have hq_prob : ENNReal.ofReal (gaussianQ (u - δ)) ≤
            normalDist θ σ_max (Set.Iio (θ - σ_max * (u - δ))) := by
          rw [← ofReal_measureReal, normalDist_real_Iio θ hσmax, sub_sub_cancel,
            mul_div_cancel_left₀ _ hσmax.ne']
        exact hexp ▸ realisableModel_Zmin_ge_of_prob hn1 hM hq_prob (gaussianQ_nonneg _) hq_sub_ge
      have hbad : μ Gᶜ ≤ ENNReal.ofReal α :=
        (measure_mono hsub_len).trans ((measure_union_le _ _).trans
          ((add_le_add hB_empty ((measure_union_le _ _).trans (add_le_add hB_max hB_min))).trans_eq
            (by rw [← ENNReal.ofReal_add (by positivity) (by positivity),
                  ← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring)))
      exact prob_ge_one_sub_of_compl_le ((ciExt n σ_max α).measurable_length measurableSet_Iic)
        hα0.le (hα1.trans (by norm_num)) hbad
    · rw [show 2 * σ_max * δ = ε.toReal by dsimp [δ]; field_simp [hσmax.ne'],
        ENNReal.ofReal_toReal hε_top]

/-- Direct refutation of `prop:all-unknown-lb` (`main.tex:1793–1833`) and
`thm:gaussian-minimax-rates`(d) (`main.tex:416`) at the upper boundary `σ = σ_max`: for every
`c > 0`, the claimed lower bound fails for all sufficiently large `n`. -/
theorem erratum_all_unknown_lb_boundary {σ_max α : ℝ} (hσmax : 0 < σ_max) (hα0 : 0 < α)
    (hα1 : α ≤ 1 / 2) :
    ∀ c : ℝ, 0 < c → ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      (1 / 2, (0 : ℝ)) ∈ epsPrimeSet n ∧
      minimaxLengthGaussian n α (ciClassGaussian n α (Set.Ioc 0 σ_max) (epsPrimeSet n))
        σ_max (1 / 2) 0 <
        ENNReal.ofReal (c * σ_max *
          max (1 / Real.sqrt n + (1 / 2 : ℝ) + 0)
            (Real.sqrt (Real.log (1 / (1 - (1 / 2 : ℝ) - 0))) - 1)) := by
  intro c hc
  have hten := erratum_all_unknown_lb_boundary_tendsto hσmax hα0 hα1
  obtain ⟨N, hN⟩ := ((eventually_ge_atTop 1).and (hten.eventually
    (Iio_mem_nhds (ENNReal.ofReal_pos.mpr
      (by positivity : 0 < c * σ_max * (1 / 2)))))).exists_forall_of_atTop
  refine ⟨N, (hN N le_rfl).1, fun n hn ↦ ?_⟩
  rcases hN n hn with ⟨hn1, hlt⟩
  refine ⟨?_, ?_⟩
  · rw [mem_epsPrimeSet_iff]
    have hn1R : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    refine ⟨by norm_num, le_rfl, ?_⟩; rw [add_zero, le_sub_iff_add_le]
    linarith [div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) (by positivity)
      (by linarith : (2 : ℝ) ≤ 2 * (n : ℝ))]
  · refine hlt.trans_le (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity)))
    exact le_trans (by linarith [show 0 ≤ 1 / Real.sqrt (n : ℝ) by positivity]) (le_max_left _ _)

end AllUnknownBoundary

/-! ### Finding 3: Inverted Contamination Condition in `thm:nonparametric-minimax-rates` -/

section NonparamEpsCondition

private lemma minimaxLengthNonparam_eq_top_of_dirac {n : ℕ} (_hn : 1 ≤ n) {α ε₁ ε₂ : ℝ}
    (hα0 : 0 < α) (hε : (ε₁, ε₂) ∈ epsFull) (hpow : α < (ε₁ + ε₂) ^ n)
    {PSet : Set (Measure ℝ)} (hdirac : ∀ r : ℝ, Measure.dirac r ∈ PSet) :
    minimaxLengthNonparam n α PSet (ciClassNonparam n α PSet epsFull) ε₁ ε₂ = ⊤ := by
  have hε1 := (mem_epsFull_iff.mp hε).1; have hε2 := (mem_epsFull_iff.mp hε).2.1
  have hε12 := (mem_epsFull_iff.mp hε).2.2
  have hpow_pos : 0 < (ε₁ + ε₂) ^ n := hα0.trans hpow
  have hα1 : α ≤ 1 := by
    have hpow1 : (ε₁ + ε₂) ^ n ≤ 1 :=
      (pow_le_pow_left₀ (add_nonneg hε1 hε2) hε12 n).trans (one_pow n).le
    linarith
  rw [minimaxLengthNonparam_def, eq_top_iff, le_iInf_iff]; rintro r
  rw [le_iInf_iff]; rintro ⟨_, hinf⟩; exfalso
  let zStar : Fin n → RStar := fun _ ↦ RStar.star
  let Mf : ℝ → Measure RStar := fun r' ↦
    ENNReal.ofReal (1 - ε₁ - ε₂) • Measure.dirac (RStar.ofReal r') +
      ENNReal.ofReal (ε₁ + ε₂) • Measure.dirac RStar.star
  have hM_star : ∀ r' : ℝ, Mf r' ∈ realisableModel (Measure.dirac r') ε₁ ε₂ := fun r' ↦ by
    refine ⟨hε1, hε2, hε12, Measure.dirac RStar.star, dirac_star_mem_mnar (Measure.dirac r'), ?_⟩
    dsimp [Mf]; rw [Measure.map_dirac' RStar.measurable_ofReal r', add_assoc, ← add_smul,
      ← ENNReal.ofReal_add hε1 hε2]
  have hpi_star : ∀ r' : ℝ, ENNReal.ofReal ((ε₁ + ε₂) ^ n) ≤
      (Measure.pi fun _ : Fin n ↦ Mf r') {zStar} := fun r' ↦ by
    have : IsProbabilityMeasure (Mf r') := realisableModel.isProbabilityMeasure (hM_star r')
    have hset : ({zStar} : Set (Fin n → RStar)) =
        Set.pi Set.univ fun _ : Fin n ↦ ({RStar.star} : Set RStar) := by
      ext z; simp only [Set.mem_singleton_iff, Set.mem_univ_pi, funext_iff, zStar]
    have hMs : ENNReal.ofReal (ε₁ + ε₂) ≤ Mf r' {RStar.star} := by
      dsimp [Mf]
      simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ RStar.measurableSet_singleton_star,
        Set.indicator_of_mem (Set.mem_singleton _), Pi.one_apply, mul_one]
      exact le_add_self
    rw [hset, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ENNReal.ofReal_pow (add_nonneg hε1 hε2)]
    exact pow_le_pow_left' hMs n
  have hge_all : ENNReal.ofReal ((ε₁ + ε₂) ^ n) ≤
      ⨅ ci ∈ ciClassNonparam n α PSet epsFull, ⨆ P ∈ PSet, ⨆ (_ : IsProbabilityMeasure P),
        ⨆ M ∈ realisableModel P ε₁ ε₂,
          (Measure.pi fun _ : Fin n ↦ M) {z | ENNReal.ofReal r ≤ ci.length z} := by
    refine le_iInf₂ fun ci hci ↦ ?_
    have hci_star : ∀ r' : ℝ, r' ∈ ci.set zStar := fun r' ↦
      dirac_mem_ci_of_star_gt hci hε hε (hdirac r') (hM_star r') hα0.le hα1 hpow (hpi_star r')
    have huniv : ci.set zStar = Set.univ := Set.eq_univ_iff_forall.mpr hci_star
    have htop : ci.length zStar = ⊤ := by
      rw [ConfidenceInterval.length_def, intervalLength_def, ← ConfidenceInterval.set_def, huniv,
        eq_top_iff]
      refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_; lift c to ℝ≥0 using hc.ne_top
      calc (c : ℝ≥0∞) = edist (c : ℝ) 0 := by simp [edist_dist]
        _ ≤ Metric.ediam (Set.univ : Set ℝ) := Metric.edist_le_ediam_of_mem trivial trivial
    have hM₀ := hM_star 0
    have : IsProbabilityMeasure (Mf 0) := realisableModel.isProbabilityMeasure hM₀
    exact (hpi_star 0).trans ((measure_mono fun z hz ↦ by
        change z = zStar at hz; rw [hz]; change ENNReal.ofReal r ≤ ci.length zStar; rw [htop]
        exact le_top).trans
      (le_iSup_of_le (Measure.dirac 0) (le_iSup_of_le (hdirac 0)
        (le_iSup_of_le inferInstance (le_iSup₂_of_le (Mf 0) hM₀ le_rfl)))))
  exact not_le_of_gt (((ENNReal.ofReal_lt_ofReal_iff hpow_pos).mpr hpow).trans_le hge_all) hinf

/-- Counterexample to the literal contamination condition `ε₁ + ε₂ ≤ 27 * log(12/α) / n` in
`thm:nonparametric-minimax-rates` (`main.tex:594`):
(a) `(n = 1000, α = 1/4, ε₁ = 1/2, ε₂ = 0)` violates the literal condition while satisfying
`ε₁ + ε₂ ≤ 1 - 27 * log(12/α) / n`;
(b) at `(n = 10, α = 1/4)`, `(9/10, 0)` and `(1, 0)` satisfy the literal condition yet yield
`minimaxLengthNonparam = ⊤` on `pSgAll 1` and `pFvAll 1`. -/
theorem erratum_nonparam_eps_condition :
    let α : ℝ := 1 / 4
    (((1 / 2 : ℝ), (0 : ℝ)) ∈ epsFull ∧
      27 * Real.log (12 / α) / (1000 : ℕ) < (1 / 2 : ℝ) + 0 ∧
      (1 / 2 : ℝ) + 0 ≤ 1 - 27 * Real.log (12 / α) / (1000 : ℕ)) ∧
    (((9 / 10 : ℝ), (0 : ℝ)) ∈ epsFull ∧
      (9 / 10 : ℝ) + 0 ≤ 27 * Real.log (12 / α) / (10 : ℕ) ∧
      minimaxLengthNonparam 10 α (pSgAll 1) (ciClassNonparam 10 α (pSgAll 1) epsFull)
        (9 / 10) 0 = ⊤ ∧
      minimaxLengthNonparam 10 α (pFvAll 1) (ciClassNonparam 10 α (pFvAll 1) epsFull)
        (9 / 10) 0 = ⊤) ∧
    (((1 : ℝ), (0 : ℝ)) ∈ epsFull ∧
      (1 : ℝ) + 0 ≤ 27 * Real.log (12 / α) / (10 : ℕ) ∧
      minimaxLengthNonparam 10 α (pSgAll 1) (ciClassNonparam 10 α (pSgAll 1) epsFull) 1 0 = ⊤ ∧
      minimaxLengthNonparam 10 α (pFvAll 1) (ciClassNonparam 10 α (pFvAll 1) epsFull)
        1 0 = ⊤) := by
  intro α
  have h48_lt : Real.log (12 / α) < 4 := by
    have hpow := pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9] : (2.7 : ℝ) < Real.exp 1)
      (by norm_num) (by norm_num : 4 ≠ 0)
    rw [← Real.exp_nat_mul] at hpow; rw [show 12 / α = 48 by dsimp [α]; norm_num]
    exact (Real.log_lt_log (by norm_num) (by norm_num at hpow; linarith)).trans_eq
      (by rw [Real.log_exp])
  have h48_gt : 3 < Real.log (12 / α) := by
    have hpow := pow_lt_pow_left₀ (by linarith [Real.exp_one_lt_d9] : Real.exp 1 < 3)
      (Real.exp_pos 1).le (by norm_num : 3 ≠ 0)
    rw [← Real.exp_nat_mul] at hpow; rw [show 12 / α = 48 by dsimp [α]; norm_num]
    exact (Real.log_lt_log (Real.exp_pos 3) (by norm_num at hpow; linarith)).trans_eq'
      (by rw [Real.log_exp])
  have hdirac_pSg : ∀ r : ℝ, Measure.dirac r ∈ pSgAll 1 := fun r ↦
    mem_pSgAll_iff.mpr ⟨r, mem_pSg_iff.mpr ⟨inferInstance, integrable_dirac (by simp), by simp,
      integrable_dirac (by simp), by rw [integral_dirac]; norm_num⟩⟩
  have hdirac_pFv : ∀ r : ℝ, Measure.dirac r ∈ pFvAll 1 := fun r ↦
    pSgAll_subset_pFvAll one_pos (hdirac_pSg r)
  refine ⟨⟨by rw [mem_epsFull_iff]; norm_num, by push_cast; linarith, by push_cast; linarith⟩,
    ⟨by rw [mem_epsFull_iff]; norm_num, by push_cast; linarith,
      minimaxLengthNonparam_eq_top_of_dirac (by norm_num) (by norm_num)
        (by rw [mem_epsFull_iff]; norm_num) (by norm_num) hdirac_pSg,
      minimaxLengthNonparam_eq_top_of_dirac (by norm_num) (by norm_num)
        (by rw [mem_epsFull_iff]; norm_num) (by norm_num) hdirac_pFv⟩,
    ⟨by rw [mem_epsFull_iff]; norm_num, by push_cast; linarith,
      minimaxLengthNonparam_eq_top_of_dirac (by norm_num) (by norm_num)
        (by rw [mem_epsFull_iff]; norm_num) (by norm_num) hdirac_pSg,
      minimaxLengthNonparam_eq_top_of_dirac (by norm_num) (by norm_num)
        (by rw [mem_epsFull_iff]; norm_num) (by norm_num) hdirac_pFv⟩⟩

end NonparamEpsCondition

/-! ### Finding 4: `prop:ATE-lower-bound` Fails for Deterministic CIs -/

section ATELowerBoundDetVsRand

/-- Counterexample to deterministic `prop:ATE-lower-bound` (`main.tex:766–776`): at `n = 1,
α = 1/3, q = 1/2, η = 0` with `P₁ = (1/3) δ₀ + (2/3) δ₁` and `PSet = {δ₀ × P₁, δ₁ × P₁}`,
`PSet` is marginal-product closed, `(1/2, 0) ∈ causalParamSet 1`, and the deterministic 1D
marginal minimax length on `P₀` is `≥ 1`, yet `minimaxLengthATE 1 (1/3) PSet ... (1/2) 0 = 0`
because the second coordinate acts as a public randomization device. -/
theorem erratum_ATE_lb_det_vs_rand :
    let P₁ : Measure ℝ :=
      ENNReal.ofReal (1 / 3) • Measure.dirac 0 + ENNReal.ofReal (2 / 3) • Measure.dirac 1
    let PSet : Set (Measure (ℝ × ℝ)) := {(Measure.dirac 0).prod P₁, (Measure.dirac 1).prod P₁}
    (∀ P₀ ∈ (fun P : Measure (ℝ × ℝ) ↦ P.map Prod.fst) '' {P ∈ PSet | IsProbabilityMeasure P},
      ∀ Q₁ ∈ (fun P : Measure (ℝ × ℝ) ↦ P.map Prod.snd) '' {P ∈ PSet | IsProbabilityMeasure P},
        P₀.prod Q₁ ∈ PSet) ∧
    (1 / 2, (0 : ℝ)) ∈ causalParamSet 1 ∧
    ENNReal.ofReal 1 ≤
      minimaxLengthNonparam 1 (1 / 3) ((fun P : Measure (ℝ × ℝ) ↦ P.map Prod.fst) '' PSet)
        (ciClassNonparam 1 (1 / 3) ((fun P : Measure (ℝ × ℝ) ↦ P.map Prod.fst) '' PSet)
          (epsPrimeSet 1)) ((1 - 0) * (1 / 2)) 0 ∧
    minimaxLengthATE 1 (1 / 3) PSet (ciClassATE 1 (1 / 3) PSet (causalParamSet 1))
      (1 / 2) 0 = 0 := by
  intro P₁ PSet
  have hP1_eq : P₁ = twoPointMeasure (2 / 3) 0 1 := by
    simp only [P₁, twoPointMeasure]; norm_num
  have hP1_prob : IsProbabilityMeasure P₁ :=
    hP1_eq ▸ isProb_twoPointMeasure (by norm_num) (by norm_num) 0 1
  have hprod : ∀ P₀ ∈ (fun P : Measure (ℝ × ℝ) ↦ P.map Prod.fst) ''
        {P ∈ PSet | IsProbabilityMeasure P},
      ∀ Q₁ ∈ (fun P : Measure (ℝ × ℝ) ↦ P.map Prod.snd) ''
        {P ∈ PSet | IsProbabilityMeasure P},
        P₀.prod Q₁ ∈ PSet := by
    rintro P₀ ⟨P, ⟨hP, _⟩, rfl⟩ Q₁ ⟨Q, ⟨hQ, _⟩, rfl⟩
    have hQ_eq : Q.map Prod.snd = P₁ := by
      rcases hQ with rfl | rfl <;> simp [Measure.map_snd_prod, measure_univ]
    dsimp only; rw [hQ_eq]; rcases hP with rfl | rfl <;> simp [PSet, Measure.map_fst_prod]
  have hparam : (1 / 2, (0 : ℝ)) ∈ causalParamSet 1 := by rw [mem_causalParamSet_iff]; norm_num
  have h1D_lb : ENNReal.ofReal 1 ≤
      minimaxLengthNonparam 1 (1 / 3) ((fun P : Measure (ℝ × ℝ) ↦ P.map Prod.fst) '' PSet)
        (ciClassNonparam 1 (1 / 3) ((fun P : Measure (ℝ × ℝ) ↦ P.map Prod.fst) '' PSet)
          (epsPrimeSet 1)) ((1 - 0) * (1 / 2)) 0 := by
    rw [minimaxLengthNonparam_def, le_iInf_iff]; intro r
    rw [le_iInf_iff]; rintro ⟨_, hinf⟩; by_contra hlt; push Not at hlt
    have hr_le : r ≤ 1 := ((ENNReal.ofReal_lt_ofReal_iff one_pos).mp hlt).le
    have h0_mem : Measure.dirac (0 : ℝ) ∈ (fun P : Measure (ℝ × ℝ) ↦ P.map Prod.fst) '' PSet :=
      ⟨(Measure.dirac 0).prod P₁, Or.inl rfl, by simp [Measure.map_fst_prod]⟩
    have h1_mem : Measure.dirac (1 : ℝ) ∈ (fun P : Measure (ℝ × ℝ) ↦ P.map Prod.fst) '' PSet :=
      ⟨(Measure.dirac 1).prod P₁, Or.inr rfl, by simp [Measure.map_fst_prod]⟩
    have hε : (((1 - (0 : ℝ)) * (1 / 2), (0 : ℝ))) ∈ epsFull := by rw [mem_epsFull_iff]; norm_num
    have hε' : (((1 - (0 : ℝ)) * (1 / 2), (0 : ℝ))) ∈ epsPrimeSet 1 := by
      rw [mem_epsPrimeSet_iff]; norm_num
    let zStar : Fin 1 → RStar := fun _ ↦ RStar.star
    have hMf_mem : ∀ a : ℝ,
        mHalf (Measure.dirac a) ∈ realisableModel (Measure.dirac a) ((1 - 0) * (1 / 2)) 0 :=
      fun a ↦ by simpa [show ((1 - (0 : ℝ)) * (1 / 2)) = 1 / 2 by norm_num] using
        mHalf_mem_realisableModel (Measure.dirac a)
    have hpi_star : ∀ a : ℝ, ENNReal.ofReal (1 / 2) ≤
        (Measure.pi fun _ : Fin 1 ↦ mHalf (Measure.dirac a)) {zStar} := fun a ↦ by
      have : IsProbabilityMeasure (mHalf (Measure.dirac a)) :=
        realisableModel.isProbabilityMeasure (hMf_mem a)
      have hset : ({zStar} : Set (Fin 1 → RStar)) =
          Set.pi Set.univ fun _ : Fin 1 ↦ ({RStar.star} : Set RStar) := by
        ext z; simp only [Set.mem_singleton_iff, Set.mem_univ_pi, funext_iff, zStar]
      rw [hset, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one]
      rw [mHalf]
      simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ RStar.measurableSet_singleton_star,
        Set.indicator_of_mem (Set.mem_singleton _), Pi.one_apply, mul_one]
      exact le_add_self
    have hge_half : ENNReal.ofReal (1 / 2) ≤
        ⨅ ci ∈ ciClassNonparam 1 (1 / 3)
            ((fun P : Measure (ℝ × ℝ) ↦ P.map Prod.fst) '' PSet) (epsPrimeSet 1),
          ⨆ P ∈ (fun P : Measure (ℝ × ℝ) ↦ P.map Prod.fst) '' PSet,
            ⨆ (_ : IsProbabilityMeasure P), ⨆ M ∈ realisableModel P ((1 - 0) * (1 / 2)) 0,
              (Measure.pi fun _ : Fin 1 ↦ M) {z | ENNReal.ofReal r ≤ ci.length z} := by
      refine le_iInf₂ fun ci hci ↦ ?_
      have h0_in : 0 ∈ ci.set zStar := dirac_mem_ci_of_star_gt hci hε hε' h0_mem
        (hMf_mem 0) (by norm_num) (by norm_num) (by norm_num) (hpi_star 0)
      have h1_in : 1 ∈ ci.set zStar := dirac_mem_ci_of_star_gt hci hε hε' h1_mem
        (hMf_mem 1) (by norm_num) (by norm_num) (by norm_num) (hpi_star 1)
      have hlen_ge : ENNReal.ofReal r ≤ ci.length zStar := by
        have hdiam := le_intervalLength_of_mem h1_in h0_in
        rw [show |(1 : ℝ) - 0| = 1 by norm_num] at hdiam
        exact (ENNReal.ofReal_le_ofReal hr_le).trans hdiam
      have : IsProbabilityMeasure (mHalf (Measure.dirac 0)) :=
        realisableModel.isProbabilityMeasure (hMf_mem 0)
      exact (hpi_star 0).trans ((measure_mono fun z hz ↦ by
          change z = zStar at hz; rw [hz]; exact hlen_ge).trans
        (le_iSup_of_le (Measure.dirac 0) (le_iSup_of_le h0_mem
          (le_iSup_of_le inferInstance (le_iSup₂_of_le (mHalf (Measure.dirac 0)) (hMf_mem 0)
            le_rfl)))))
    have hcontra := hge_half.trans hinf
    rw [ENNReal.ofReal_le_ofReal_iff (by norm_num)] at hcontra; norm_num at hcontra
  have hm1 : MeasurableSet {z : Fin 1 → RStar × RStar | (z 0).1.isReal = true} :=
    (RStar.measurable_isReal.comp (measurable_fst.comp (measurable_pi_apply 0)))
      (MeasurableSet.singleton true)
  have hm2 : MeasurableSet {z : Fin 1 → RStar × RStar | (z 0).2 = RStar.ofReal 1} :=
    (measurable_snd.comp (measurable_pi_apply 0)) (measurableSet_singleton _)
  have hm_val : Measurable
      (fun z : Fin 1 → RStar × RStar ↦ ((2 / 3 - (z 0).1.toReal : ℝ) : EReal)) :=
    continuous_coe_real_ereal.measurable.comp
      (measurable_const.sub
        (RStar.measurable_toReal.comp (measurable_fst.comp (measurable_pi_apply 0))))
  let ciATE : CausalConfidenceInterval 1 :=
    { lower := fun z ↦ if (z 0).1.isReal then (((2 / 3 - (z 0).1.toReal : ℝ) : EReal))
        else if (z 0).2 = RStar.ofReal 1 then ⊥ else ⊤
      upper := fun z ↦ if (z 0).1.isReal then (((2 / 3 - (z 0).1.toReal : ℝ) : EReal))
        else if (z 0).2 = RStar.ofReal 1 then ⊤ else ⊥
      measurable_lower :=
        Measurable.ite hm1 hm_val (Measurable.ite hm2 measurable_const measurable_const)
      measurable_upper :=
        Measurable.ite hm1 hm_val (Measurable.ite hm2 measurable_const measurable_const) }
  have hP1_mean : (∫ x, x ∂P₁) = 2 / 3 := by
    rw [hP1_eq, integral_twoPointMeasure (fun x : ℝ ↦ x) (by norm_num) (by norm_num) 0 1]; norm_num
  have hciATE_mem : ciATE ∈ ciClassATE 1 (1 / 3) PSet (causalParamSet 1) := by
    rw [mem_ciClassATE_iff]; intro P hP hPprob q η _hqη M hM
    have : IsProbabilityMeasure M := causalRealisableModel.isProbabilityMeasure hM
    rw [mem_causalRealisableModel_iff] at hM
    rcases hM with ⟨hq0, hq1, hη0, hη1, Q, hQ, hMeq⟩
    rw [mem_causalMnar_iff] at hQ; rcases hQ with ⟨γ, hγ, hγ_fst, hQeq⟩
    have ha_ex : ∃ a : ℝ, P = (Measure.dirac a).prod P₁ := by
      rcases hP with rfl | rfl <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩]
    rcases ha_ex with ⟨a, rfl⟩
    have hateP : ate ((Measure.dirac a).prod P₁) = 2 / 3 - a := by
      rw [ate_prod, integral_dirac, hP1_mean]
    have hP_fst_eq : ((Measure.dirac a).prod P₁).map Prod.fst = Measure.dirac a := by
      simp [Measure.map_fst_prod, measure_univ]
    have hP_snd_eq : ((Measure.dirac a).prod P₁).map Prod.snd = P₁ := by
      simp [Measure.map_snd_prod, measure_univ]
    let B : Set (RStar × RStar) :=
      {p | (p.1.isReal = true ∧ p.1.toReal ≠ a) ∨ (p.1.isReal = false ∧ p.2 ≠ RStar.ofReal 1)}
    have hsub : {z : Fin 1 → RStar × RStar | ate ((Measure.dirac a).prod P₁) ∉ ciATE.set z} ⊆
        (Function.eval 0) ⁻¹' B := by
      intro z hz; rw [Set.mem_ofPred_eq, CausalConfidenceInterval.mem_set_iff] at hz
      dsimp [ciATE] at hz; by_cases h1 : (z 0).1.isReal = true
      · simp only [h1, ↓reduceIte] at hz
        exact Or.inl ⟨h1, fun hxeq ↦ hz (by rw [hateP, hxeq]; exact ⟨le_rfl, le_rfl⟩)⟩
      · exact Or.inr ⟨Bool.eq_false_iff.mpr h1, fun hy1 ↦ hz (by simp [h1, hy1])⟩
    have hB_meas : MeasurableSet B :=
      (((RStar.measurable_isReal.comp measurable_fst) (MeasurableSet.singleton true)).inter
        ((RStar.measurable_toReal.comp measurable_fst) (measurableSet_singleton a)).compl).union
      (((RStar.measurable_isReal.comp measurable_fst) (MeasurableSet.singleton false)).inter
        (measurable_snd (measurableSet_singleton (RStar.ofReal 1))).compl)
    have hM1 : ((((Measure.dirac a).prod P₁).map Prod.fst).map RStar.ofReal).prod
        (Measure.dirac RStar.star) B = 0 := by
      rw [hP_fst_eq, Measure.map_dirac' RStar.measurable_ofReal a, Measure.prod_apply hB_meas,
        lintegral_dirac' _ (measurable_measure_prodMk_left hB_meas),
        show Prod.mk (RStar.ofReal a) ⁻¹' B = ∅ from by ext p; simp [B], measure_empty]
    have hM2 : ((Measure.dirac RStar.star).prod
        ((((Measure.dirac a).prod P₁).map Prod.snd).map RStar.ofReal)) B =
        ENNReal.ofReal (1 / 3) := by
      rw [hP_snd_eq, Measure.prod_apply hB_meas,
        lintegral_dirac' _ (measurable_measure_prodMk_left hB_meas),
        show Prod.mk RStar.star ⁻¹' B = ({RStar.ofReal 1} : Set RStar)ᶜ from by ext p; simp [B],
        Measure.map_apply RStar.measurable_ofReal (measurableSet_singleton (RStar.ofReal 1)).compl,
        show RStar.ofReal ⁻¹' ({RStar.ofReal 1} : Set RStar)ᶜ = ({1} : Set ℝ)ᶜ from by
          ext x; simp [RStar.ofReal_injective.eq_iff],
        hP1_eq]
      simp only [twoPointMeasure_def, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton (1 : ℝ)).compl,
        Set.indicator_apply, Set.mem_compl_iff, Set.mem_singleton_iff, Pi.one_apply]
      norm_num
    have hMQ : (γ.map causalMask) B ≤ ENNReal.ofReal (1 / 3) := by
      rw [Measure.map_apply measurable_causalMask hB_meas]
      have hsub_γ : causalMask ⁻¹' B ⊆
          {p : (ℝ × ℝ) × Bool | p.1.1 ≠ a} ∪ {p : (ℝ × ℝ) × Bool | p.1.2 ≠ 1} := by
        rintro ⟨⟨x₀, x₁⟩, b⟩ hb
        cases b
        · exact Or.inl (by simpa [B, causalMask_apply] using hb)
        · exact Or.inr (by simpa [B, causalMask_apply] using hb)
      have hγ_fst_null : γ {p : (ℝ × ℝ) × Bool | p.1.1 ≠ a} = 0 := by
        rw [show {p : (ℝ × ℝ) × Bool | p.1.1 ≠ a} = (Prod.fst ∘ Prod.fst) ⁻¹' ({a} : Set ℝ)ᶜ
            from rfl,
          ← Measure.map_apply (measurable_fst.comp measurable_fst)
            (measurableSet_singleton a).compl,
          ← Measure.map_map measurable_fst measurable_fst, hγ_fst, hP_fst_eq]
        simp
      have hγ_snd_eq : γ {p : (ℝ × ℝ) × Bool | p.1.2 ≠ 1} = ENNReal.ofReal (1 / 3) := by
        rw [show {p : (ℝ × ℝ) × Bool | p.1.2 ≠ 1} = (Prod.snd ∘ Prod.fst) ⁻¹' ({1} : Set ℝ)ᶜ
            from rfl,
          ← Measure.map_apply (measurable_snd.comp measurable_fst)
            (measurableSet_singleton 1).compl,
          ← Measure.map_map measurable_snd measurable_fst, hγ_fst, hP_snd_eq, hP1_eq]
        simp only [twoPointMeasure_def, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul,
          Measure.dirac_apply' _ (measurableSet_singleton (1 : ℝ)).compl,
          Set.indicator_apply, Set.mem_compl_iff, Set.mem_singleton_iff, Pi.one_apply]
        norm_num
      exact (measure_mono hsub_γ).trans
        ((measure_union_le _ _).trans (by rw [hγ_fst_null, hγ_snd_eq, zero_add]))
    have hbad : (Measure.pi fun _ : Fin 1 ↦ M)
        {z : Fin 1 → RStar × RStar | ate ((Measure.dirac a).prod P₁) ∉ ciATE.set z} ≤
        ENNReal.ofReal (1 / 3) := by
      refine (measure_mono hsub).trans ?_
      rw [← Measure.map_apply (measurable_pi_apply 0) hB_meas,
        (measurePreserving_eval (fun _ : Fin 1 ↦ M) 0).map_eq, hMeq, hQeq]
      simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        hM1, hM2, mul_zero, zero_add]
      calc ENNReal.ofReal (1 - η) * (ENNReal.ofReal q * ENNReal.ofReal (1 / 3)) +
            ENNReal.ofReal η * (γ.map causalMask) B
          ≤ ENNReal.ofReal (1 - η) * (1 * ENNReal.ofReal (1 / 3)) +
              ENNReal.ofReal η * ENNReal.ofReal (1 / 3) := by
            gcongr; exact ENNReal.ofReal_le_one.mpr hq1
        _ = (ENNReal.ofReal (1 - η) + ENNReal.ofReal η) * ENNReal.ofReal (1 / 3) := by ring
        _ = ENNReal.ofReal (1 / 3) := by
            rw [← ENNReal.ofReal_add (sub_nonneg.mpr hη1) hη0, sub_add_cancel,
              ENNReal.ofReal_one, one_mul]
    exact prob_ge_one_sub_of_compl_le (ciATE.measurableSet_mem _) (by norm_num) (by norm_num) hbad
  have hATE_ub : minimaxLengthATE 1 (1 / 3) PSet (ciClassATE 1 (1 / 3) PSet (causalParamSet 1))
      (1 / 2) 0 = 0 := by
    rw [minimaxLengthATE_def, le_antisymm_iff]
    refine ⟨ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_, zero_le⟩
    rw [zero_add]; have hε_pos : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
    refine (iInf₂_le (ε : ℝ) ⟨hε_pos, (iInf₂_le ciATE hciATE_mem).trans ?_⟩).trans
      (by simp [ENNReal.ofReal_coe_nnreal])
    refine iSup₂_le fun P hP ↦ iSup_le fun hPprob ↦ iSup₂_le fun M hM ↦ ?_
    have hMprob : IsProbabilityMeasure M := causalRealisableModel.isProbabilityMeasure hM
    rw [mem_causalRealisableModel_iff] at hM; rcases hM with ⟨_, _, _, _, Q, _, hMeq⟩
    let E : Set (RStar × RStar) := ({RStar.star} : Set RStar) ×ˢ ({RStar.ofReal 1} : Set RStar)
    have hE_meas : MeasurableSet E :=
      RStar.measurableSet_singleton_star.prod (measurableSet_singleton _)
    have hsub_len : {z : Fin 1 → RStar × RStar | ENNReal.ofReal (ε : ℝ) ≤ ciATE.length z} ⊆
        (Function.eval 0) ⁻¹' E := by
      intro z hz; change ENNReal.ofReal (ε : ℝ) ≤ ciATE.length z at hz
      have hnot1 : (z 0).1.isReal ≠ true := fun h1 ↦ by
        have hlen0 : ciATE.length z = 0 := by
          rw [CausalConfidenceInterval.length_def]; dsimp [ciATE]
          simp [h1, ← EReal.coe_sub]
        exact not_lt_of_ge (hlen0 ▸ hz) (ENNReal.ofReal_pos.mpr hε_pos)
      have h2eq : (z 0).2 = RStar.ofReal 1 := by
        by_contra hne
        have hlen0 : ciATE.length z = 0 := by
          rw [CausalConfidenceInterval.length_def]; dsimp [ciATE]; simp [hnot1, hne]
        exact not_lt_of_ge (hlen0 ▸ hz) (ENNReal.ofReal_pos.mpr hε_pos)
      exact ⟨by cases hz0 : (z 0).1 <;> simp_all, h2eq⟩
    have hP_snd_eq : P.map Prod.snd = P₁ := by
      rcases hP with rfl | rfl <;> simp [Measure.map_snd_prod, measure_univ]
    have h1_null :
        ((P.map Prod.fst).map RStar.ofReal).prod (Measure.dirac RStar.star) E = 0 := by
      have : IsProbabilityMeasure ((P.map Prod.fst).map RStar.ofReal) := isProb_ofReal_fst P
      rw [Measure.prod_prod, show (Measure.dirac RStar.star) {RStar.ofReal 1} = 0 by simp, mul_zero]
    have h2_eq : ((Measure.dirac RStar.star).prod ((P.map Prod.snd).map RStar.ofReal)) E =
        ENNReal.ofReal (2 / 3) := by
      rw [Measure.prod_prod, Measure.dirac_apply' _ RStar.measurableSet_singleton_star,
        Set.indicator_of_mem rfl, Pi.one_apply, one_mul, hP_snd_eq,
        Measure.map_apply RStar.measurable_ofReal (measurableSet_singleton _),
        show RStar.ofReal ⁻¹' {RStar.ofReal 1} = {1} from by
          ext x; simp [RStar.ofReal_injective.eq_iff],
        hP1_eq]
      simp [twoPointMeasure]
    refine (measure_mono hsub_len).trans ?_
    rw [← Measure.map_apply (measurable_pi_apply 0) hE_meas,
      (measurePreserving_eval (fun _ : Fin 1 ↦ M) 0).map_eq, hMeq]
    simp only [show (1 - (0 : ℝ)) = 1 by norm_num, show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num,
      ENNReal.ofReal_one, one_smul, ENNReal.ofReal_zero, zero_smul, add_zero, FunLike.coe_add,
      FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h1_null, mul_zero, zero_add,
      h2_eq]
    rw [← ENNReal.ofReal_mul (by norm_num), show (1 / 2 : ℝ) * (2 / 3) = 1 / 3 by norm_num]
  exact ⟨hprod, hparam, h1D_lb, hATE_ub⟩

end ATELowerBoundDetVsRand

end Papers.arxiv_2609_28336

end
