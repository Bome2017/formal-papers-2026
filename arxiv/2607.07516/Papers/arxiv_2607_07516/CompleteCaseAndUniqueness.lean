module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eitan Greenshtein, Ya'acov Ritov,
   "Empirical Bayes Estimation of the Mean of a Function of the Latent Variable with
   Applications to the Treatment of Nonresponse", arXiv:2607.07516v1,
   https://arxiv.org/abs/2607.07516v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_07516.MixtureSpmle

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Convex
import TauCeti.Probability.ConditionalProbability

/-!
# Complete-Case Selection Bias and SPMLE Fitted-Density Uniqueness

Formalization of finite-sample and single-draw naive complete-case MAR/MNAR conditional bias
identities (Section 2.3) and uniqueness of fitted SPMLE mixture densities over measure-convex
classes of mixing distributions (Section 4.1, Lemma 1).

## Main declarations

- **Complete-case selection bias**: `Papers.«arxiv-2607.07516».naiveCompleteCaseEst`,
  `Papers.«arxiv-2607.07516».integral_cond_sub_integral_eq_cov_div`,
  `Papers.«arxiv-2607.07516».integral_cond_gt_integral_of_cov_pos`,
  `Papers.«arxiv-2607.07516».integral_cond_naiveCompleteCaseEst`,
  `Papers.«arxiv-2607.07516».naiveCompleteCaseEst_bias_eq`,
  `Papers.«arxiv-2607.07516».naiveCompleteCaseEst_bias_pos`.
- **Measure convexity & SPMLE uniqueness (Lemma 1)**: `Papers.«arxiv-2607.07516».IsMeasureConvex`,
  `Papers.«arxiv-2607.07516».isMeasureConvex_setOf_isProbabilityMeasure`,
  `Papers.«arxiv-2607.07516».hasDerivAt_sampleLogLik_convexComb`,
  `Papers.«arxiv-2607.07516».secondDeriv_sampleLogLik_convexComb`,
  `Papers.«arxiv-2607.07516».mixtureDensity_eq_of_isSPMLE`,
  `Papers.«arxiv-2607.07516».mixtureDensity_eq_of_isSPMLE_prob`,
  `Papers.«arxiv-2607.07516».isSPMLE_convexComb`.

## Source correspondence

From `ConsistentVerII2.tex`:
- **Section 2.3** (`\label{sec:over}`, lines 229–266): single-draw and finite-sample naive
  complete-case MAR/MNAR conditional bias identities.
- **Section 4.1** (`\label{sec:uniqueness}`, `\label{lem:main}`, `\label{eq:lem1}`, `\label{eqn:L}`,
  lines 329–379): `IsMeasureConvex`, second derivative along convex mixtures, Lemma 1.

## Formalization notes

- **Display typo in log-likelihood expression (Section 4.1, lines 367–369)**: the source writes
  $\ell(G) = \log(\sum_{i=1}^n \log \int f(Y_i \mid \theta) dG(\theta)) =
  \log(\sum_{i=1}^n f_G(Y_i))$, whereas $\log(\prod_{i=1}^n f_G(Y_i))$ equals
  $\sum_{i=1}^n \log f_G(Y_i) = \sum_{i=1}^n \log \int f(Y_i \mid \theta) dG(\theta)$. All
  formalized statements use the intended sum of log-densities `sampleLogLik`, matching line 373.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2607_07516

/-! ### Section 2.3: Naive complete-case MAR/MNAR positive bias -/

section CompleteCaseBias

/-- Naive complete-case sample estimator $(\sum_{i=1}^n Z_i R_i) / (\sum_{i=1}^n R_i)$. -/
def naiveCompleteCaseEst {Ω : Type*} {n : ℕ} (Z R : Fin n → Ω → ℝ) (ω : Ω) : ℝ :=
  (∑ i : Fin n, Z i ω * R i ω) / (∑ i : Fin n, R i ω)

/-- Explicit equational unfolding of `naiveCompleteCaseEst`. -/
lemma naiveCompleteCaseEst_def {Ω : Type*} {n : ℕ} (Z R : Fin n → Ω → ℝ) :
    naiveCompleteCaseEst Z R = fun ω ↦ (∑ i : Fin n, Z i ω * R i ω) / (∑ i : Fin n, R i ω) := rfl

@[simp, grind =]
lemma naiveCompleteCaseEst_apply {Ω : Type*} {n : ℕ} (Z R : Fin n → Ω → ℝ) (ω : Ω) :
    naiveCompleteCaseEst Z R ω = (∑ i : Fin n, Z i ω * R i ω) / (∑ i : Fin n, R i ω) := rfl

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma integral_indicator_eq_probReal_one {P : Measure Ω}
    {R : Ω → ℝ} (hR_meas : AEMeasurable R P) (hR_ind : ∀ᵐ ω ∂P, R ω ∈ ({0, 1} : Set ℝ)) :
    ∫ ω, R ω ∂P = P.real {ω | R ω = 1} := by
  let s : Set Ω := {ω | R ω = 1}
  have hs_null : NullMeasurableSet s P := hR_meas.nullMeasurable (measurableSet_singleton 1)
  have hR_ae_ind : R =ᵐ[P] s.indicator 1 := by
    filter_upwards [hR_ind] with ω hω
    by_cases h1 : R ω = 1
    · have hm : ω ∈ s := h1; simp [hm, h1]
    · have hm : ω ∉ s := h1
      rcases hω with h0 | h1'
      · simp [hm, h0]
      · exact False.elim (h1 (Set.mem_singleton_iff.mp h1'))
  rw [integral_congr_ae hR_ae_ind, integral_indicator₀ hs_null]
  simp [s]

private lemma probReal_mul_integral_cond {P : Measure Ω} [IsProbabilityMeasure P]
    (s : Set Ω) (f : Ω → ℝ) : P.real s * ∫ ω, f ω ∂(P[|s]) = ∫ ω in s, f ω ∂P := by
  have h := Measure.toNNReal_smul_integral_cond_eq_setIntegral P s f (measure_ne_top P s)
  rwa [NNReal.smul_def, smul_eq_mul, ENNReal.coe_toNNReal_eq_toReal, ← measureReal_def] at h

/-- Single-draw conditional expectation bias identity for an indicator `R : Ω → ℝ` taking values
in `{0, 1}` a.s. with `0 < ∫ ω, R ω ∂P` and integrable observable `Z : Ω → ℝ`:
`∫ ω, Z ω ∂(P[|{ω | R ω = 1}]) - ∫ ω, Z ω ∂P = cov[Z, R; P] / (∫ ω, R ω ∂P)`. -/
theorem integral_cond_sub_integral_eq_cov_div {P : Measure Ω} [IsProbabilityMeasure P]
    {Z R : Ω → ℝ} (hZ : Integrable Z P) (hR_meas : AEMeasurable R P)
    (hR_ind : ∀ᵐ ω ∂P, R ω ∈ ({0, 1} : Set ℝ)) (hR_pos : 0 < ∫ ω, R ω ∂P) :
    ∫ ω, Z ω ∂(P[|{ω | R ω = 1}]) - ∫ ω, Z ω ∂P = cov[Z, R; P] / (∫ ω, R ω ∂P) := by
  let s : Set Ω := {ω | R ω = 1}
  have hs_null : NullMeasurableSet s P := hR_meas.nullMeasurable (measurableSet_singleton 1)
  have hR_norm : ∀ᵐ ω ∂P, ‖R ω‖ ≤ 1 := by
    filter_upwards [hR_ind] with ω hω
    rcases hω with h0 | h1
    · simp [h0]
    · simp [Set.mem_singleton_iff.mp h1]
  have hR_int : Integrable R P :=
    (memLp_top_of_bound hR_meas.aestronglyMeasurable 1 hR_norm).integrable (by simp)
  have hZR_int : Integrable (fun ω ↦ Z ω * R ω) P := by
    refine hZ.mono (hZ.1.mul hR_meas.aestronglyMeasurable) ?_
    filter_upwards [hR_norm] with ω hω
    simpa [Real.norm_eq_abs, abs_mul] using
      mul_le_of_le_one_right (abs_nonneg (Z ω)) (by simpa [Real.norm_eq_abs] using hω)
  have hcov : cov[Z, R; P] = (∫ ω, Z ω * R ω ∂P) - (∫ ω, Z ω ∂P) * (∫ ω, R ω ∂P) := by
    simp_rw [covariance, sub_mul, mul_sub]
    have h1 : Integrable (fun ω ↦ Z ω * R ω - Z ω * ∫ u, R u ∂P) P :=
      hZR_int.sub (hZ.mul_const _)
    have h2 : Integrable (fun ω ↦ (∫ u, Z u ∂P) * R ω - (∫ u, Z u ∂P) * ∫ u, R u ∂P) P :=
      (hR_int.const_mul _).sub (integrable_const _)
    rw [integral_sub h1 h2, integral_sub (f := fun ω ↦ Z ω * R ω) hZR_int (hZ.mul_const _),
      integral_sub (f := fun ω ↦ (∫ u, Z u ∂P) * R ω) (hR_int.const_mul _) (integrable_const _),
      integral_mul_const, integral_const_mul, integral_const, probReal_univ, one_smul]; ring
  have hR_ae_ind : R =ᵐ[P] s.indicator 1 := by
    filter_upwards [hR_ind] with ω hω
    by_cases h1 : R ω = 1
    · have hm : ω ∈ s := h1; simp [hm, h1]
    · have hm : ω ∉ s := h1
      rcases hω with h0 | h1'
      · simp [hm, h0]
      · exact False.elim (h1 (Set.mem_singleton_iff.mp h1'))
  have hZR_ae_ind : (fun ω ↦ Z ω * R ω) =ᵐ[P] s.indicator Z := by
    filter_upwards [hR_ae_ind] with ω hω; by_cases h1 : ω ∈ s <;> simp [h1, hω]
  have hR_eq_prob : ∫ ω, R ω ∂P = P.real s := integral_indicator_eq_probReal_one hR_meas hR_ind
  have hZR_eq_set : ∫ ω, Z ω * R ω ∂P = ∫ ω in s, Z ω ∂P := by
    rw [integral_congr_ae hZR_ae_ind, integral_indicator₀ hs_null]
  have hcond_div : ∫ ω, Z ω ∂(P[|s]) = (∫ ω, Z ω * R ω ∂P) / (∫ ω, R ω ∂P) := by
    rw [hR_eq_prob, hZR_eq_set, ← probReal_mul_integral_cond s Z, mul_comm,
      mul_div_cancel_right₀ _ (hR_eq_prob ▸ hR_pos.ne')]
  rw [hcond_div, hcov, sub_div, mul_div_cancel_right₀ _ hR_pos.ne']

/-- Strictly positive covariance between an observable `Z` and a response indicator `R ∈ {0, 1}`
produces a strictly positive conditional selection bias. -/
theorem integral_cond_gt_integral_of_cov_pos {P : Measure Ω} [IsProbabilityMeasure P]
    {Z R : Ω → ℝ} (hZ : Integrable Z P) (hR_meas : AEMeasurable R P)
    (hR_ind : ∀ᵐ ω ∂P, R ω ∈ ({0, 1} : Set ℝ)) (hR_pos : 0 < ∫ ω, R ω ∂P)
    (hcov : 0 < cov[Z, R; P]) :
    ∫ ω, Z ω ∂P < ∫ ω, Z ω ∂(P[|{ω | R ω = 1}]) := by
  have hsub := integral_cond_sub_integral_eq_cov_div hZ hR_meas hR_ind hR_pos
  linarith [div_pos hcov hR_pos]

private def activeSet {n : ℕ} (R : Fin n → Ω → ℝ) (S : Finset (Fin n)) : Set Ω :=
  {ω | (∀ i ∈ S, R i ω = 1) ∧ (∀ i ∉ S, R i ω = 0)}

private lemma activeSet_measurable {n : ℕ} {R : Fin n → Ω → ℝ} (hR : ∀ i, Measurable (R i))
    (S : Finset (Fin n)) : MeasurableSet (activeSet R S) := by
  have h1 : MeasurableSet {ω | ∀ i ∈ S, R i ω = 1} := by
    rw [show {ω | ∀ i ∈ S, R i ω = 1} = ⋂ i ∈ S, {ω | R i ω = 1} by ext; simp]
    exact MeasurableSet.biInter (Finset.countable_toSet S) fun i _ ↦
      (hR i) (measurableSet_singleton 1)
  have h2 : MeasurableSet {ω | ∀ i ∉ S, R i ω = 0} := by
    rw [show {ω | ∀ i ∉ S, R i ω = 0} = ⋂ i ∈ (Finset.univ \ S), {ω | R i ω = 0} by ext; simp]
    exact MeasurableSet.biInter (Finset.countable_toSet _) fun i _ ↦
      (hR i) (measurableSet_singleton 0)
  exact h1.inter h2

omit [MeasurableSpace Ω] in
private lemma activeSet_pairwise_disjoint {n : ℕ} (R : Fin n → Ω → ℝ) :
    Pairwise (Function.onFun Disjoint (activeSet R)) := fun S T hST ↦ by
  rw [Function.onFun, Set.disjoint_left]; intro ω hS hT; apply hST; ext i
  exact ⟨fun hi ↦ by_contra fun hn ↦ by linarith [hS.1 i hi, hT.2 i hn],
    fun hi ↦ by_contra fun hn ↦ by linarith [hT.1 i hi, hS.2 i hn]⟩

omit [MeasurableSpace Ω] in
private lemma activeSet_sum_eq_card {n : ℕ} {R : Fin n → Ω → ℝ} {S : Finset (Fin n)} {ω : Ω}
    (hω : ω ∈ activeSet R S) : ∑ i : Fin n, R i ω = (S.card : ℝ) := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S),
    show Finset.univ.filter (· ∈ S) = S from by ext; simp]
  have h1 : ∑ i ∈ S, R i ω = (S.card : ℝ) := by simp [Finset.sum_congr rfl fun i hi ↦ hω.1 i hi]
  have h2 : ∑ i ∈ Finset.univ.filter (· ∉ S), R i ω = 0 :=
    Finset.sum_eq_zero fun i hi ↦ hω.2 i (Finset.mem_filter.mp hi).2
  linarith

omit [MeasurableSpace Ω] in
private lemma activeSet_sum_mul_eq {n : ℕ} {Z R : Fin n → Ω → ℝ} {S : Finset (Fin n)} {ω : Ω}
    (hω : ω ∈ activeSet R S) : ∑ i : Fin n, Z i ω * R i ω = ∑ i ∈ S, Z i ω := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S),
    show Finset.univ.filter (· ∈ S) = S from by ext; simp]
  have h1 : ∑ i ∈ S, Z i ω * R i ω = ∑ i ∈ S, Z i ω :=
    Finset.sum_congr rfl fun i hi ↦ by rw [hω.1 i hi, mul_one]
  have h2 : ∑ i ∈ Finset.univ.filter (· ∉ S), Z i ω * R i ω = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by rw [hω.2 i (Finset.mem_filter.mp hi).2, mul_zero]
  linarith

omit [MeasurableSpace Ω] in
private lemma activeSet_prod_indicator {n : ℕ} {Z R : Fin n → Ω → ℝ} {S : Finset (Fin n)}
    {i : Fin n} (hiS : i ∈ S) (g : ℝ × ℝ → ℝ) :
    (fun ω ↦ (if R i ω = 1 then g (Z i ω, R i ω) else 0) *
      (if (∀ j : Finset.univ.erase i,
        (j.1 ∈ S → R j.1 ω = 1) ∧ (j.1 ∉ S → R j.1 ω = 0)) then 1 else 0)) =
      (activeSet R S).indicator (fun ω ↦ g (Z i ω, R i ω)) := by
  ext ω; by_cases hω : ω ∈ activeSet R S
  · have hr : ∀ j : Finset.univ.erase i, (j.1 ∈ S → R j.1 ω = 1) ∧ (j.1 ∉ S → R j.1 ω = 0) :=
      fun j ↦ ⟨fun hj ↦ hω.1 j.1 hj, fun hj ↦ hω.2 j.1 hj⟩
    by_cases h1 : R i ω = 1
    · by_cases h2 : ∀ j : Finset.univ.erase i,
          (j.1 ∈ S → R j.1 ω = 1) ∧ (j.1 ∉ S → R j.1 ω = 0)
      · have hA : (if R i ω = 1 then g (Z i ω, R i ω) else 0) = g (Z i ω, R i ω) :=
          ite_eq_left_iff.mpr fun h ↦ False.elim (h h1)
        have hB : (if ∀ j : Finset.univ.erase i,
            (j.1 ∈ S → R j.1 ω = 1) ∧ (j.1 ∉ S → R j.1 ω = 0) then (1 : ℝ) else 0) = 1 :=
          ite_eq_left_iff.mpr fun h ↦ False.elim (h h2)
        rw [Set.indicator_of_mem hω, hA, hB, mul_one]
      · exact False.elim (h2 hr)
    · exact False.elim (h1 (hω.1 i hiS))
  · rw [Set.indicator_of_notMem hω]; split_ifs with h1
    · exfalso; apply hω; rename_i h2
      exact ⟨fun k hk ↦ if hki : k = i then hki ▸ h1
          else (h2 ⟨k, Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩⟩).1 hk,
        fun k hk ↦ (h2 ⟨k, Finset.mem_erase.mpr ⟨fun h ↦ hk (h ▸ hiS), Finset.mem_univ k⟩⟩).2 hk⟩
    · exact mul_zero _
    · exact zero_mul _
    · exact zero_mul _

private lemma identDistrib_indicator_integral {P : Measure Ω} {Z R Z₀ R₀ : Ω → ℝ}
    (hid : IdentDistrib (fun ω ↦ (Z ω, R ω)) (fun ω ↦ (Z₀ ω, R₀ ω)) P P)
    (hR₀ : Measurable R₀) (g : ℝ × ℝ → ℝ) (hg : Measurable g) :
    ∫ ω, (if R ω = 1 then g (Z ω, R ω) else 0) ∂P =
      ∫ ω in {ω | R₀ ω = 1}, g (Z₀ ω, R₀ ω) ∂P := by
  let ψ : ℝ × ℝ → ℝ := fun p ↦ if p.2 = 1 then g p else 0
  have hψ : Measurable ψ :=
    Measurable.ite (measurable_snd (measurableSet_singleton 1)) hg measurable_const
  have hR₀s : MeasurableSet {ω | R₀ ω = 1} := hR₀ (measurableSet_singleton 1)
  rw [show (fun ω ↦ if R ω = 1 then g (Z ω, R ω) else 0) = ψ ∘ (fun ω ↦ (Z ω, R ω)) from rfl,
    (hid.comp hψ).integral_eq,
    show ψ ∘ (fun ω ↦ (Z₀ ω, R₀ ω)) = {ω | R₀ ω = 1}.indicator (fun ω ↦ g (Z₀ ω, R₀ ω)) from by
      ext ω; by_cases h0 : R₀ ω = 1 <;> simp [ψ, h0]]
  exact integral_indicator hR₀s

private lemma activeSet_single_integral {n : ℕ} [NeZero n] {P : Measure Ω} {Z R : Fin n → Ω → ℝ}
    (h_ind : iIndepFun (fun i ω ↦ (Z i ω, R i ω)) P)
    (h_ident : ∀ i, IdentDistrib (fun ω ↦ (Z i ω, R i ω)) (fun ω ↦ (Z 0 ω, R 0 ω)) P P)
    (hZ_meas : ∀ i, Measurable (Z i)) (hR_meas : ∀ i, Measurable (R i))
    {c : ℝ} (hc_mul : c * P.real {ω | R 0 ω = 1} = ∫ ω in {ω | R 0 ω = 1}, Z 0 ω ∂P)
    {S : Finset (Fin n)} {i : Fin n} (hiS : i ∈ S) :
    ∫ ω in activeSet R S, Z i ω ∂P = c * P.real (activeSet R S) := by
  let rest : Finset (Fin n) := Finset.univ.erase i
  have hdisj : Disjoint ({i} : Finset (Fin n)) rest :=
    Finset.disjoint_singleton_left.mpr (Finset.notMem_erase i _)
  have hind_split := h_ind.indepFun_finset {i} rest hdisj fun j ↦ (hZ_meas j).prodMk (hR_meas j)
  let mk1 : (ℝ × ℝ → ℝ) → (({i} : Finset (Fin n)) → ℝ × ℝ) → ℝ := fun g x ↦
    if (x ⟨i, Finset.mem_singleton_self i⟩).2 = 1 then g (x ⟨i, Finset.mem_singleton_self i⟩) else 0
  let f2 : (rest → ℝ × ℝ) → ℝ := fun y ↦
    if (∀ j : rest, (j.1 ∈ S → (y j).2 = 1) ∧ (j.1 ∉ S → (y j).2 = 0)) then 1 else 0
  have hmk1_meas : ∀ {g : ℝ × ℝ → ℝ}, Measurable g → Measurable (mk1 g) := fun hg ↦
    Measurable.ite ((measurable_snd.comp (measurable_pi_apply _)) (measurableSet_singleton 1))
      (hg.comp (measurable_pi_apply _)) measurable_const
  have hf2_meas : Measurable f2 := by
    refine Measurable.ite ?_ measurable_const measurable_const
    rw [show {y : rest → ℝ × ℝ | ∀ j : rest, (j.1 ∈ S → (y j).2 = 1) ∧ (j.1 ∉ S → (y j).2 = 0)} =
      ⋂ j : rest, {y : rest → ℝ × ℝ | (j.1 ∈ S → (y j).2 = 1) ∧ (j.1 ∉ S → (y j).2 = 0)} by
      ext; simp]
    refine MeasurableSet.iInter fun j ↦ ?_
    by_cases hjS : j.1 ∈ S
    · simp only [hjS, true_implies, not_true_eq_false, false_implies, and_true]
      exact (measurable_snd.comp (measurable_pi_apply j)) (measurableSet_singleton 1)
    · simp only [hjS, false_implies, true_and, not_false_eq_true, true_implies]
      exact (measurable_snd.comp (measurable_pi_apply j)) (measurableSet_singleton 0)
  have hm_pair : ∀ (T : Finset (Fin n)), Measurable fun ω (j : T) ↦ (Z j ω, R j ω) :=
    fun _ ↦ measurable_pi_iff.mpr fun j ↦ (hZ_meas j).prodMk (hR_meas j)
  have hcf := hind_split.comp (hmk1_meas measurable_fst) hf2_meas
  have hcg := hind_split.comp (hmk1_meas (measurable_const (a := (1 : ℝ)))) hf2_meas
  have hmulZ := hcf.integral_fun_mul_eq_mul_integral
    ((hmk1_meas measurable_fst).comp (hm_pair {i})).aestronglyMeasurable
    (hf2_meas.comp (hm_pair rest)).aestronglyMeasurable
  have hmul1 := hcg.integral_fun_mul_eq_mul_integral
    ((hmk1_meas measurable_const).comp (hm_pair {i})).aestronglyMeasurable
    (hf2_meas.comp (hm_pair rest)).aestronglyMeasurable
  have hU_int := identDistrib_indicator_integral (h_ident i) (hR_meas 0) Prod.fst measurable_fst
  have hW_int : ∫ ω, (if R i ω = 1 then (1 : ℝ) else 0) ∂P = P.real {ω | R 0 ω = 1} := by
    rw [identDistrib_indicator_integral (h_ident i) (hR_meas 0) (fun _ ↦ 1) measurable_const,
      setIntegral_const, smul_eq_mul, mul_one]
  rw [show (fun ω ↦ (mk1 Prod.fst ∘ fun ω (j : ({i} : Finset (Fin n))) ↦ (Z j ω, R j ω)) ω *
        (f2 ∘ fun ω (j : rest) ↦ (Z j ω, R j ω)) ω) = (activeSet R S).indicator (Z i) from
        activeSet_prod_indicator hiS (Z := Z) (R := R) Prod.fst,
    integral_indicator (activeSet_measurable hR_meas S)] at hmulZ
  rw [show (fun ω ↦ (mk1 (fun _ ↦ 1) ∘ fun ω (j : ({i} : Finset (Fin n))) ↦ (Z j ω, R j ω)) ω *
        (f2 ∘ fun ω (j : rest) ↦ (Z j ω, R j ω)) ω) = (activeSet R S).indicator (fun _ ↦ 1) from
        activeSet_prod_indicator hiS (Z := Z) (R := R) (fun _ ↦ 1),
    integral_indicator (activeSet_measurable hR_meas S), setIntegral_const, smul_eq_mul,
    mul_one] at hmul1
  change _ = (∫ ω, (if R i ω = 1 then Z i ω else 0) ∂P) * _ at hmulZ
  change _ = (∫ ω, (if R i ω = 1 then (1 : ℝ) else 0) ∂P) * _ at hmul1
  rw [hU_int] at hmulZ; rw [hW_int] at hmul1
  calc ∫ ω in activeSet R S, Z i ω ∂P
      = (∫ ω in {ω | R 0 ω = 1}, Z 0 ω ∂P) *
          ∫ ω, (f2 ∘ fun ω (j : rest) ↦ (Z j ω, R j ω)) ω ∂P := hmulZ
    _ = c * (P.real {ω | R 0 ω = 1} *
          ∫ ω, (f2 ∘ fun ω (j : rest) ↦ (Z j ω, R j ω)) ω ∂P) := by rw [← hc_mul]; ring
    _ = c * P.real (activeSet R S) := by rw [← hmul1]

private lemma integrable_naiveCompleteCaseEst {n : ℕ} {P : Measure Ω} {Z R : Fin n → Ω → ℝ}
    (hZ_meas : ∀ i, Measurable (Z i)) (hR_meas : ∀ i, Measurable (R i))
    (hZ_int : ∀ i, Integrable (Z i) P)
    (hall_R : ∀ᵐ ω ∂P, ∀ i, R i ω ∈ ({0, 1} : Set ℝ)) :
    Integrable (naiveCompleteCaseEst Z R) P := by
  have hmeas_est : Measurable (naiveCompleteCaseEst Z R) :=
    (Finset.measurable_sum _ fun i _ ↦ (hZ_meas i).mul (hR_meas i)).div
      (Finset.measurable_sum _ fun i _ ↦ hR_meas i)
  refine (integrable_finsetSum Finset.univ fun i _ ↦ (hZ_int i).abs).mono'
    hmeas_est.aestronglyMeasurable ?_
  filter_upwards [hall_R] with ω hω
  rw [Real.norm_eq_abs, naiveCompleteCaseEst_apply]
  have hnn : ∀ i, 0 ≤ R i ω := fun i ↦ by
    rcases hω i with h0 | h1
    · linarith
    · linarith [Set.mem_singleton_iff.mp h1]
  by_cases hsum : 0 < ∑ i : Fin n, R i ω
  · have hsum_ge1 : 1 ≤ ∑ i : Fin n, R i ω := by
      obtain ⟨i₀, hi₀⟩ : ∃ i, R i ω = 1 := by
        by_contra hnone; push Not at hnone
        have h0 : ∀ i, R i ω = 0 := fun i ↦ (hω i).resolve_right (hnone i)
        simp [h0] at hsum
      calc (1 : ℝ) = R i₀ ω := hi₀.symm
        _ ≤ ∑ i : Fin n, R i ω := Finset.single_le_sum (fun i _ ↦ hnn i) (Finset.mem_univ i₀)
    calc |(∑ i : Fin n, Z i ω * R i ω) / (∑ i : Fin n, R i ω)|
        = |∑ i : Fin n, Z i ω * R i ω| / |∑ i : Fin n, R i ω| := abs_div _ _
      _ = |∑ i : Fin n, Z i ω * R i ω| / (∑ i : Fin n, R i ω) := by rw [abs_of_pos hsum]
      _ ≤ |∑ i : Fin n, Z i ω * R i ω| / 1 :=
        div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one hsum_ge1
      _ ≤ ∑ i : Fin n, |Z i ω * R i ω| := by rw [div_one]; exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin n, |Z i ω| := Finset.sum_le_sum fun i _ ↦ by
        rw [abs_mul]; rcases hω i with h0 | h1
        · simp [h0]
        · simp [Set.mem_singleton_iff.mp h1]
  · have h0 : ∑ i : Fin n, R i ω = 0 :=
      le_antisymm (not_lt.mp hsum) (Finset.sum_nonneg fun i _ ↦ hnn i)
    simp [h0, Finset.sum_nonneg fun i _ ↦ abs_nonneg (Z i ω)]

/-- **Finite-sample conditional expectation of the naive complete-case estimator**: for `n ≥ 1`
i.i.d. pairs `(Z_i, R_i)` with `R_i ∈ {0, 1}` a.s. and `0 < P.real {R_0 = 1}`, conditioning
`naiveCompleteCaseEst Z R` on the event `{0 < ∑ i, R_i}` recovers `∫ ω, Z 0 ω ∂(P[|{R_0 = 1}])`.
-/
theorem integral_cond_naiveCompleteCaseEst {n : ℕ} [NeZero n] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z R : Fin n → Ω → ℝ}
    (h_ind : iIndepFun (fun i ω ↦ (Z i ω, R i ω)) P)
    (h_ident : ∀ i, IdentDistrib (fun ω ↦ (Z i ω, R i ω)) (fun ω ↦ (Z 0 ω, R 0 ω)) P P)
    (hZ : Integrable (Z 0) P) (hR_ind : ∀ᵐ ω ∂P, R 0 ω ∈ ({0, 1} : Set ℝ))
    (hR_pos : 0 < P.real {ω | R 0 ω = 1}) :
    ∫ ω, naiveCompleteCaseEst Z R ω ∂(P[|{ω | 0 < ∑ i : Fin n, R i ω}]) =
      ∫ ω, Z 0 ω ∂(P[|{ω | R 0 ω = 1}]) := by
  have hZR_aem : ∀ i, AEMeasurable (fun ω ↦ (Z i ω, R i ω)) P :=
    fun i ↦ (h_ident i).aemeasurable_fst
  have hR_aem : ∀ i, AEMeasurable (R i) P :=
    fun i ↦ measurable_snd.comp_aemeasurable (hZR_aem i)
  have hZ_int : ∀ i, Integrable (Z i) P := fun i ↦
    ((h_ident i).comp measurable_fst).symm.integrable_snd hZ
  have hR_ind_i : ∀ i, ∀ᵐ ω ∂P, R i ω ∈ ({0, 1} : Set ℝ) := fun i ↦ (h_ident i).symm.ae_snd
    (measurable_snd (MeasurableSet.insert (measurableSet_singleton (1 : ℝ)) 0)) hR_ind
  let Z' : Fin n → Ω → ℝ := fun i ↦ (hZ_int i).aestronglyMeasurable.mk (Z i)
  let R' : Fin n → Ω → ℝ := fun i ↦ (hR_aem i).mk (R i)
  have hZ'_eq : ∀ i, Z' i =ᵐ[P] Z i := fun i ↦ (hZ_int i).aestronglyMeasurable.ae_eq_mk.symm
  have hR'_eq : ∀ i, R' i =ᵐ[P] R i := fun i ↦ (hR_aem i).ae_eq_mk.symm
  have hZ'_meas : ∀ i, Measurable (Z' i) :=
    fun i ↦ (hZ_int i).aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hR'_meas : ∀ i, Measurable (R' i) := fun i ↦ (hR_aem i).measurable_mk
  have hZ'_int : ∀ i, Integrable (Z' i) P := fun i ↦ (hZ_int i).congr (hZ'_eq i).symm
  have hall_R'_ind : ∀ᵐ ω ∂P, ∀ i, R' i ω ∈ ({0, 1} : Set ℝ) := ae_all_iff.mpr fun i ↦ by
    filter_upwards [hR_ind_i i, hR'_eq i] with ω hω heq; rwa [heq]
  have hpair_eq : ∀ i, (fun ω ↦ (Z' i ω, R' i ω)) =ᵐ[P] (fun ω ↦ (Z i ω, R i ω)) := fun i ↦ by
    filter_upwards [hZ'_eq i, hR'_eq i] with ω hz hr; exact Prod.ext hz hr
  have h_ind' : iIndepFun (fun i ω ↦ (Z' i ω, R' i ω)) P := (iIndepFun_congr hpair_eq).mpr h_ind
  have h_ident' : ∀ i,
      IdentDistrib (fun ω ↦ (Z' i ω, R' i ω)) (fun ω ↦ (Z' 0 ω, R' 0 ω)) P P := fun i ↦
    ((IdentDistrib.of_ae_eq ((hZ'_meas i).prodMk (hR'_meas i)).aemeasurable
      (hpair_eq i)).trans (h_ident i)).trans (IdentDistrib.of_ae_eq (hZR_aem 0) (hpair_eq 0).symm)
  let E_pos : Set Ω := {ω | 0 < ∑ i : Fin n, R i ω}
  let E'_pos : Set Ω := {ω | 0 < ∑ i : Fin n, R' i ω}
  have hE_ae : E_pos =ᵐ[P] E'_pos := by
    filter_upwards [ae_all_iff.mpr hR'_eq] with ω hω
    simp [E_pos, E'_pos, hω]
  have h0_ae : {ω | R 0 ω = 1} =ᵐ[P] {ω | R' 0 ω = 1} := by
    filter_upwards [hR'_eq 0] with ω hω; simp [hω]
  have hest_ae : naiveCompleteCaseEst Z R =ᵐ[P] naiveCompleteCaseEst Z' R' := by
    filter_upwards [ae_all_iff.mpr hZ'_eq, ae_all_iff.mpr hR'_eq] with ω hz hr
    simp only [naiveCompleteCaseEst_apply, hz, hr]
  rw [cond_congr_ae hE_ae, cond_congr_ae h0_ae,
    integral_congr_ae (cond_absolutelyContinuous hest_ae),
    integral_congr_ae (cond_absolutelyContinuous (hZ'_eq 0).symm)]
  let nonemptySubsets : Finset (Finset (Fin n)) := Finset.univ.filter Finset.Nonempty
  have hE'_union_ae : E'_pos =ᵐ[P] ⋃ S ∈ nonemptySubsets, activeSet R' S := by
    filter_upwards [hall_R'_ind] with ω hω
    refine ⟨fun hpos_ω ↦ ?_, fun hU ↦ ?_⟩
    · let S : Finset (Fin n) := Finset.univ.filter fun i ↦ R' i ω = 1
      have hS_ne : S.Nonempty := by
        by_contra hS_empty; rw [Finset.not_nonempty_iff_eq_empty] at hS_empty
        have h0 : ∀ i : Fin n, R' i ω = 0 := fun i ↦ (hω i).resolve_right fun h1 ↦ by
          have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, Set.mem_singleton_iff.mp h1⟩
          rw [hS_empty] at hiS; simp at hiS
        simp [E'_pos, h0] at hpos_ω
      exact Set.mem_iUnion₂.mpr ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS_ne⟩,
        fun i hi ↦ (Finset.mem_filter.mp hi).2, fun i hi ↦ (hω i).resolve_right fun h1 ↦
          hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, Set.mem_singleton_iff.mp h1⟩)⟩
    · rcases Set.mem_iUnion₂.mp hU with ⟨S, hS_mem, hωA⟩
      change 0 < ∑ i : Fin n, R' i ω; rw [activeSet_sum_eq_card hωA]
      exact Nat.cast_pos.mpr (Finset.card_pos.mpr (Finset.mem_filter.mp hS_mem).2)
  let c : ℝ := ∫ ω, Z' 0 ω ∂(P[|{ω | R' 0 ω = 1}])
  have hP0_pos : 0 < P.real {ω | R' 0 ω = 1} := by rwa [measureReal_congr h0_ae.symm]
  have hc_mul : c * P.real {ω | R' 0 ω = 1} = ∫ ω in {ω | R' 0 ω = 1}, Z' 0 ω ∂P :=
    (mul_comm _ _).trans (probReal_mul_integral_cond (P := P) {ω | R' 0 ω = 1} (Z' 0))
  have hAS_est : ∀ S ∈ nonemptySubsets,
      ∫ ω in activeSet R' S, naiveCompleteCaseEst Z' R' ω ∂P = c * P.real (activeSet R' S) := by
    intro S hS_mem
    have hcard_pos : (S.card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.card_pos.mpr (Finset.mem_filter.mp hS_mem).2).ne'
    have hEqOn : Set.EqOn (naiveCompleteCaseEst Z' R')
        (fun ω ↦ (S.card : ℝ)⁻¹ * ∑ i ∈ S, Z' i ω) (activeSet R' S) := fun ω hω ↦ by
      simp only [naiveCompleteCaseEst_apply, activeSet_sum_mul_eq hω,
        activeSet_sum_eq_card hω, div_eq_inv_mul]
    rw [setIntegral_congr_fun (activeSet_measurable hR'_meas S) hEqOn, integral_const_mul,
      integral_finsetSum _ (fun i _ ↦ (hZ'_int i).integrableOn), Finset.sum_congr rfl fun i hi ↦
        activeSet_single_integral h_ind' h_ident' hZ'_meas hR'_meas hc_mul hi]
    simp [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hcard_pos]
  have hint_est_all := integrable_naiveCompleteCaseEst hZ'_meas hR'_meas hZ'_int hall_R'_ind
  have hsum_P : P.real E'_pos = ∑ S ∈ nonemptySubsets, P.real (activeSet R' S) := by
    rw [measureReal_congr hE'_union_ae, measureReal_def,
      measure_biUnion_finset ((activeSet_pairwise_disjoint R').set_pairwise _)
        fun S _ ↦ activeSet_measurable hR'_meas S,
      ENNReal.toReal_sum fun S _ ↦ measure_ne_top P (activeSet R' S)]; rfl
  have hint_E' : ∫ ω in E'_pos, naiveCompleteCaseEst Z' R' ω ∂P = c * P.real E'_pos := by
    rw [setIntegral_congr_set hE'_union_ae,
      integral_biUnion_finset nonemptySubsets (fun S _ ↦ activeSet_measurable hR'_meas S)
        ((activeSet_pairwise_disjoint R').set_pairwise _) (fun S _ ↦ hint_est_all.integrableOn),
      Finset.sum_congr rfl fun S hS ↦ hAS_est S hS, ← Finset.mul_sum, ← hsum_P]
  have hE'_pos_prob : 0 < P.real E'_pos := by
    have hsub_0 : {ω | R' 0 ω = 1} ∩ {ω | ∀ i, R' i ω ∈ ({0, 1} : Set ℝ)} ⊆ E'_pos := by
      rintro ω ⟨h0, hall⟩
      have hnn : ∀ i, 0 ≤ R' i ω := fun i ↦ by
        rcases hall i with h0' | h1'
        · linarith
        · linarith [Set.mem_singleton_iff.mp h1']
      calc (0 : ℝ) < 1 := zero_lt_one
        _ = R' 0 ω := h0.symm
        _ ≤ ∑ i : Fin n, R' i ω := Finset.single_le_sum (fun i _ ↦ hnn i) (Finset.mem_univ 0)
    have hprob_inter : P.real ({ω | R' 0 ω = 1} ∩ {ω | ∀ i, R' i ω ∈ ({0, 1} : Set ℝ)}) =
        P.real {ω | R' 0 ω = 1} := measureReal_congr (by
      filter_upwards [hall_R'_ind] with ω hω; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hω⟩⟩)
    calc 0 < P.real {ω | R' 0 ω = 1} := hP0_pos
      _ = P.real ({ω | R' 0 ω = 1} ∩ {ω | ∀ i, R' i ω ∈ ({0, 1} : Set ℝ)}) := hprob_inter.symm
      _ ≤ P.real E'_pos := measureReal_mono hsub_0
  have hcond_E'_eq := probReal_mul_integral_cond (P := P) E'_pos (naiveCompleteCaseEst Z' R')
  rw [hint_E', mul_comm c (P.real E'_pos)] at hcond_E'_eq
  exact mul_left_cancel₀ hE'_pos_prob.ne' hcond_E'_eq

/-- Exact finite-sample bias formula for the naive complete-case estimator:
`∫ ω, naiveCompleteCaseEst Z R ω ∂(P[|{ω | 0 < ∑ i, R i ω}]) - ∫ ω, Z 0 ω ∂P =
cov[Z 0, R 0; P] / P.real {ω | R 0 ω = 1}`. -/
theorem naiveCompleteCaseEst_bias_eq {n : ℕ} [NeZero n] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z R : Fin n → Ω → ℝ}
    (h_ind : iIndepFun (fun i ω ↦ (Z i ω, R i ω)) P)
    (h_ident : ∀ i, IdentDistrib (fun ω ↦ (Z i ω, R i ω)) (fun ω ↦ (Z 0 ω, R 0 ω)) P P)
    (hZ : Integrable (Z 0) P) (hR_ind : ∀ᵐ ω ∂P, R 0 ω ∈ ({0, 1} : Set ℝ))
    (hR_pos : 0 < P.real {ω | R 0 ω = 1}) :
    ∫ ω, naiveCompleteCaseEst Z R ω ∂(P[|{ω | 0 < ∑ i : Fin n, R i ω}]) -
        ∫ ω, Z 0 ω ∂P =
      cov[Z 0, R 0; P] / P.real {ω | R 0 ω = 1} := by
  have hR0_aem : AEMeasurable (R 0) P :=
    measurable_snd.comp_aemeasurable (h_ident 0).aemeasurable_fst
  have hER0 : ∫ ω, R 0 ω ∂P = P.real {ω | R 0 ω = 1} :=
    integral_indicator_eq_probReal_one hR0_aem hR_ind
  rw [integral_cond_naiveCompleteCaseEst h_ind h_ident hZ hR_ind hR_pos,
    integral_cond_sub_integral_eq_cov_div hZ hR0_aem hR_ind (hER0 ▸ hR_pos), hER0]

/-- When `cov[Z 0, R 0; P] > 0`, the conditional expectation of the naive complete-case
estimator on `{0 < ∑ i, R_i}` is strictly larger than `∫ ω, Z 0 ω ∂P`. -/
theorem naiveCompleteCaseEst_bias_pos {n : ℕ} [NeZero n] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z R : Fin n → Ω → ℝ}
    (h_ind : iIndepFun (fun i ω ↦ (Z i ω, R i ω)) P)
    (h_ident : ∀ i, IdentDistrib (fun ω ↦ (Z i ω, R i ω)) (fun ω ↦ (Z 0 ω, R 0 ω)) P P)
    (hZ : Integrable (Z 0) P) (hR_ind : ∀ᵐ ω ∂P, R 0 ω ∈ ({0, 1} : Set ℝ))
    (hR_pos : 0 < P.real {ω | R 0 ω = 1}) (hcov : 0 < cov[Z 0, R 0; P]) :
    ∫ ω, Z 0 ω ∂P <
      ∫ ω, naiveCompleteCaseEst Z R ω ∂(P[|{ω | 0 < ∑ i : Fin n, R i ω}]) := by
  have hbias := naiveCompleteCaseEst_bias_eq h_ind h_ident hZ hR_ind hR_pos
  linarith [div_pos hcov hR_pos]

end CompleteCaseBias

/-! ### Section 4.1: Convexity of mixing classes, second derivative, and Lemma 1 -/

section LemmaMain

variable {Θ 𝒴 : Type*} [MeasurableSpace Θ]

/-- A set of measures `𝒢 : Set (Measure Θ)` is measure-convex if it is closed under convex
combinations `(a : ℝ≥0∞) • G₀ + (b : ℝ≥0∞) • G₁` with `a + b = 1` in `ℝ≥0`. -/
def IsMeasureConvex (𝒢 : Set (Measure Θ)) : Prop :=
  ∀ ⦃G₀ G₁ : Measure Θ⦄, G₀ ∈ 𝒢 → G₁ ∈ 𝒢 →
    ∀ ⦃a b : ℝ≥0⦄, a + b = 1 → ((a : ℝ≥0∞) • G₀ + (b : ℝ≥0∞) • G₁) ∈ 𝒢

/-- Explicit equational unfolding of `IsMeasureConvex`. -/
lemma isMeasureConvex_def (𝒢 : Set (Measure Θ)) :
    IsMeasureConvex 𝒢 =
      (∀ ⦃G₀ G₁ : Measure Θ⦄, G₀ ∈ 𝒢 → G₁ ∈ 𝒢 →
        ∀ ⦃a b : ℝ≥0⦄, a + b = 1 → ((a : ℝ≥0∞) • G₀ + (b : ℝ≥0∞) • G₁) ∈ 𝒢) := rfl

@[simp, grind =]
lemma isMeasureConvex_iff (𝒢 : Set (Measure Θ)) :
    IsMeasureConvex 𝒢 ↔
      ∀ ⦃G₀ G₁ : Measure Θ⦄, G₀ ∈ 𝒢 → G₁ ∈ 𝒢 →
        ∀ ⦃a b : ℝ≥0⦄, a + b = 1 → ((a : ℝ≥0∞) • G₀ + (b : ℝ≥0∞) • G₁) ∈ 𝒢 := Iff.rfl

/-- Measure-convex sets are closed under `ENNReal.ofReal (1 - t) • G₀ + ENNReal.ofReal t • G₁`
for `t ∈ [0, 1]`. -/
lemma IsMeasureConvex.ofReal_convexComb_mem {𝒢 : Set (Measure Θ)} (h𝒢 : IsMeasureConvex 𝒢)
    {G₀ G₁ : Measure Θ} (hG₀ : G₀ ∈ 𝒢) (hG₁ : G₁ ∈ 𝒢) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    (ENNReal.ofReal (1 - t) • G₀ + ENNReal.ofReal t • G₁) ∈ 𝒢 := by
  let a : ℝ≥0 := ⟨1 - t, sub_nonneg.mpr ht₁⟩
  let b : ℝ≥0 := ⟨t, ht₀⟩
  have hab : a + b = 1 := by ext; change (1 - t) + t = 1; ring
  rw [ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr ht₁), ENNReal.ofReal_eq_coe_nnreal ht₀]
  exact h𝒢 hG₀ hG₁ hab

/-- The nonparametric class `{G : Measure Θ | IsProbabilityMeasure G}` of all probability
measures on `Θ` is measure-convex. -/
theorem isMeasureConvex_setOf_isProbabilityMeasure :
    IsMeasureConvex {G : Measure Θ | IsProbabilityMeasure G} := by
  intro G₀ G₁ hG₀ hG₁ a b hab
  have : IsProbabilityMeasure G₀ := hG₀
  have : IsProbabilityMeasure G₁ := hG₁
  have hab' : (a : ℝ≥0∞) + (b : ℝ≥0∞) = 1 := by rw [← ENNReal.coe_add, hab, ENNReal.coe_one]
  exact TauCeti.MeasureTheory.isProbabilityMeasure_smul_add_smul hab' G₀ G₁

private lemma hasDerivAt_convex_density (a b t : ℝ) :
    HasDerivAt (fun s ↦ (1 - s) * a + s * b) (b - a) t := by
  have h1 : HasDerivAt (fun s ↦ (1 - s) * a) (-a) t := by
    simpa using ((hasDerivAt_id t).const_sub 1).mul_const a
  have h2 : HasDerivAt (fun s ↦ s * b) b t := by simpa using (hasDerivAt_id t).mul_const b
  convert h1.add h2 using 1; ring

/-- First derivative of `t ↦ sampleLogLik f Y (ENNReal.ofReal (1 - t) • G₀ + ENNReal.ofReal t • G₁)`
at any `t ∈ (0, 1)`. -/
theorem hasDerivAt_sampleLogLik_convexComb {n : ℕ} {f : Θ → 𝒴 → ℝ} {Y : Fin n → 𝒴}
    {G₀ G₁ : Measure Θ} (hpos₀ : ∀ i, 0 < mixtureDensity f G₀ (Y i))
    (hnn₁ : ∀ i, 0 ≤ mixtureDensity f G₁ (Y i))
    (h₀ : ∀ i, Integrable (fun θ ↦ f θ (Y i)) G₀)
    (h₁ : ∀ i, Integrable (fun θ ↦ f θ (Y i)) G₁)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt
      (fun s ↦ sampleLogLik f Y (ENNReal.ofReal (1 - s) • G₀ + ENNReal.ofReal s • G₁))
      (∑ i : Fin n, (mixtureDensity f G₁ (Y i) - mixtureDensity f G₀ (Y i)) /
        ((1 - t) * mixtureDensity f G₀ (Y i) + t * mixtureDensity f G₁ (Y i))) t := by
  let a : Fin n → ℝ := fun i ↦ mixtureDensity f G₀ (Y i)
  let b : Fin n → ℝ := fun i ↦ mixtureDensity f G₁ (Y i)
  let ψ : ℝ → ℝ := fun s ↦ ∑ i : Fin n, Real.log ((1 - s) * a i + s * b i)
  have h_eq :
      (fun s ↦ sampleLogLik f Y (ENNReal.ofReal (1 - s) • G₀ + ENNReal.ofReal s • G₁)) =ᶠ[𝓝 t]
        ψ := by
    refine Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦ ?_
    simp only [sampleLogLik_apply, ψ]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [mixtureDensity_convex_comb hs.1.le hs.2.le (h₀ i) (h₁ i)]
  refine HasDerivAt.congr_of_eventuallyEq (HasDerivAt.fun_sum fun i _ ↦ ?_) h_eq
  have hden_pos : 0 < (1 - t) * a i + t * b i := by
    linarith [mul_pos (sub_pos.mpr ht.2) (hpos₀ i), mul_nonneg ht.1.le (hnn₁ i)]
  exact (hasDerivAt_convex_density (a i) (b i) t).log hden_pos.ne'

/-- Derivative of the first derivative along `ENNReal.ofReal (1 - t) • G₀ + ENNReal.ofReal t • G₁`
for `t ∈ (0, 1)`. -/
theorem hasDerivAt_deriv_sampleLogLik_convexComb {n : ℕ} {f : Θ → 𝒴 → ℝ} {Y : Fin n → 𝒴}
    {G₀ G₁ : Measure Θ} (hpos₀ : ∀ i, 0 < mixtureDensity f G₀ (Y i))
    (hnn₁ : ∀ i, 0 ≤ mixtureDensity f G₁ (Y i))
    (h₀ : ∀ i, Integrable (fun θ ↦ f θ (Y i)) G₀)
    (h₁ : ∀ i, Integrable (fun θ ↦ f θ (Y i)) G₁)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt
      (deriv (fun s ↦ sampleLogLik f Y (ENNReal.ofReal (1 - s) • G₀ + ENNReal.ofReal s • G₁)))
      (-∑ i : Fin n, ((mixtureDensity f G₁ (Y i) - mixtureDensity f G₀ (Y i)) /
        ((1 - t) * mixtureDensity f G₀ (Y i) + t * mixtureDensity f G₁ (Y i))) ^ 2) t := by
  let a : Fin n → ℝ := fun i ↦ mixtureDensity f G₀ (Y i)
  let b : Fin n → ℝ := fun i ↦ mixtureDensity f G₁ (Y i)
  let dφ : ℝ → ℝ := fun s ↦ ∑ i : Fin n, (b i - a i) / ((1 - s) * a i + s * b i)
  have h_eq : deriv
      (fun s ↦ sampleLogLik f Y (ENNReal.ofReal (1 - s) • G₀ + ENNReal.ofReal s • G₁)) =ᶠ[𝓝 t]
      dφ := Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦
    (hasDerivAt_sampleLogLik_convexComb hpos₀ hnn₁ h₀ h₁ hs).deriv
  refine HasDerivAt.congr_of_eventuallyEq ?_ h_eq
  rw [← Finset.sum_neg_distrib]; refine HasDerivAt.fun_sum fun i _ ↦ ?_
  have hden_pos : 0 < (1 - t) * a i + t * b i := by
    linarith [mul_pos (sub_pos.mpr ht.2) (hpos₀ i), mul_nonneg ht.1.le (hnn₁ i)]
  have hdiv := (hasDerivAt_const t (b i - a i)).div (hasDerivAt_convex_density (a i) (b i) t)
    hden_pos.ne'
  dsimp only [a, b] at hdiv ⊢; convert hdiv using 1; field_simp [hden_pos.ne']; ring

/-- Exact second-derivative formula from Section 4.1 along the convex mixture
`ENNReal.ofReal (1 - t) • G₀ + ENNReal.ofReal t • G₁` for `t ∈ (0, 1)`. -/
theorem secondDeriv_sampleLogLik_convexComb {n : ℕ} {f : Θ → 𝒴 → ℝ} {Y : Fin n → 𝒴}
    {G₀ G₁ : Measure Θ} (hpos₀ : ∀ i, 0 < mixtureDensity f G₀ (Y i))
    (hnn₁ : ∀ i, 0 ≤ mixtureDensity f G₁ (Y i))
    (h₀ : ∀ i, Integrable (fun θ ↦ f θ (Y i)) G₀)
    (h₁ : ∀ i, Integrable (fun θ ↦ f θ (Y i)) G₁)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (deriv (fun s ↦
        sampleLogLik f Y (ENNReal.ofReal (1 - s) • G₀ + ENNReal.ofReal s • G₁))) t =
      -∑ i : Fin n, ((mixtureDensity f G₁ (Y i) - mixtureDensity f G₀ (Y i)) /
        ((1 - t) * mixtureDensity f G₀ (Y i) + t * mixtureDensity f G₁ (Y i))) ^ 2 :=
  (hasDerivAt_deriv_sampleLogLik_convexComb hpos₀ hnn₁ h₀ h₁ ht).deriv

/-- **Lemma 1 (`lem:main`)**: over a measure-convex class `𝒢`, any two SPMLEs `G₀` and `G₁` with
strictly positive sample likelihood induce the exact same fitted mixture density at every sample
observation `Y i`. -/
theorem mixtureDensity_eq_of_isSPMLE {n : ℕ} {𝒢 : Set (Measure Θ)} {f : Θ → 𝒴 → ℝ}
    {Y : Fin n → 𝒴} {G₀ G₁ : Measure Θ} (h𝒢 : IsMeasureConvex 𝒢) (hG₀ : IsSPMLE 𝒢 f Y G₀)
    (hG₁ : IsSPMLE 𝒢 f Y G₁) (hpos : 0 < sampleLik f Y G₀)
    (h₀ : ∀ i, Integrable (fun θ ↦ f θ (Y i)) G₀) (h₁ : ∀ i, Integrable (fun θ ↦ f θ (Y i)) G₁)
    (i : Fin n) : mixtureDensity f G₀ (Y i) = mixtureDensity f G₁ (Y i) := by
  have hpos₀ : ∀ j, 0 < mixtureDensity f G₀ (Y j) := forall_pos_of_pos_sampleLik hG₀.2.1 hpos
  have hlik_eq : sampleLik f Y G₀ = sampleLik f Y G₁ :=
    le_antisymm (hG₁.2.2 G₀ hG₀.1 hG₀.2.1) (hG₀.2.2 G₁ hG₁.1 hG₁.2.1)
  have hpos₁ : ∀ j, 0 < mixtureDensity f G₁ (Y j) :=
    forall_pos_of_pos_sampleLik hG₁.2.1 (hlik_eq ▸ hpos)
  let half : ℝ≥0 := ⟨1 / 2, by norm_num⟩
  let Gmid : Measure Θ := (half : ℝ≥0∞) • G₀ + (half : ℝ≥0∞) • G₁
  have hhalf_sum : half + half = 1 := NNReal.eq (by change (1 / 2 : ℝ) + 1 / 2 = 1; norm_num)
  have hGmid_mem : Gmid ∈ 𝒢 := h𝒢 hG₀.1 hG₁.1 hhalf_sum
  have hhalf_coe : (half : ℝ) = 1 / 2 := rfl
  have hGmid_dens : ∀ j, mixtureDensity f Gmid (Y j) =
      (1 / 2 : ℝ) * mixtureDensity f G₀ (Y j) + (1 / 2 : ℝ) * mixtureDensity f G₁ (Y j) :=
    fun j ↦ by rw [mixtureDensity_convex_comb_nnreal half half (h₀ j) (h₁ j), hhalf_coe]
  have hGmid_pos : ∀ j, 0 < mixtureDensity f Gmid (Y j) := fun j ↦ by
    rw [hGmid_dens j]; linarith [hpos₀ j, hpos₁ j]
  have hmax_mid : sampleLogLik f Y Gmid ≤ sampleLogLik f Y G₀ :=
    (isSPMLE_iff_sampleLogLik hpos₀).mp hG₀ |>.2 Gmid hGmid_mem hGmid_pos
  have hlog_eq : sampleLogLik f Y G₀ = sampleLogLik f Y G₁ := by
    rw [← log_sampleLik_eq_sampleLogLik hpos₀, ← log_sampleLik_eq_sampleLogLik hpos₁, hlik_eq]
  have hconc : ∀ j, (1 / 2 : ℝ) * Real.log (mixtureDensity f G₀ (Y j)) +
      (1 / 2 : ℝ) * Real.log (mixtureDensity f G₁ (Y j)) ≤
      Real.log (mixtureDensity f Gmid (Y j)) := fun j ↦ by
    rw [hGmid_dens j]
    exact strictConcaveOn_log_Ioi.concaveOn.2 (hpos₀ j) (hpos₁ j) (by norm_num)
      (by norm_num) (by norm_num)
  by_contra hne
  have hstrict : (1 / 2 : ℝ) * Real.log (mixtureDensity f G₀ (Y i)) +
      (1 / 2 : ℝ) * Real.log (mixtureDensity f G₁ (Y i)) <
      Real.log (mixtureDensity f Gmid (Y i)) := by
    rw [hGmid_dens i]
    exact strictConcaveOn_log_Ioi.2 (hpos₀ i) (hpos₁ i) hne (by norm_num) (by norm_num)
      (by norm_num)
  have hsum_lt : (1 / 2 : ℝ) * sampleLogLik f Y G₀ + (1 / 2 : ℝ) * sampleLogLik f Y G₁ <
      sampleLogLik f Y Gmid := by
    have hsum : ∑ j : Fin n, ((1 / 2 : ℝ) * Real.log (mixtureDensity f G₀ (Y j)) +
        (1 / 2 : ℝ) * Real.log (mixtureDensity f G₁ (Y j))) <
        ∑ j : Fin n, Real.log (mixtureDensity f Gmid (Y j)) :=
      Finset.sum_lt_sum (fun j _ ↦ hconc j) ⟨i, Finset.mem_univ i, hstrict⟩
    simpa only [sampleLogLik_apply, Finset.sum_add_distrib, ← Finset.mul_sum] using hsum
  linarith

/-- Specialization of `mixtureDensity_eq_of_isSPMLE` to the nonparametric class of all
probability measures. -/
theorem mixtureDensity_eq_of_isSPMLE_prob {n : ℕ} {f : Θ → 𝒴 → ℝ} {Y : Fin n → 𝒴}
    {G₀ G₁ : Measure Θ} (hG₀ : IsSPMLE {G : Measure Θ | IsProbabilityMeasure G} f Y G₀)
    (hG₁ : IsSPMLE {G : Measure Θ | IsProbabilityMeasure G} f Y G₁) (hpos : 0 < sampleLik f Y G₀)
    (h₀ : ∀ i, Integrable (fun θ ↦ f θ (Y i)) G₀) (h₁ : ∀ i, Integrable (fun θ ↦ f θ (Y i)) G₁)
    (i : Fin n) : mixtureDensity f G₀ (Y i) = mixtureDensity f G₁ (Y i) :=
  mixtureDensity_eq_of_isSPMLE isMeasureConvex_setOf_isProbabilityMeasure hG₀ hG₁ hpos h₀ h₁ i

/-- Any convex combination of two positive-likelihood SPMLEs over a measure-convex class `𝒢`
is itself an SPMLE. -/
theorem isSPMLE_convexComb {n : ℕ} {𝒢 : Set (Measure Θ)} {f : Θ → 𝒴 → ℝ}
    {Y : Fin n → 𝒴} {G₀ G₁ : Measure Θ} (h𝒢 : IsMeasureConvex 𝒢) (hG₀ : IsSPMLE 𝒢 f Y G₀)
    (hG₁ : IsSPMLE 𝒢 f Y G₁) (hpos : 0 < sampleLik f Y G₀)
    (h₀ : ∀ i, Integrable (fun θ ↦ f θ (Y i)) G₀) (h₁ : ∀ i, Integrable (fun θ ↦ f θ (Y i)) G₁)
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    IsSPMLE 𝒢 f Y (ENNReal.ofReal (1 - t) • G₀ + ENNReal.ofReal t • G₁) := by
  have heq : ∀ i, mixtureDensity f (ENNReal.ofReal (1 - t) • G₀ + ENNReal.ofReal t • G₁) (Y i) =
      mixtureDensity f G₀ (Y i) := fun i ↦ by
    rw [mixtureDensity_convex_comb ht₀ ht₁ (h₀ i) (h₁ i),
      ← mixtureDensity_eq_of_isSPMLE h𝒢 hG₀ hG₁ hpos h₀ h₁ i]; ring
  refine ⟨h𝒢.ofReal_convexComb_mem hG₀.1 hG₁.1 ht₀ ht₁, fun i ↦ ?_, fun G hG hGnn ↦ ?_⟩
  · rw [heq i]; exact hG₀.2.1 i
  · have hlik : sampleLik f Y (ENNReal.ofReal (1 - t) • G₀ + ENNReal.ofReal t • G₁) =
        sampleLik f Y G₀ := by simp only [sampleLik_apply, heq]
    rw [hlik]; exact hG₀.2.2 G hG hGnn

end LemmaMain


end Papers.arxiv_2607_07516
