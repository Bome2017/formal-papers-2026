module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Saco, "Fixed-Horizon
   Self-Normalized Inference for Adaptive Experiments via Martingale AIPW/DML with Logged
   Propensities", arXiv:2602.15559 (v1), https://arxiv.org/abs/2602.15559. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_15559.Feasibility
public import PaperLib.Probability.CentralLimitTheorem.SelfNormalized

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Studentized Martingale CLT, Wald Confidence Intervals, and Design A Witness

This module formalizes the logging-audit martingale difference property (`rem:logging_audit`),
Step 2 studentization and Wald confidence interval asymptotics (`app:proof_studentized`), the
repaired studentized fixed-horizon CLT (`thm:studentized`, `\eqref{eq:studentized_clt_q}`,
`\eqref{eq:studentized_clt}`, `\eqref{eq:sehat}`, `\eqref{eq:ci}`) in both nested-filtration
random-variance form and conditional-stabilization varying-space form, and a concrete Design A
random-variance non-vacuity witness (`sec:sim_A`) from Gabriel Saco, *Fixed-Horizon
Self-Normalized Inference for Adaptive Experiments via Martingale AIPW/DML with Logged
Propensities* (`arXiv:2602.15559v1`), under standard Lean axioms.

## Main declarations

* `condExp_trtIndReal_sub_pi_ae_eq_zero`, `isMartingaleDiffArray_trtIndReal_sub_pi`: logging-audit
  martingale difference property for `A_t - π_t` (`rem:logging_audit`).
* `tendstoInDistribution_studentized_of_selfNorm`: Step-2 studentization from `S_𝒯 / √Q_𝒯 ⇒ N(0,1)`
  to `S_𝒯 / √((|𝒯|-1)V̂)`, `√|𝒯|(θ̂ - θ_0)/√V̂`, `(θ̂ - θ_0)/SÊ`, and Wald CI coverage.
* `tendstoInDistribution_scoreSum_div_sqrt_realizedQuadVar_of_nested`,
  `tendstoInDistribution_studentized_of_nested`,
  `tendstoInDistribution_studentized_of_nested_dataFiltration`: nested-filtration random-variance
  form of repaired `thm:studentized`.
* `tendstoInDistribution_scoreSum_div_sqrt_realizedQuadVar_of_condStab`,
  `tendstoInDistribution_studentized_of_condStab`: conditional-stabilization varying-space form of
  repaired `thm:studentized`.
* `exists_designA_randomVar_studentized_witness`: non-vacuity witness on `ℕ → Fin 3 → ℝ`
  instantiating Design A (`sec:sim_A`) with genuinely random `v ∈ {20, 112/3}` (`P₀{v = 20} =
  P₀{v = 112/3} = 1/2`), failing deterministic `IsVarStabilized` yet satisfying all standing
  assumptions and CLT / Wald CI conclusions.

## Source correspondence

Formalizes `manuscript3.tex` (`arXiv:2602.15559v1`):
* `\label{rem:logging_audit}`: `condExp_trtIndReal_sub_pi_ae_eq_zero`,
  `isMartingaleDiffArray_trtIndReal_sub_pi`.
* `\label{thm:studentized}`, `\eqref{eq:studentized_clt_q}`, `\eqref{eq:studentized_clt}`,
  `\eqref{eq:sehat}`, `\eqref{eq:ci}`, `\label{app:proof_studentized}`:
  `tendstoInDistribution_studentized_of_selfNorm`,
  `tendstoInDistribution_scoreSum_div_sqrt_realizedQuadVar_of_nested`,
  `tendstoInDistribution_studentized_of_nested`,
  `tendstoInDistribution_scoreSum_div_sqrt_realizedQuadVar_of_condStab`,
  `tendstoInDistribution_studentized_of_condStab`.
* `\label{sec:sim_A}`: `exists_designA_randomVar_studentized_witness`.

## Formalization notes

In `thm:studentized` (`manuscript3.tex:801-814`) and `thm:selfnorm` (`manuscript3.tex:1204-1216`),
when the predictable quadratic variation limit `v` is genuinely random across replications, the
unqualified theorem requires either nested row filtrations (`ℱ_n ≤ ℱ_{n+1}`) or conditional
stabilization relative to an `ℱ_{n,0}`-measurable random scale `σ_n`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2602_15559

/-! ### Logging-Audit Martingale Difference Sequence (`rem:logging_audit`) -/

section LoggingAuditMDS

/-- Under logging integrity, the treatment-minus-propensity residual `1_{A_t = 1} - π_t` has zero
conditional expectation given both `𝒢_t` and `ℱ_{t-1}` for every scored unit `t ∈ 𝒯`. -/
theorem condExp_trtIndReal_sub_pi_ae_eq_zero {Ω 𝒳 : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace 𝒳] (ℱ : Filtration ℕ mΩ) {X : ℕ → Ω → 𝒳} {A : ℕ → Ω → Bool}
    {pi : ℕ → Ω → ℝ} {P : Measure Ω} [IsFiniteMeasure P] {Tset : Finset ℕ} {t : ℕ}
    (ht : t ∈ Tset) (hXt : Measurable (X t)) (hAt : Measurable (A t))
    (hpit : Measurable (pi t)) (hLog : IsLoggingIntegrity ℱ X A pi P Tset) :
    P[fun ω ↦ trtIndReal (A t) ω - pi t ω | preTreatSigma ℱ X pi t] =ᵐ[P] 0 ∧
      P[fun ω ↦ trtIndReal (A t) ω - pi t ω | ℱ (t - 1)] =ᵐ[P] 0 := by
  have hG_le : preTreatSigma ℱ X pi t ≤ mΩ := preTreatSigma_le ℱ hXt hpit
  obtain ⟨hpi_G, hpi_open, hprop⟩ := (isLoggingIntegrity_iff ..).mp hLog t ht
  have hind_int : Integrable (trtIndReal (A t)) P := by
    rw [trtIndReal_def]
    exact (integrable_const (1 : ℝ)).indicator (hAt (measurableSet_singleton true))
  have hpi_int : Integrable (pi t) P :=
    Integrable.of_mem_Icc 0 1 hpit.aemeasurable (hpi_open.mono fun _ h ↦ ⟨h.1.le, h.2.le⟩)
  have hG : P[fun ω ↦ trtIndReal (A t) ω - pi t ω | preTreatSigma ℱ X pi t] =ᵐ[P] 0 := by
    refine (condExp_sub hind_int hpi_int (preTreatSigma ℱ X pi t)).trans ?_
    have h1 : P[trtIndReal (A t) | preTreatSigma ℱ X pi t] =ᵐ[P] pi t := by
      simpa only [trtIndReal_def, ← propensityScore_def] using hprop
    have h2 : P[pi t | preTreatSigma ℱ X pi t] = pi t :=
      condExp_of_stronglyMeasurable hG_le hpi_G.stronglyMeasurable hpi_int
    filter_upwards [h1] with ω hω1
    simp only [Pi.sub_apply, Pi.zero_apply]
    rw [hω1, congrFun h2 ω, sub_self]
  refine ⟨hG, ?_⟩
  exact (condExp_condExp_of_le (filtration_pred_le_preTreatSigma ℱ X pi t) hG_le).symm.trans
    ((condExp_congr_ae hG).trans (by rw [condExp_zero]))

/-- Under a deterministic scored set, logging integrity, and time-`t` adaptedness of `A_t` and
`π_t`, the zero-padded residual array `1_{j+1 ∈ 𝒯_n} (1_{A_{n,j+1}=1} - π_{n,j+1})` is a
square-integrable martingale difference array (`rem:logging_audit`). -/
theorem isMartingaleDiffArray_trtIndReal_sub_pi {Ωs : ℕ → Type*} {𝒳 : Type*}
    [mΩs : ∀ n, MeasurableSpace (Ωs n)] [MeasurableSpace 𝒳]
    {ℱn : (n : ℕ) → Filtration ℕ (mΩs n)} {Xn : (n : ℕ) → ℕ → Ωs n → 𝒳}
    {An : (n : ℕ) → ℕ → Ωs n → Bool} {pin : (n : ℕ) → ℕ → Ωs n → ℝ}
    {Pn : (n : ℕ) → Measure (Ωs n)} [∀ n, IsFiniteMeasure (Pn n)]
    {Tn : ℕ → Finset ℕ} {hn : ℕ → ℕ} (_hDet : IsDeterministicScoredSet Tn hn)
    (hXn : ∀ n, ∀ t ∈ Tn n, Measurable (Xn n t))
    (hLog : ∀ n, IsLoggingIntegrity (ℱn n) (Xn n) (An n) (pin n) (Pn n) (Tn n))
    (hAdapt : ∀ n, ∀ t ∈ Tn n, Measurable[ℱn n t] (An n t) ∧ Measurable[ℱn n t] (pin n t)) :
    IsMartingaleDiffArray
      (fun n j ω ↦ if j + 1 ∈ Tn n then trtIndReal (An n (j + 1)) ω - pin n (j + 1) ω else 0)
      ℱn hn Pn := by
  rw [isMartingaleDiffArray_iff]
  intro n j _
  by_cases hjT : j + 1 ∈ Tn n
  · simp only [hjT, ↓reduceIte]
    obtain ⟨hAt_m, hpit_m⟩ := hAdapt n (j + 1) hjT
    have hAt : Measurable (An n (j + 1)) := hAt_m.mono ((ℱn n).le (j + 1)) le_rfl
    have hpit : Measurable (pin n (j + 1)) := hpit_m.mono ((ℱn n).le (j + 1)) le_rfl
    have hsm : StronglyMeasurable[ℱn n (j + 1)]
        (fun ω ↦ trtIndReal (An n (j + 1)) ω - pin n (j + 1) ω) := by
      have hind_sm : StronglyMeasurable[ℱn n (j + 1)] (trtIndReal (An n (j + 1))) := by
        rw [trtIndReal_def]
        exact stronglyMeasurable_const.indicator (hAt_m (measurableSet_singleton true))
      exact hind_sm.sub hpit_m.stronglyMeasurable
    obtain ⟨_, hpi_open, _⟩ := (isLoggingIntegrity_iff ..).mp (hLog n) (j + 1) hjT
    have hmem : MemLp (fun ω ↦ trtIndReal (An n (j + 1)) ω - pin n (j + 1) ω) 2 (Pn n) := by
      refine MemLp.of_bound (hsm.mono ((ℱn n).le (j + 1))).aestronglyMeasurable 1 ?_
      filter_upwards [hpi_open] with ω hpiω
      rw [Real.norm_eq_abs, abs_le]
      cases hAω : An n (j + 1) ω
      · rw [trtIndReal_eq_false hAω]; constructor <;> linarith [hpiω.1, hpiω.2]
      · rw [trtIndReal_eq_true hAω]; constructor <;> linarith [hpiω.1, hpiω.2]
    have hce := (condExp_trtIndReal_sub_pi_ae_eq_zero (ℱn n) hjT (hXn n (j + 1) hjT) hAt hpit
      (hLog n)).2
    simp only [Nat.add_sub_cancel] at hce
    exact ⟨hsm, hmem, hmem.integrable one_le_two, hce⟩
  · simp only [hjT, ↓reduceIte]
    exact ⟨stronglyMeasurable_const, MemLp.zero, integrable_zero _ _ _, by
      change (Pn n)[(0 : Ωs n → ℝ) | ℱn n j] =ᵐ[Pn n] 0; rw [condExp_zero]⟩

end LoggingAuditMDS

/-! ### Shared Step-2 Studentization and Wald CI (`app:proof_studentized` Step 2) -/

section Step2Studentization

private lemma aemeasurable_ateEst {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Tset : Finset ℕ} {φ : ℕ → Ω → ℝ} (hφ : ∀ t ∈ Tset, AEMeasurable (φ t) P) :
    AEMeasurable (ateEst Tset φ) P := by
  rw [ateEst_def]; exact aemeasurable_const.mul (Finset.aemeasurable_fun_sum Tset hφ)

private lemma aemeasurable_sampleVarEst {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Tset : Finset ℕ} {φ : ℕ → Ω → ℝ} (hφ : ∀ t ∈ Tset, AEMeasurable (φ t) P) :
    AEMeasurable (sampleVarEst Tset φ) P := by
  rw [sampleVarEst_def]; have hate := aemeasurable_ateEst hφ
  exact aemeasurable_const.mul
    (Finset.aemeasurable_fun_sum Tset fun t ht ↦ ((hφ t ht).sub hate).pow_const 2)

private lemma aemeasurable_scoreSum_centered {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Tset : Finset ℕ} {φ : ℕ → Ω → ℝ} (θ0 : ℝ) (hφ : ∀ t ∈ Tset, AEMeasurable (φ t) P) :
    AEMeasurable (scoreSum Tset (centeredScore φ θ0)) P := by
  rw [scoreSum_def]
  exact Finset.aemeasurable_fun_sum Tset fun t ht ↦ by
    rw [centeredScore_def]; exact (hφ t ht).sub aemeasurable_const

private lemma aemeasurable_realizedQuadVar_centered {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Tset : Finset ℕ} {φ : ℕ → Ω → ℝ} (θ0 : ℝ) (hφ : ∀ t ∈ Tset, AEMeasurable (φ t) P) :
    AEMeasurable (realizedQuadVar Tset (centeredScore φ θ0)) P := by
  rw [realizedQuadVar_def]
  exact Finset.aemeasurable_fun_sum Tset fun t ht ↦ by
    rw [centeredScore_def]; exact ((hφ t ht).sub aemeasurable_const).pow_const 2

private lemma sampleVarEst_nonneg_of_two_le {Ω : Type*} {Tset : Finset ℕ} {φ : ℕ → Ω → ℝ}
    (hT : 2 ≤ Tset.card) (ω : Ω) : 0 ≤ sampleVarEst Tset φ ω := by
  rw [sampleVarEst_apply]
  have : (2 : ℝ) ≤ Tset.card := by exact_mod_cast hT
  exact mul_nonneg (inv_nonneg.mpr (by linarith)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private lemma tendsto_prob_le_of_gt {Ωs : ℕ → Type*} [∀ n, MeasurableSpace (Ωs n)]
    {Pn : (n : ℕ) → Measure (Ωs n)} [∀ n, IsProbabilityMeasure (Pn n)]
    {f : (n : ℕ) → Ωs n → ℝ} {c p : ℝ} (hf : ∀ n, AEMeasurable (f n) (Pn n))
    (hgt : Tendsto (fun n ↦ (Pn n).real {ω | c < f n ω}) atTop (𝓝 p)) :
    Tendsto (fun n ↦ (Pn n).real {ω | f n ω ≤ c}) atTop (𝓝 (1 - p)) := by
  refine ((tendsto_const_nhds (x := (1 : ℝ))).sub hgt).congr fun n ↦ ?_
  rw [show {ω | f n ω ≤ c} = {ω | c < f n ω}ᶜ by ext ω; simp [not_lt],
    probReal_compl_eq_one_sub₀ (nullMeasurableSet_lt aemeasurable_const (hf n))]

private lemma tendstoInDistribution_of_eventually_eq {Ωs : ℕ → Type*} {Ω' : Type*}
    [∀ n, MeasurableSpace (Ωs n)] {Pn : (n : ℕ) → Measure (Ωs n)}
    [∀ n, IsProbabilityMeasure (Pn n)] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {X Y : (n : ℕ) → Ωs n → ℝ} {Z : Ω' → ℝ}
    (hX : TendstoInDistribution X atTop Z Pn P') (hY : ∀ n, AEMeasurable (Y n) (Pn n))
    (heq : ∀ᶠ n in atTop, ∀ ω, Y n ω = X n ω) : TendstoInDistribution Y atTop Z Pn P' :=
  tendstoInDistribution_of_tendsto_measure_dist_ge hX hY fun ε hε ↦
    tendsto_const_nhds.congr' (heq.mono fun n hn ↦ by
      have h0 : {ω | ε ≤ dist (Y n ω) (X n ω)} = ∅ :=
        Set.eq_empty_of_forall_notMem fun ω hω ↦ by
          simp only [Set.mem_ofPred_eq, hn ω, dist_self] at hω; exact not_le_of_gt hε hω
      dsimp only; rw [h0, measureReal_empty])

/-- **Step 2 of `app:proof_studentized`**: from self-normalized Gaussian convergence
`S_𝒯 / √Q_𝒯 ⇒ N(0, 1)` and `|𝒯_n| → ∞`, deduce convergence in distribution of
`S_𝒯 / √((|𝒯|-1)V̂)`, `√|𝒯|(θ̂ - θ_0)/√V̂` (`\eqref{eq:studentized_clt}`), `(θ̂ - θ_0)/SÊ`
(`\eqref{eq:sehat}`), and asymptotic `1 - α` coverage of the Wald confidence interval
(`\eqref{eq:ci}`). -/
theorem tendstoInDistribution_studentized_of_selfNorm {Ωs : ℕ → Type*} {Ω' : Type*}
    [∀ n, MeasurableSpace (Ωs n)] {Pn : (n : ℕ) → Measure (Ωs n)}
    [∀ n, IsProbabilityMeasure (Pn n)] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {Tn : ℕ → Finset ℕ} {φ : (n : ℕ) → ℕ → Ωs n → ℝ}
    {θ0 : ℕ → ℝ} {Z : Ω' → ℝ} (hφ : ∀ n, ∀ t ∈ Tn n, AEMeasurable (φ n t) (Pn n))
    (hCard : Tendsto (fun n ↦ (Tn n).card) atTop atTop)
    (hSN : TendstoInDistribution (fun n ω ↦
      scoreSum (Tn n) (centeredScore (φ n) (θ0 n)) ω /
        √(realizedQuadVar (Tn n) (centeredScore (φ n) (θ0 n)) ω)) atTop Z Pn P')
    (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution (fun n ω ↦
      scoreSum (Tn n) (centeredScore (φ n) (θ0 n)) ω /
        √((((Tn n).card : ℝ) - 1) * sampleVarEst (Tn n) (φ n) ω)) atTop Z Pn P' ∧
    TendstoInDistribution (fun n ω ↦
      √((Tn n).card : ℝ) * (ateEst (Tn n) (φ n) ω - θ0 n) /
        √(sampleVarEst (Tn n) (φ n) ω)) atTop Z Pn P' ∧
    TendstoInDistribution (fun n ω ↦
      (ateEst (Tn n) (φ n) ω - θ0 n) /
        waldSE (Tn n) (sampleVarEst (Tn n) (φ n)) ω) atTop Z Pn P' ∧
    ∀ α ∈ Set.Ioo (0 : ℝ) 1,
      Tendsto (fun n ↦ (Pn n).real {ω | inWaldCI (Tn n) (ateEst (Tn n) (φ n))
        (sampleVarEst (Tn n) (φ n)) ((gaussianReal 0 1).quantile (1 - α / 2)) (θ0 n) ω})
        atTop (𝓝 (1 - α)) := by
  let S : (n : ℕ) → Ωs n → ℝ := fun n ↦ scoreSum (Tn n) (centeredScore (φ n) (θ0 n))
  let Q : (n : ℕ) → Ωs n → ℝ := fun n ↦ realizedQuadVar (Tn n) (centeredScore (φ n) (θ0 n))
  let Vhat : (n : ℕ) → Ωs n → ℝ := fun n ↦ sampleVarEst (Tn n) (φ n)
  have hS_aem (n : ℕ) := aemeasurable_scoreSum_centered (θ0 n) (hφ n)
  have hQ_aem (n : ℕ) := aemeasurable_realizedQuadVar_centered (θ0 n) (hφ n)
  have hate_aem (n : ℕ) := aemeasurable_ateEst (hφ n)
  have hV_aem (n : ℕ) := aemeasurable_sampleVarEst (hφ n)
  obtain ⟨hRatio, hV_pos⟩ :=
    tendstoInProbability_sampleVarEst_div_realizedQuadVar_of_tendstoInDistribution hφ hCard hSN hZ
  have hQ_pos := (isBoundedInProb_and_quadVar_pos_of_tendstoInDistribution hSN hZ).2
  have hQ_nonpos := by simpa only [sub_self] using tendsto_prob_le_of_gt hQ_aem hQ_pos
  have hV_nonpos := by simpa only [sub_self] using tendsto_prob_le_of_gt hV_aem hV_pos
  let s : (n : ℕ) → Ωs n → ℝ := fun n ω ↦ √((((Tn n).card : ℝ) - 1) * Vhat n ω / Q n ω)
  have hs_aem (n : ℕ) : AEMeasurable (s n) (Pn n) :=
    Real.continuous_sqrt.measurable.comp_aemeasurable
      ((aemeasurable_const.mul (hV_aem n)).div (hQ_aem n))
  have hs_prob : ∀ ε > 0, Tendsto (fun n ↦ (Pn n).real {ω | ε ≤ |s n ω - 1|}) atTop (𝓝 0) := by
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp
      (Real.continuous_sqrt.continuousAt (x := (1 : ℝ))) ε hε
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono fun ω hω ↦ ?_)
      (hRatio δ hδ_pos)
    by_contra hlt; simp only [Set.mem_ofPred_eq, not_le] at hlt
    exact not_le_of_gt (by simpa only [s, Real.dist_eq, Real.sqrt_one] using hδ hlt) hω
  have hdiv1 : TendstoInDistribution (fun n ω ↦ (S n ω / √(Q n ω)) / s n ω) atTop Z Pn P' := by
    simpa only [div_one] using hSN.div_of_tendsto_measure_abs_sub_ge one_ne_zero hs_aem hs_prob
  have hpart1 : TendstoInDistribution (fun n ω ↦
      S n ω / √((((Tn n).card : ℝ) - 1) * Vhat n ω)) atTop Z Pn P' := by
    refine tendstoInDistribution_of_tendsto_measure_dist_ge hdiv1
      (fun n ↦ (hS_aem n).div (Real.continuous_sqrt.measurable.comp_aemeasurable
        (aemeasurable_const.mul (hV_aem n)))) fun ε hε ↦ ?_
    refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg)
      (hCard.eventually (eventually_ge_atTop 2) |>.mono fun n h2n ↦ ?_)
      (by simpa only [add_zero] using hQ_nonpos.add hV_nonpos)
    refine (measureReal_mono fun ω hω ↦ ?_).trans (measureReal_union_le _ _)
    by_contra hnot; simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
    have hc1 : 0 < ((Tn n).card : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (Tn n).card := by exact_mod_cast h2n
      linarith
    have hs_eq : s n ω = √((((Tn n).card : ℝ) - 1) * Vhat n ω) / √(Q n ω) :=
      Real.sqrt_div (mul_nonneg hc1.le hnot.2.le) _
    have heq : S n ω / √((((Tn n).card : ℝ) - 1) * Vhat n ω) = (S n ω / √(Q n ω)) / s n ω := by
      rw [hs_eq]; dsimp only [Vhat, Q]
      rw [div_div_div_cancel_right₀ (Real.sqrt_pos.mpr hnot.1).ne']
    change ε ≤ dist _ _ at hω; rw [heq, dist_self] at hω; exact not_le_of_gt hε hω
  let r : (n : ℕ) → Ωs n → ℝ := fun n _ ↦ √(((Tn n).card : ℝ) / (((Tn n).card : ℝ) - 1))
  have hr_lim : Tendsto (fun n : ℕ ↦ ((Tn n).card : ℝ) / (((Tn n).card : ℝ) - 1)) atTop
      (𝓝 1) := by
    have h1sub : Tendsto (fun n : ℕ ↦ (1 : ℝ) - (((Tn n).card : ℝ))⁻¹) atTop (𝓝 1) := by
      simpa only [sub_zero, Function.comp_def] using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hCard))
    refine h1sub.inv₀ one_ne_zero |>.congr' ?_ |>.trans (by simp)
    filter_upwards [hCard.eventually (eventually_ge_atTop 2)] with n h2n
    field_simp [Nat.cast_ne_zero.mpr (by omega : (Tn n).card ≠ 0)]
  have hr_prob : ∀ ε > 0, Tendsto (fun n ↦ (Pn n).real {ω | ε ≤ |r n ω - 1|}) atTop (𝓝 0) := by
    intro ε hε
    have hsqrt : Tendsto (fun n : ℕ ↦ √(((Tn n).card : ℝ) / (((Tn n).card : ℝ) - 1)))
        atTop (𝓝 1) := by
      simpa only [Real.sqrt_one, Function.comp_def] using
        (Real.continuous_sqrt.continuousAt (x := (1 : ℝ))).tendsto.comp hr_lim
    refine tendsto_const_nhds.congr' ((hsqrt.eventually (Metric.ball_mem_nhds 1 hε)).mono
      fun n hn ↦ ?_)
    have hzero : {ω : Ωs n | ε ≤ |r n ω - 1|} = ∅ := Set.eq_empty_of_forall_notMem fun ω hω ↦ by
      rw [Set.mem_ofPred_eq] at hω; rw [Real.dist_eq] at hn; exact not_le_of_gt hn hω
    dsimp only; rw [hzero, measureReal_empty]
  have hdiv2 : TendstoInDistribution (fun n ω ↦
      (S n ω / √((((Tn n).card : ℝ) - 1) * Vhat n ω)) / r n ω) atTop Z Pn P' := by
    simpa only [div_one] using hpart1.div_of_tendsto_measure_abs_sub_ge one_ne_zero
      (fun _ ↦ aemeasurable_const) hr_prob
  have hpart2 : TendstoInDistribution (fun n ω ↦
      √((Tn n).card : ℝ) * (ateEst (Tn n) (φ n) ω - θ0 n) /
        √(sampleVarEst (Tn n) (φ n) ω)) atTop Z Pn P' :=
    tendstoInDistribution_of_eventually_eq hdiv2
      (fun n ↦ (aemeasurable_const.mul ((hate_aem n).sub aemeasurable_const)).div
        (Real.continuous_sqrt.measurable.comp_aemeasurable (hV_aem n)))
      (hCard.eventually (eventually_ge_atTop 2) |>.mono fun n h2n ω ↦ by
        have h2r : (2 : ℝ) ≤ (Tn n).card := by exact_mod_cast h2n
        have hc_pos : (0 : ℝ) < (Tn n).card := by linarith
        have hc1_pos : (0 : ℝ) < ((Tn n).card : ℝ) - 1 := by linarith
        have hate_eq : ateEst (Tn n) (φ n) ω - θ0 n = S n ω / ((Tn n).card : ℝ) := by
          simp only [S, ateEst_apply, scoreSum_apply, centeredScore_apply, Finset.sum_sub_distrib,
            Finset.sum_const, nsmul_eq_mul, div_eq_inv_mul]; field_simp [hc_pos.ne']
        rw [hate_eq]
        rcases eq_or_lt_of_le (sampleVarEst_nonneg_of_two_le (φ := φ n) h2n ω) with hV0 | hVpos
        · dsimp only [Vhat]; rw [← hV0]; simp only [Real.sqrt_zero, mul_zero, div_zero, zero_div]
        · dsimp only [Vhat, r]; rw [Real.sqrt_mul hc1_pos.le, Real.sqrt_div hc_pos.le]
          have h1 : √((Tn n).card : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hc_pos).ne'
          have h2 : √(((Tn n).card : ℝ) - 1) ≠ 0 := (Real.sqrt_pos.mpr hc1_pos).ne'
          have h3 : √(sampleVarEst (Tn n) (φ n) ω) ≠ 0 := (Real.sqrt_pos.mpr hVpos).ne'
          field_simp [h1, h2, h3, hc_pos.ne']; rw [Real.sq_sqrt hc_pos.le, mul_comm])
  have hpart3 : TendstoInDistribution (fun n ω ↦
      (ateEst (Tn n) (φ n) ω - θ0 n) /
        waldSE (Tn n) (sampleVarEst (Tn n) (φ n)) ω) atTop Z Pn P' :=
    tendstoInDistribution_of_eventually_eq hpart2
      (fun n ↦ ((hate_aem n).sub aemeasurable_const).div (by
        rw [waldSE_def]
        exact Real.continuous_sqrt.measurable.comp_aemeasurable
          ((hV_aem n).div aemeasurable_const)))
      (hCard.eventually (eventually_ge_atTop 2) |>.mono fun n h2n ω ↦ by
        have hc_pos : (0 : ℝ) < (Tn n).card := Nat.cast_pos.mpr (by omega)
        rw [waldSE_apply, Real.sqrt_div (sampleVarEst_nonneg_of_two_le (φ := φ n) h2n ω)]
        rcases eq_or_lt_of_le (sampleVarEst_nonneg_of_two_le (φ := φ n) h2n ω) with hV0 | hVpos
        · rw [← hV0]; simp only [Real.sqrt_zero, zero_div, div_zero]
        · field_simp [(Real.sqrt_pos.mpr hc_pos).ne', (Real.sqrt_pos.mpr hVpos).ne'])
  refine ⟨hpart1, hpart2, hpart3, fun α hα ↦ ?_⟩
  let z : ℝ := (gaussianReal 0 1).quantile (1 - α / 2)
  let W : (n : ℕ) → Ωs n → ℝ := fun n ω ↦
    (ateEst (Tn n) (φ n) ω - θ0 n) / waldSE (Tn n) (Vhat n) ω
  have hC := tendsto_prob_le_of_gt
    (fun n ↦ continuous_abs.measurable.comp_aemeasurable (hpart3.forall_aemeasurable n))
    (tendsto_prob_abs_gt_gaussianQuantile_of_tendstoInDistribution hpart3 hZ hα)
  have hsand : ∀ᶠ n in atTop,
      (Pn n).real {ω | |W n ω| ≤ z} - (Pn n).real {ω | Vhat n ω ≤ 0} ≤
        (Pn n).real {ω | inWaldCI (Tn n) (ateEst (Tn n) (φ n)) (Vhat n) z (θ0 n) ω} ∧
      (Pn n).real {ω | inWaldCI (Tn n) (ateEst (Tn n) (φ n)) (Vhat n) z (θ0 n) ω} ≤
        (Pn n).real {ω | |W n ω| ≤ z} + (Pn n).real {ω | Vhat n ω ≤ 0} := by
    filter_upwards [hCard.eventually (eventually_ge_atTop 1)] with n h1n
    have hc_pos : (0 : ℝ) < (Tn n).card := Nat.cast_pos.mpr h1n
    have hsub1 : {ω | |W n ω| ≤ z} ⊆
        {ω | inWaldCI (Tn n) (ateEst (Tn n) (φ n)) (Vhat n) z (θ0 n) ω} ∪
          {ω | Vhat n ω ≤ 0} := fun ω hω ↦ by
      by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred_eq, inWaldCI_iff, not_or, not_le] at hnot
      have hse : 0 < waldSE (Tn n) (Vhat n) ω := by
        rw [waldSE_apply, Real.sqrt_pos]; exact div_pos hnot.2 hc_pos
      change |W n ω| ≤ z at hω; dsimp only [W] at hω
      rw [abs_div, abs_of_pos hse, div_le_iff₀ hse] at hω; exact not_le_of_gt hnot.1 hω
    have hsub2 : {ω | inWaldCI (Tn n) (ateEst (Tn n) (φ n)) (Vhat n) z (θ0 n) ω} ⊆
        {ω | |W n ω| ≤ z} ∪ {ω | Vhat n ω ≤ 0} := fun ω hω ↦ by
      by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
      have hse : 0 < waldSE (Tn n) (Vhat n) ω := by
        rw [waldSE_apply, Real.sqrt_pos]; exact div_pos hnot.2 hc_pos
      rw [Set.mem_ofPred_eq, inWaldCI_iff] at hω
      have hlt := hnot.1; dsimp only [W] at hlt
      rw [abs_div, abs_of_pos hse, lt_div_iff₀ hse] at hlt; linarith
    exact ⟨by linarith [(measureReal_mono hsub1 (μ := Pn n)).trans (measureReal_union_le _ _)],
      (measureReal_mono hsub2 (μ := Pn n)).trans (measureReal_union_le _ _)⟩
  change Tendsto (fun n ↦ (Pn n).real {ω | |W n ω| ≤ z}) atTop (𝓝 (1 - α)) at hC
  change Tendsto (fun n ↦ (Pn n).real {ω | Vhat n ω ≤ 0}) atTop (𝓝 0) at hV_nonpos
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [sub_zero] using hC.sub hV_nonpos)
    (by simpa only [add_zero] using hC.add hV_nonpos)
    (hsand.mono fun _ h ↦ h.1) (hsand.mono fun _ h ↦ h.2)

end Step2Studentization

/-! ### Repaired `thm:studentized`: Nested-Filtration and Conditional-Stabilization Forms -/

section StudentizedMain

private lemma aemeasurable_scoredOutcome_of_adapt {Ωs : ℕ → Type*} {𝒳 : Type*}
    [mΩs : ∀ n, MeasurableSpace (Ωs n)] [MeasurableSpace 𝒳]
    {ℱn : (n : ℕ) → Filtration ℕ (mΩs n)} {Xn : (n : ℕ) → ℕ → Ωs n → 𝒳}
    {An : (n : ℕ) → ℕ → Ωs n → Bool} {Yn pin : (n : ℕ) → ℕ → Ωs n → ℝ}
    {m0n m1n : (n : ℕ) → ℕ → Ωs n → 𝒳 → ℝ} {Pn : (n : ℕ) → Measure (Ωs n)}
    {Tn : ℕ → Finset ℕ} (hPred : ∀ n, IsPredictableNuis (ℱn n) (m0n n) (m1n n) (Tn n))
    (hAdapt : ∀ n, ∀ t ∈ Tn n, Measurable[ℱn n t] (Xn n t) ∧ Measurable[ℱn n t] (An n t) ∧
      Measurable[ℱn n t] (Yn n t) ∧ Measurable[ℱn n t] (pin n t)) :
    ∀ n, ∀ t ∈ Tn n,
      AEMeasurable (scoredOutcome (An n) (Xn n) (Yn n) (m0n n) (m1n n) (pin n) t) (Pn n) := by
  intro n t ht
  obtain ⟨hXt, hAt, hYt, hpit⟩ := hAdapt n t ht
  obtain ⟨hm0_sm, hm1_sm⟩ := (isPredictableNuis_iff ..).mp (hPred n) t ht
  have hM0_sm := stronglyMeasurable_nuis_comp ((ℱn n).mono (Nat.sub_le t 1)) hXt hm0_sm
  have hM1_sm := stronglyMeasurable_nuis_comp ((ℱn n).mono (Nat.sub_le t 1)) hXt hm1_sm
  have hind (b : Bool) : Measurable[ℱn n t] ({ω | An n t ω = b}.indicator (fun _ ↦ (1 : ℝ))) :=
    measurable_const.indicator (hAt (measurableSet_singleton b))
  have hsm : StronglyMeasurable[ℱn n t]
      (scoredOutcome (An n) (Xn n) (Yn n) (m0n n) (m1n n) (pin n) t) := by
    rw [scoredOutcome_def]; dsimp only; rw [drScore_def]
    exact ((((hind true).div hpit).stronglyMeasurable.mul
      (hYt.stronglyMeasurable.sub hM1_sm)).sub
      (((hind false).div (measurable_const.sub hpit)).stronglyMeasurable.mul
        (hYt.stronglyMeasurable.sub hM0_sm))).add hM1_sm |>.sub hM0_sm
  exact (hsm.mono ((ℱn n).le t)).aestronglyMeasurable.aemeasurable

private lemma fourth_moment_data_of_standing {Ωs : ℕ → Type*} {𝒳 : Type*}
    [mΩs : ∀ n, MeasurableSpace (Ωs n)] [MeasurableSpace 𝒳]
    {Xn : (n : ℕ) → ℕ → Ωs n → 𝒳} {An : (n : ℕ) → ℕ → Ωs n → Bool}
    {Yn pin : (n : ℕ) → ℕ → Ωs n → ℝ} {Ypotn : (n : ℕ) → ℕ → Bool → Ωs n → ℝ}
    {m0n m1n : (n : ℕ) → ℕ → Ωs n → 𝒳 → ℝ}
    {ℱn : (n : ℕ) → Filtration ℕ (mΩs n)} {Pn : (n : ℕ) → Measure (Ωs n)}
    [∀ n, IsProbabilityMeasure (Pn n)] {Tn : ℕ → Finset ℕ} {ε C_nuis M_Y : ℝ}
    (hAn : ∀ n s, Measurable (An n s)) (hpin : ∀ n s, Measurable (pin n s))
    (hSUTVA : ∀ n, IsSUTVA (An n) (Yn n) (Ypotn n) (Pn n) (Tn n))
    (hIID : ∀ n, IsIIDArrivals (ℱn n) (Xn n) (Ypotn n) (Pn n) (Tn n))
    (hMom : ∀ n, HasOutcomeMoments (Ypotn n) (Pn n))
    (hMY_nn : 0 ≤ M_Y) (hMY : ∀ n a, ∫ ω, |Ypotn n 1 a ω| ^ (4 : ℕ) ∂Pn n ≤ M_Y)
    (hOverlap : ∀ n, HasOverlap (pin n) (Pn n) (Tn n) ε)
    (hNuis : HasNuisStability Xn m0n m1n Pn Tn C_nuis) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ n, ∀ t ∈ Tn n,
        MemLp (centeredScore (scoredOutcome (An n) (Xn n) (Yn n) (m0n n) (m1n n) (pin n))
          (targetATE (Ypotn n) (Pn n)) t) 4 (Pn n) ∧
        ∫ ω, |centeredScore (scoredOutcome (An n) (Xn n) (Yn n) (m0n n) (m1n n) (pin n))
          (targetATE (Ypotn n) (Pn n)) t ω| ^ (4 : ℕ) ∂Pn n ≤ C) ∧
      (∀ n j : ℕ, MemLp (zeroPadScored Tn (fun n ↦ centeredScore
          (scoredOutcome (An n) (Xn n) (Yn n) (m0n n) (m1n n) (pin n))
          (targetATE (Ypotn n) (Pn n))) n j) 4 (Pn n)) := by
  have hIdent : ∀ n, ∀ t ∈ Tn n, IdentDistrib
      (fun ω ↦ (Xn n t ω, Ypotn n t false ω, Ypotn n t true ω))
      (fun ω ↦ (Xn n 1 ω, Ypotn n 1 false ω, Ypotn n 1 true ω)) (Pn n) (Pn n) :=
    fun n t ht ↦ ((isIIDArrivals_iff ..).mp (hIID n) t ht).1
  obtain ⟨C, hC_nn, _, hcent⟩ := uniform_fourth_moment_bound
    (fun n t _ ↦ hAn n t) (fun n t _ ↦ (hpin n t).aestronglyMeasurable)
    hSUTVA hIdent hMom hMY_nn hMY hOverlap hNuis
  refine ⟨C, hC_nn, hcent, fun n j ↦ ?_⟩
  by_cases hjT : j + 1 ∈ Tn n
  · rw [show zeroPadScored Tn (fun n ↦ centeredScore (scoredOutcome (An n) (Xn n) (Yn n) (m0n n)
        (m1n n) (pin n)) (targetATE (Ypotn n) (Pn n))) n j =
      centeredScore (scoredOutcome (An n) (Xn n) (Yn n) (m0n n) (m1n n) (pin n))
        (targetATE (Ypotn n) (Pn n)) (j + 1) by ext ω; simp [hjT]]
    exact (hcent n (j + 1) hjT).1
  · rw [show zeroPadScored Tn (fun n ↦ centeredScore (scoredOutcome (An n) (Xn n) (Yn n) (m0n n)
        (m1n n) (pin n)) (targetATE (Ypotn n) (Pn n))) n j = 0 by ext ω; simp [hjT]]
    exact MemLp.zero

/-- **Repaired `thm:studentized` (nested-filtration random-variance self-normalized CLT)**:
under nested filtrations `ℱ_n(j) ≤ ℱ_{n+1}(j)` on a fixed probability space `(Ω₀, P₀)` with
`V_𝒯^2 / |𝒯_n| →^P v` (`v > 0` a.e.), `S_𝒯 / √Q_𝒯 ⇒ N(0, 1)`. -/
theorem tendstoInDistribution_scoreSum_div_sqrt_realizedQuadVar_of_nested
    {Ω₀ 𝒳 Ω' : Type*} [mΩ₀ : MeasurableSpace Ω₀] [StandardBorelSpace Ω₀] [MeasurableSpace 𝒳]
    [MeasurableSpace Ω'] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {ℱn : ℕ → Filtration ℕ mΩ₀}
    {Xn : ℕ → ℕ → Ω₀ → 𝒳} {An : ℕ → ℕ → Ω₀ → Bool} {Yn pin : ℕ → ℕ → Ω₀ → ℝ}
    {Ypotn : ℕ → ℕ → Bool → Ω₀ → ℝ} {m0n m1n : ℕ → ℕ → Ω₀ → 𝒳 → ℝ}
    {Tn : ℕ → Finset ℕ} {hn : ℕ → ℕ} {v : Ω₀ → ℝ} {Z : Ω' → ℝ} {ε C_nuis M_Y vLow : ℝ}
    (hNest : ∀ n j, ℱn n j ≤ ℱn (n + 1) j)
    (hXn : ∀ n s, Measurable (Xn n s)) (hAn : ∀ n s, Measurable (An n s))
    (hYpotn : ∀ n s a, Measurable (Ypotn n s a)) (hpin : ∀ n s, Measurable (pin n s))
    (hGn : ∀ n s, preTreatSigma (ℱn n) (Xn n) (pin n) s ≤ mΩ₀)
    (hDet : IsDeterministicScoredSet Tn hn)
    (hAdapt : ∀ n, ∀ t ∈ Tn n, Measurable[ℱn n t] (Xn n t) ∧ Measurable[ℱn n t] (An n t) ∧
      Measurable[ℱn n t] (Yn n t) ∧ Measurable[ℱn n t] (pin n t))
    (hSUTVA : ∀ n, IsSUTVA (An n) (Yn n) (Ypotn n) P₀ (Tn n))
    (hIID : ∀ n, IsIIDArrivals (ℱn n) (Xn n) (Ypotn n) P₀ (Tn n))
    (hLog : ∀ n, IsLoggingIntegrity (ℱn n) (Xn n) (An n) (pin n) P₀ (Tn n))
    (hExog : ∀ n, IsExogenousPropensity (ℱn n) (Xn n) (Ypotn n) (pin n) P₀ (hXn n) (Tn n))
    (hSeq : ∀ n, IsSeqRandomized (ℱn n) (Xn n) (An n) (Ypotn n) (pin n) P₀ (hGn n) (Tn n))
    (hOverlap : ∀ n, HasOverlap (pin n) P₀ (Tn n) ε)
    (hMom : ∀ n, HasOutcomeMoments (Ypotn n) P₀)
    (hMY_nn : 0 ≤ M_Y) (hMY : ∀ n a, ∫ ω, |Ypotn n 1 a ω| ^ (4 : ℕ) ∂P₀ ≤ M_Y)
    (hPred : ∀ n, IsPredictableNuis (ℱn n) (m0n n) (m1n n) (Tn n))
    (hNuis : HasNuisStability Xn m0n m1n (fun _ ↦ P₀) Tn C_nuis)
    (hVG : HasVarGrowth ℱn (fun _ ↦ P₀) Tn (fun n ↦ centeredScore
      (scoredOutcome (An n) (Xn n) (Yn n) (m0n n) (m1n n) (pin n)) (targetATE (Ypotn n) P₀)) vLow)
    (hv_pos : ∀ᵐ ω ∂P₀, 0 < v ω)
    (hV_prob : ∀ η > 0, Tendsto (fun n ↦ P₀.real {ω | η ≤ |predQuadVar (ℱn n) P₀ (Tn n)
      (centeredScore (scoredOutcome (An n) (Xn n) (Yn n) (m0n n) (m1n n) (pin n))
        (targetATE (Ypotn n) P₀)) ω / ((Tn n).card : ℝ) - v ω|}) atTop (𝓝 0))
    (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution (fun n ω ↦ scoreSum (Tn n) (centeredScore
        (scoredOutcome (An n) (Xn n) (Yn n) (m0n n) (m1n n) (pin n))
        (targetATE (Ypotn n) P₀)) ω / √(realizedQuadVar (Tn n) (centeredScore
          (scoredOutcome (An n) (Xn n) (Yn n) (m0n n) (m1n n) (pin n))
          (targetATE (Ypotn n) P₀)) ω)) atTop Z (fun _ ↦ P₀) P' := by
  let ξn : ℕ → ℕ → Ω₀ → ℝ := fun n ↦
    centeredScore (scoredOutcome (An n) (Xn n) (Yn n) (m0n n) (m1n n) (pin n))
      (targetATE (Ypotn n) P₀)
  have hMDS : IsMartingaleDiffArray (zeroPadScored Tn ξn) ℱn hn (fun _ ↦ P₀) := by
    rw [zeroPadScored_def]
    exact isMartingaleDiffArray_centeredScore hXn hAn hYpotn hpin hGn hDet hSUTVA hIID hLog
      hExog hSeq hOverlap hMom hPred hNuis hAdapt
  obtain ⟨C4, _, hcent, hpad_mem4⟩ := fourth_moment_data_of_standing (ℱn := ℱn)
    hAn hpin hSUTVA hIID hMom hMY_nn hMY hOverlap hNuis
  have hCard := ((hasVarGrowth_iff ..).mp hVG).2.1
  have hpad_int4 : ∀ n, ∀ j < hn n,
      Integrable (fun ω ↦ |zeroPadScored Tn ξn n j ω| ^ (2 + (2 : ℝ))) P₀ := fun n j _ ↦ by
    simpa only [Real.norm_eq_abs, show (2 : ℝ) + 2 = (4 : ℝ≥0∞).toReal by norm_num] using
      (hpad_mem4 n j).integrable_norm_rpow (by norm_num) (by norm_num)
  have hrow_eq (n : ℕ) (ω : Ω₀) :=
    rowPredictableQuadVar_zeroPadScored_eq_predQuadVar hDet ξn ℱn (fun _ ↦ P₀) n ω
  have hQ_eq (n : ℕ) (ω : Ω₀) := sum_range_zeroPadScored_sq_eq_realizedQuadVar hDet ξn n ω
  have hS_eq (n : ℕ) (ω : Ω₀) := sum_range_zeroPadScored_eq_scoreSum hDet ξn n ω
  have hV_prob' : ∀ η > 0, Tendsto (fun n ↦ P₀.real {ω | η ≤
      |rowPredictableQuadVar (zeroPadScored Tn ξn) ℱn hn (fun _ ↦ P₀) n ω /
        ((Tn n).card : ℝ) - v ω|}) atTop (𝓝 0) := fun η hη ↦
    (hV_prob η hη).congr fun n ↦ by
      congr 1; congr 1; ext ω; dsimp only [ξn]; rw [hrow_eq n ω]
  have hQV_ratio : ∀ η > 0, Tendsto (fun n ↦ P₀.real {ω | η ≤
      |(∑ j ∈ Finset.range (hn n), zeroPadScored Tn ξn n j ω ^ 2) /
        rowPredictableQuadVar (zeroPadScored Tn ξn) ℱn hn (fun _ ↦ P₀) n ω - 1|})
      atTop (𝓝 0) := fun η hη ↦
    (tendstoInProbability_realizedQuadVar_div_predQuadVar hDet hMDS
      (fun n t ht ↦ (hcent n t ht).1) (fun n t ht ↦ (hcent n t ht).2) hVG η hη).congr
      fun n ↦ by congr 1; congr 1; ext ω; rw [hQ_eq n ω, hrow_eq n ω]
  have hlyap : Tendsto (fun n ↦ (((Tn n).card : ℝ))⁻¹ ^ (1 + (2 : ℝ) / 2) *
      ∑ j ∈ Finset.range (hn n), ∫ ω, |zeroPadScored Tn ξn n j ω| ^ (2 + (2 : ℝ)) ∂P₀)
      atTop (𝓝 0) := by
    refine (tendsto_lyapunov_four_of_uniform_fourth hDet hCard
      (fun n t ht ↦ (hcent n t ht).2)).congr fun n ↦ ?_
    congr 1
    · rw [show (1 + (2 : ℝ) / 2) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    · exact Finset.sum_congr rfl fun j _ ↦ integral_congr_ae (.of_forall fun ω ↦ by
        rw [show (2 : ℝ) + 2 = 4 by norm_num])
  have hclt := hMDS.tendstoInDistribution_div_sqrt_of_nested_lyapunov (a := fun n ↦ (Tn n).card)
    (v := v) (δ := 2) (by norm_num)
    ((hCard.eventually (eventually_ge_atTop 1)).mono fun n hn ↦ Nat.cast_pos.mpr hn)
    hNest hpad_int4 hV_prob' hv_pos hQV_ratio hlyap hZ
  have heq : (fun n ω ↦ (∑ j ∈ Finset.range (hn n), zeroPadScored Tn ξn n j ω) /
      √(∑ j ∈ Finset.range (hn n), zeroPadScored Tn ξn n j ω ^ 2)) =
      fun n ω ↦ scoreSum (Tn n) (centeredScore
        (scoredOutcome (An n) (Xn n) (Yn n) (m0n n) (m1n n) (pin n))
        (targetATE (Ypotn n) P₀)) ω / √(realizedQuadVar (Tn n) (centeredScore
          (scoredOutcome (An n) (Xn n) (Yn n) (m0n n) (m1n n) (pin n))
          (targetATE (Ypotn n) P₀)) ω) := by ext n ω; rw [hS_eq n ω, hQ_eq n ω]
  rwa [← heq]

/-- **Repaired `thm:studentized` (nested-filtration studentized inference)**: under nested
filtrations `ℱ_n(j) ≤ ℱ_{n+1}(j)` and random-limit stabilization `V_𝒯^2 / |𝒯_n| →^P v > 0`,
`S_𝒯 / √((|𝒯|-1)V̂)`, `√|𝒯|(θ̂ - θ_0)/√V̂`, and `(θ̂ - θ_0)/SÊ` converge in distribution to
`N(0, 1)`, and the Wald confidence interval achieves asymptotic coverage `1 - α`. -/
theorem tendstoInDistribution_studentized_of_nested
    {Ω₀ 𝒳 Ω' : Type*} [mΩ₀ : MeasurableSpace Ω₀] [StandardBorelSpace Ω₀] [MeasurableSpace 𝒳]
    [MeasurableSpace Ω'] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {ℱn : ℕ → Filtration ℕ mΩ₀}
    {Xn : ℕ → ℕ → Ω₀ → 𝒳} {An : ℕ → ℕ → Ω₀ → Bool} {Yn pin : ℕ → ℕ → Ω₀ → ℝ}
    {Ypotn : ℕ → ℕ → Bool → Ω₀ → ℝ} {m0n m1n : ℕ → ℕ → Ω₀ → 𝒳 → ℝ}
    {Tn : ℕ → Finset ℕ} {hn : ℕ → ℕ} {v : Ω₀ → ℝ} {Z : Ω' → ℝ} {ε C_nuis M_Y vLow : ℝ}
    (hNest : ∀ n j, ℱn n j ≤ ℱn (n + 1) j)
    (hXn : ∀ n s, Measurable (Xn n s)) (hAn : ∀ n s, Measurable (An n s))
    (hYpotn : ∀ n s a, Measurable (Ypotn n s a)) (hpin : ∀ n s, Measurable (pin n s))
    (hGn : ∀ n s, preTreatSigma (ℱn n) (Xn n) (pin n) s ≤ mΩ₀)
    (hDet : IsDeterministicScoredSet Tn hn)
    (hAdapt : ∀ n, ∀ t ∈ Tn n, Measurable[ℱn n t] (Xn n t) ∧ Measurable[ℱn n t] (An n t) ∧
      Measurable[ℱn n t] (Yn n t) ∧ Measurable[ℱn n t] (pin n t))
    (hSUTVA : ∀ n, IsSUTVA (An n) (Yn n) (Ypotn n) P₀ (Tn n))
    (hIID : ∀ n, IsIIDArrivals (ℱn n) (Xn n) (Ypotn n) P₀ (Tn n))
    (hLog : ∀ n, IsLoggingIntegrity (ℱn n) (Xn n) (An n) (pin n) P₀ (Tn n))
    (hExog : ∀ n, IsExogenousPropensity (ℱn n) (Xn n) (Ypotn n) (pin n) P₀ (hXn n) (Tn n))
    (hSeq : ∀ n, IsSeqRandomized (ℱn n) (Xn n) (An n) (Ypotn n) (pin n) P₀ (hGn n) (Tn n))
    (hOverlap : ∀ n, HasOverlap (pin n) P₀ (Tn n) ε)
    (hMom : ∀ n, HasOutcomeMoments (Ypotn n) P₀)
    (hMY_nn : 0 ≤ M_Y) (hMY : ∀ n a, ∫ ω, |Ypotn n 1 a ω| ^ (4 : ℕ) ∂P₀ ≤ M_Y)
    (hPred : ∀ n, IsPredictableNuis (ℱn n) (m0n n) (m1n n) (Tn n))
    (hNuis : HasNuisStability Xn m0n m1n (fun _ ↦ P₀) Tn C_nuis)
    (hVG : HasVarGrowth ℱn (fun _ ↦ P₀) Tn (fun n ↦ centeredScore
      (scoredOutcome (An n) (Xn n) (Yn n) (m0n n) (m1n n) (pin n)) (targetATE (Ypotn n) P₀)) vLow)
    (hv_pos : ∀ᵐ ω ∂P₀, 0 < v ω)
    (hV_prob : ∀ η > 0, Tendsto (fun n ↦ P₀.real {ω | η ≤ |predQuadVar (ℱn n) P₀ (Tn n)
      (centeredScore (scoredOutcome (An n) (Xn n) (Yn n) (m0n n) (m1n n) (pin n))
        (targetATE (Ypotn n) P₀)) ω / ((Tn n).card : ℝ) - v ω|}) atTop (𝓝 0))
    (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution (fun n ω ↦ scoreSum (Tn n) (centeredScore
        (scoredOutcome (An n) (Xn n) (Yn n) (m0n n) (m1n n) (pin n)) (targetATE (Ypotn n) P₀)) ω /
      √((((Tn n).card : ℝ) - 1) * sampleVarEst (Tn n)
        (scoredOutcome (An n) (Xn n) (Yn n) (m0n n) (m1n n) (pin n)) ω)) atTop Z (fun _ ↦ P₀) P' ∧
    TendstoInDistribution (fun n ω ↦ √((Tn n).card : ℝ) * (ateEst (Tn n)
        (scoredOutcome (An n) (Xn n) (Yn n) (m0n n) (m1n n) (pin n)) ω - targetATE (Ypotn n) P₀) /
      √(sampleVarEst (Tn n)
        (scoredOutcome (An n) (Xn n) (Yn n) (m0n n) (m1n n) (pin n)) ω)) atTop Z (fun _ ↦ P₀) P' ∧
    TendstoInDistribution (fun n ω ↦ (ateEst (Tn n)
        (scoredOutcome (An n) (Xn n) (Yn n) (m0n n) (m1n n) (pin n)) ω - targetATE (Ypotn n) P₀) /
      waldSE (Tn n) (sampleVarEst (Tn n)
        (scoredOutcome (An n) (Xn n) (Yn n) (m0n n) (m1n n) (pin n))) ω) atTop Z (fun _ ↦ P₀) P' ∧
    ∀ α ∈ Set.Ioo (0 : ℝ) 1, Tendsto (fun n ↦ P₀.real {ω | inWaldCI (Tn n)
        (ateEst (Tn n) (scoredOutcome (An n) (Xn n) (Yn n) (m0n n) (m1n n) (pin n)))
        (sampleVarEst (Tn n) (scoredOutcome (An n) (Xn n) (Yn n) (m0n n) (m1n n) (pin n)))
        ((gaussianReal 0 1).quantile (1 - α / 2)) (targetATE (Ypotn n) P₀) ω})
      atTop (𝓝 (1 - α)) :=
  tendstoInDistribution_studentized_of_selfNorm
    (aemeasurable_scoredOutcome_of_adapt hPred hAdapt) ((hasVarGrowth_iff ..).mp hVG).2.1
    (tendstoInDistribution_scoreSum_div_sqrt_realizedQuadVar_of_nested hNest hXn hAn hYpotn hpin
      hGn hDet hAdapt hSUTVA hIID hLog hExog hSeq hOverlap hMom hMY_nn hMY hPred hNuis hVG hv_pos
      hV_prob hZ)
    hZ

/-- Specialization of repaired `thm:studentized` (nested random-variance form) to
`dataFiltration`. -/
theorem tendstoInDistribution_studentized_of_nested_dataFiltration
    {Ω₀ 𝒳 Ω' : Type*} [mΩ₀ : MeasurableSpace Ω₀] [StandardBorelSpace Ω₀] [MeasurableSpace 𝒳]
    [MeasurableSpace Ω'] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {Xn : ℕ → ℕ → Ω₀ → 𝒳} {An : ℕ → ℕ → Ω₀ → Bool}
    {Yn pin : ℕ → ℕ → Ω₀ → ℝ} {Ypotn : ℕ → ℕ → Bool → Ω₀ → ℝ}
    {m0n m1n : ℕ → ℕ → Ω₀ → 𝒳 → ℝ} {Tn : ℕ → Finset ℕ} {hn : ℕ → ℕ} {v : Ω₀ → ℝ} {Z : Ω' → ℝ}
    {ε C_nuis M_Y vLow : ℝ} (hXn : ∀ n s, Measurable (Xn n s)) (hAn : ∀ n s, Measurable (An n s))
    (hYn : ∀ n s, Measurable (Yn n s)) (hYpotn : ∀ n s a, Measurable (Ypotn n s a))
    (hpin : ∀ n s, Measurable (pin n s))
    (hNest : ∀ n j, dataFiltration (Xn n) (An n) (Yn n) (pin n) (hXn n) (hAn n) (hYn n) (hpin n) j ≤
      dataFiltration (Xn (n + 1)) (An (n + 1)) (Yn (n + 1)) (pin (n + 1))
        (hXn (n + 1)) (hAn (n + 1)) (hYn (n + 1)) (hpin (n + 1)) j)
    (hDet : IsDeterministicScoredSet Tn hn)
    (hSUTVA : ∀ n, IsSUTVA (An n) (Yn n) (Ypotn n) P₀ (Tn n))
    (hIID : ∀ n, IsIIDArrivals (dataFiltration (Xn n) (An n) (Yn n) (pin n)
      (hXn n) (hAn n) (hYn n) (hpin n)) (Xn n) (Ypotn n) P₀ (Tn n))
    (hLog : ∀ n, IsLoggingIntegrity (dataFiltration (Xn n) (An n) (Yn n) (pin n)
      (hXn n) (hAn n) (hYn n) (hpin n)) (Xn n) (An n) (pin n) P₀ (Tn n))
    (hExog : ∀ n, IsExogenousPropensity (dataFiltration (Xn n) (An n) (Yn n) (pin n)
      (hXn n) (hAn n) (hYn n) (hpin n)) (Xn n) (Ypotn n) (pin n) P₀ (hXn n) (Tn n))
    (hSeq : ∀ n, IsSeqRandomized (dataFiltration (Xn n) (An n) (Yn n) (pin n)
      (hXn n) (hAn n) (hYn n) (hpin n)) (Xn n) (An n) (Ypotn n) (pin n) P₀
      (fun s ↦ preTreatSigma_le _ (hXn n s) (hpin n s)) (Tn n))
    (hOverlap : ∀ n, HasOverlap (pin n) P₀ (Tn n) ε)
    (hMom : ∀ n, HasOutcomeMoments (Ypotn n) P₀)
    (hMY_nn : 0 ≤ M_Y) (hMY : ∀ n a, ∫ ω, |Ypotn n 1 a ω| ^ (4 : ℕ) ∂P₀ ≤ M_Y)
    (hPred : ∀ n, IsPredictableNuis (dataFiltration (Xn n) (An n) (Yn n) (pin n)
      (hXn n) (hAn n) (hYn n) (hpin n)) (m0n n) (m1n n) (Tn n))
    (hNuis : HasNuisStability Xn m0n m1n (fun _ ↦ P₀) Tn C_nuis)
    (hVG : HasVarGrowth (fun n ↦ dataFiltration (Xn n) (An n) (Yn n) (pin n)
      (hXn n) (hAn n) (hYn n) (hpin n)) (fun _ ↦ P₀) Tn (fun n ↦ centeredScore
        (scoredOutcome (An n) (Xn n) (Yn n) (m0n n) (m1n n) (pin n)) (targetATE (Ypotn n) P₀))
      vLow)
    (hv_pos : ∀ᵐ ω ∂P₀, 0 < v ω)
    (hV_prob : ∀ η > 0, Tendsto (fun n ↦ P₀.real {ω | η ≤ |predQuadVar
      (dataFiltration (Xn n) (An n) (Yn n) (pin n) (hXn n) (hAn n) (hYn n) (hpin n)) P₀ (Tn n)
      (centeredScore (scoredOutcome (An n) (Xn n) (Yn n) (m0n n) (m1n n) (pin n))
        (targetATE (Ypotn n) P₀)) ω / ((Tn n).card : ℝ) - v ω|}) atTop (𝓝 0))
    (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution (fun n ω ↦ scoreSum (Tn n) (centeredScore
        (scoredOutcome (An n) (Xn n) (Yn n) (m0n n) (m1n n) (pin n)) (targetATE (Ypotn n) P₀)) ω /
      √(realizedQuadVar (Tn n) (centeredScore
        (scoredOutcome (An n) (Xn n) (Yn n) (m0n n) (m1n n) (pin n))
        (targetATE (Ypotn n) P₀)) ω)) atTop Z (fun _ ↦ P₀) P' ∧
    TendstoInDistribution (fun n ω ↦ scoreSum (Tn n) (centeredScore
        (scoredOutcome (An n) (Xn n) (Yn n) (m0n n) (m1n n) (pin n)) (targetATE (Ypotn n) P₀)) ω /
      √((((Tn n).card : ℝ) - 1) * sampleVarEst (Tn n)
        (scoredOutcome (An n) (Xn n) (Yn n) (m0n n) (m1n n) (pin n)) ω)) atTop Z (fun _ ↦ P₀) P' ∧
    TendstoInDistribution (fun n ω ↦ √((Tn n).card : ℝ) * (ateEst (Tn n)
        (scoredOutcome (An n) (Xn n) (Yn n) (m0n n) (m1n n) (pin n)) ω - targetATE (Ypotn n) P₀) /
      √(sampleVarEst (Tn n)
        (scoredOutcome (An n) (Xn n) (Yn n) (m0n n) (m1n n) (pin n)) ω)) atTop Z (fun _ ↦ P₀) P' ∧
    TendstoInDistribution (fun n ω ↦ (ateEst (Tn n)
        (scoredOutcome (An n) (Xn n) (Yn n) (m0n n) (m1n n) (pin n)) ω - targetATE (Ypotn n) P₀) /
      waldSE (Tn n) (sampleVarEst (Tn n)
        (scoredOutcome (An n) (Xn n) (Yn n) (m0n n) (m1n n) (pin n))) ω) atTop Z (fun _ ↦ P₀) P' ∧
    ∀ α ∈ Set.Ioo (0 : ℝ) 1, Tendsto (fun n ↦ P₀.real {ω | inWaldCI (Tn n)
        (ateEst (Tn n) (scoredOutcome (An n) (Xn n) (Yn n) (m0n n) (m1n n) (pin n)))
        (sampleVarEst (Tn n) (scoredOutcome (An n) (Xn n) (Yn n) (m0n n) (m1n n) (pin n)))
        ((gaussianReal 0 1).quantile (1 - α / 2)) (targetATE (Ypotn n) P₀) ω})
      atTop (𝓝 (1 - α)) := by
  have hGn := fun n s ↦ preTreatSigma_le
    (dataFiltration (Xn n) (An n) (Yn n) (pin n) (hXn n) (hAn n) (hYn n) (hpin n))
    (hXn n s) (hpin n s)
  have hAdapt := adapted_dataFiltration_of_isDeterministicScoredSet hXn hAn hYn hpin hDet
  exact ⟨tendstoInDistribution_scoreSum_div_sqrt_realizedQuadVar_of_nested hNest hXn hAn hYpotn
      hpin hGn hDet hAdapt hSUTVA hIID hLog hExog hSeq hOverlap hMom hMY_nn hMY hPred hNuis hVG
      hv_pos hV_prob hZ,
    tendstoInDistribution_studentized_of_nested hNest hXn hAn hYpotn hpin hGn hDet hAdapt hSUTVA
      hIID hLog hExog hSeq hOverlap hMom hMY_nn hMY hPred hNuis hVG hv_pos hV_prob hZ⟩

/-- **Repaired `thm:studentized` (conditional-stabilization varying-space self-normalized CLT)**:
on varying spaces `(Ω_n, P_n)` without filtration nesting, if `σ_n` is `ℱ_{n,0}`-measurable,
nonnegative, bounded below by `vLowσ * |𝒯_n| ≤ σ_n^2`, and `V_𝒯^2 / σ_n^2 →^P 1`, then
`S_𝒯 / √Q_𝒯 ⇒ N(0, 1)`. -/
theorem tendstoInDistribution_scoreSum_div_sqrt_realizedQuadVar_of_condStab
    {Ωs : ℕ → Type*} {𝒳 Ω' : Type*} [mΩs : ∀ n, MeasurableSpace (Ωs n)]
    [∀ n, StandardBorelSpace (Ωs n)] [MeasurableSpace 𝒳] [MeasurableSpace Ω']
    {Pn : (n : ℕ) → Measure (Ωs n)} [∀ n, IsProbabilityMeasure (Pn n)]
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {ℱn : (n : ℕ) → Filtration ℕ (mΩs n)}
    {Xn : (n : ℕ) → ℕ → Ωs n → 𝒳} {An : (n : ℕ) → ℕ → Ωs n → Bool}
    {Yn pin : (n : ℕ) → ℕ → Ωs n → ℝ} {Ypotn : (n : ℕ) → ℕ → Bool → Ωs n → ℝ}
    {m0n m1n : (n : ℕ) → ℕ → Ωs n → 𝒳 → ℝ} {Tn : ℕ → Finset ℕ} {hn : ℕ → ℕ}
    {σ : (n : ℕ) → Ωs n → ℝ} {Z : Ω' → ℝ} {ε C_nuis M_Y vLow vLowσ : ℝ}
    (hXn : ∀ n s, Measurable (Xn n s)) (hAn : ∀ n s, Measurable (An n s))
    (hYpotn : ∀ n s a, Measurable (Ypotn n s a)) (hpin : ∀ n s, Measurable (pin n s))
    (hGn : ∀ n s, preTreatSigma (ℱn n) (Xn n) (pin n) s ≤ mΩs n)
    (hDet : IsDeterministicScoredSet Tn hn)
    (hAdapt : ∀ n, ∀ t ∈ Tn n, Measurable[ℱn n t] (Xn n t) ∧ Measurable[ℱn n t] (An n t) ∧
      Measurable[ℱn n t] (Yn n t) ∧ Measurable[ℱn n t] (pin n t))
    (hSUTVA : ∀ n, IsSUTVA (An n) (Yn n) (Ypotn n) (Pn n) (Tn n))
    (hIID : ∀ n, IsIIDArrivals (ℱn n) (Xn n) (Ypotn n) (Pn n) (Tn n))
    (hLog : ∀ n, IsLoggingIntegrity (ℱn n) (Xn n) (An n) (pin n) (Pn n) (Tn n))
    (hExog : ∀ n, IsExogenousPropensity (ℱn n) (Xn n) (Ypotn n) (pin n) (Pn n) (hXn n) (Tn n))
    (hSeq : ∀ n, IsSeqRandomized (ℱn n) (Xn n) (An n) (Ypotn n) (pin n) (Pn n) (hGn n) (Tn n))
    (hOverlap : ∀ n, HasOverlap (pin n) (Pn n) (Tn n) ε)
    (hMom : ∀ n, HasOutcomeMoments (Ypotn n) (Pn n))
    (hMY_nn : 0 ≤ M_Y) (hMY : ∀ n a, ∫ ω, |Ypotn n 1 a ω| ^ (4 : ℕ) ∂Pn n ≤ M_Y)
    (hPred : ∀ n, IsPredictableNuis (ℱn n) (m0n n) (m1n n) (Tn n))
    (hNuis : HasNuisStability Xn m0n m1n Pn Tn C_nuis)
    (hVG : HasVarGrowth ℱn Pn Tn (fun n ↦ centeredScore
      (scoredOutcome (An n) (Xn n) (Yn n) (m0n n) (m1n n) (pin n))
      (targetATE (Ypotn n) (Pn n))) vLow)
    (hσ_sm : ∀ n, StronglyMeasurable[ℱn n 0] (σ n)) (hvLowσ : 0 < vLowσ)
    (hσ_lb : ∀ n, ∀ᵐ ω ∂Pn n, vLowσ * ((Tn n).card : ℝ) ≤ σ n ω ^ 2)
    (hσ_nn : ∀ n, ∀ᵐ ω ∂Pn n, 0 ≤ σ n ω)
    (hV_div_σ : ∀ η > 0, Tendsto (fun n ↦ (Pn n).real {ω | η ≤ |predQuadVar (ℱn n) (Pn n) (Tn n)
      (centeredScore (scoredOutcome (An n) (Xn n) (Yn n) (m0n n) (m1n n) (pin n))
        (targetATE (Ypotn n) (Pn n))) ω / σ n ω ^ 2 - 1|}) atTop (𝓝 0))
    (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution (fun n ω ↦ scoreSum (Tn n) (centeredScore
        (scoredOutcome (An n) (Xn n) (Yn n) (m0n n) (m1n n) (pin n))
        (targetATE (Ypotn n) (Pn n))) ω / √(realizedQuadVar (Tn n) (centeredScore
          (scoredOutcome (An n) (Xn n) (Yn n) (m0n n) (m1n n) (pin n))
          (targetATE (Ypotn n) (Pn n))) ω)) atTop Z Pn P' := by
  let ξn : (n : ℕ) → ℕ → Ωs n → ℝ := fun n ↦
    centeredScore (scoredOutcome (An n) (Xn n) (Yn n) (m0n n) (m1n n) (pin n))
      (targetATE (Ypotn n) (Pn n))
  have hMDS : IsMartingaleDiffArray (zeroPadScored Tn ξn) ℱn hn Pn := by
    rw [zeroPadScored_def]
    exact isMartingaleDiffArray_centeredScore hXn hAn hYpotn hpin hGn hDet hSUTVA hIID hLog
      hExog hSeq hOverlap hMom hPred hNuis hAdapt
  obtain ⟨C4, _, hcent, _⟩ := fourth_moment_data_of_standing (ℱn := ℱn)
    hAn hpin hSUTVA hIID hMom hMY_nn hMY hOverlap hNuis
  obtain ⟨hvLow, hCard, hVG_prob⟩ := (hasVarGrowth_iff ..).mp hVG
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hCard.eventually (eventually_ge_atTop 1))
  have hDet' : IsDeterministicScoredSet (fun n ↦ Tn (n + N₀)) (fun n ↦ hn (n + N₀)) :=
    (isDeterministicScoredSet_iff ..).mpr fun n ↦ (isDeterministicScoredSet_iff ..).mp hDet (n + N₀)
  have hTn_ne' : ∀ n, (Tn (n + N₀)).Nonempty :=
    fun n ↦ Finset.card_pos.mp (hN₀ (n + N₀) (Nat.le_add_left N₀ n))
  have hMDS' : IsMartingaleDiffArray (zeroPadScored (fun n ↦ Tn (n + N₀)) (fun n ↦ ξn (n + N₀)))
      (fun n ↦ ℱn (n + N₀)) (fun n ↦ hn (n + N₀)) (fun n ↦ Pn (n + N₀)) := by
    have hMDS_raw := hMDS
    rw [zeroPadScored_def] at hMDS_raw ⊢
    exact isMartingaleDiffArray_iff.mpr fun n j hj ↦
      isMartingaleDiffArray_iff.mp hMDS_raw (n + N₀) j hj
  have hVG' : HasVarGrowth (fun n ↦ ℱn (n + N₀)) (fun n ↦ Pn (n + N₀)) (fun n ↦ Tn (n + N₀))
      (fun n ↦ ξn (n + N₀)) vLow := (hasVarGrowth_iff ..).mpr
    ⟨hvLow, hCard.comp (tendsto_add_atTop_nat N₀), hVG_prob.comp (tendsto_add_atTop_nat N₀)⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := tendsto_condStab_of_predQuadVar_div hDet' hTn_ne' hMDS'
    (fun n t ht ↦ (hcent (n + N₀) t ht).1) (fun n t ht ↦ (hcent (n + N₀) t ht).2)
    hVG' (fun n ↦ hσ_sm (n + N₀)) hvLowσ (fun n ↦ hσ_lb (n + N₀)) (fun n ↦ hσ_nn (n + N₀))
    (fun η hη ↦ (hV_div_σ η hη).comp (tendsto_add_atTop_nat N₀))
  have hclt := hMDS'.tendstoInDistribution_div_sqrt_of_condStab (fun n ↦ hσ_sm (n + N₀))
    h1 h2 h3 h4 h5 hZ
  have hφ_aem := aemeasurable_scoredOutcome_of_adapt (Pn := Pn) hPred hAdapt
  have h_aem (n : ℕ) : AEMeasurable (fun ω ↦
      scoreSum (Tn n) (ξn n) ω / √(realizedQuadVar (Tn n) (ξn n) ω)) (Pn n) :=
    (aemeasurable_scoreSum_centered (targetATE (Ypotn n) (Pn n)) (hφ_aem n)).div
      (Real.continuous_sqrt.measurable.comp_aemeasurable
        (aemeasurable_realizedQuadVar_centered (targetATE (Ypotn n) (Pn n)) (hφ_aem n)))
  have hS_eq (n : ℕ) (ω : Ωs (n + N₀)) :=
    sum_range_zeroPadScored_eq_scoreSum hDet' (fun n ↦ ξn (n + N₀)) n ω
  have hQ_eq (n : ℕ) (ω : Ωs (n + N₀)) :=
    sum_range_zeroPadScored_sq_eq_realizedQuadVar hDet' (fun n ↦ ξn (n + N₀)) n ω
  refine ⟨h_aem, hclt.aemeasurable_limit, (tendsto_add_atTop_iff_nat N₀).mp ?_⟩
  refine hclt.tendsto.congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
  dsimp only [ProbabilityMeasure.coe_mk]
  congr 1; ext ω; rw [hS_eq n ω, hQ_eq n ω]

/-- **Repaired `thm:studentized` (conditional-stabilization varying-space studentized inference)**:
under conditional stabilization relative to `σ_n`, `S_𝒯 / √((|𝒯|-1)V̂)`,
`√|𝒯|(θ̂ - θ_0)/√V̂`, and `(θ̂ - θ_0)/SÊ` converge in distribution to `N(0, 1)`, and the Wald
confidence interval achieves asymptotic coverage `1 - α`. -/
theorem tendstoInDistribution_studentized_of_condStab
    {Ωs : ℕ → Type*} {𝒳 Ω' : Type*} [mΩs : ∀ n, MeasurableSpace (Ωs n)]
    [∀ n, StandardBorelSpace (Ωs n)] [MeasurableSpace 𝒳] [MeasurableSpace Ω']
    {Pn : (n : ℕ) → Measure (Ωs n)} [∀ n, IsProbabilityMeasure (Pn n)]
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {ℱn : (n : ℕ) → Filtration ℕ (mΩs n)}
    {Xn : (n : ℕ) → ℕ → Ωs n → 𝒳} {An : (n : ℕ) → ℕ → Ωs n → Bool}
    {Yn pin : (n : ℕ) → ℕ → Ωs n → ℝ} {Ypotn : (n : ℕ) → ℕ → Bool → Ωs n → ℝ}
    {m0n m1n : (n : ℕ) → ℕ → Ωs n → 𝒳 → ℝ} {Tn : ℕ → Finset ℕ} {hn : ℕ → ℕ}
    {σ : (n : ℕ) → Ωs n → ℝ} {Z : Ω' → ℝ} {ε C_nuis M_Y vLow vLowσ : ℝ}
    (hXn : ∀ n s, Measurable (Xn n s)) (hAn : ∀ n s, Measurable (An n s))
    (hYpotn : ∀ n s a, Measurable (Ypotn n s a)) (hpin : ∀ n s, Measurable (pin n s))
    (hGn : ∀ n s, preTreatSigma (ℱn n) (Xn n) (pin n) s ≤ mΩs n)
    (hDet : IsDeterministicScoredSet Tn hn)
    (hAdapt : ∀ n, ∀ t ∈ Tn n, Measurable[ℱn n t] (Xn n t) ∧ Measurable[ℱn n t] (An n t) ∧
      Measurable[ℱn n t] (Yn n t) ∧ Measurable[ℱn n t] (pin n t))
    (hSUTVA : ∀ n, IsSUTVA (An n) (Yn n) (Ypotn n) (Pn n) (Tn n))
    (hIID : ∀ n, IsIIDArrivals (ℱn n) (Xn n) (Ypotn n) (Pn n) (Tn n))
    (hLog : ∀ n, IsLoggingIntegrity (ℱn n) (Xn n) (An n) (pin n) (Pn n) (Tn n))
    (hExog : ∀ n, IsExogenousPropensity (ℱn n) (Xn n) (Ypotn n) (pin n) (Pn n) (hXn n) (Tn n))
    (hSeq : ∀ n, IsSeqRandomized (ℱn n) (Xn n) (An n) (Ypotn n) (pin n) (Pn n) (hGn n) (Tn n))
    (hOverlap : ∀ n, HasOverlap (pin n) (Pn n) (Tn n) ε)
    (hMom : ∀ n, HasOutcomeMoments (Ypotn n) (Pn n))
    (hMY_nn : 0 ≤ M_Y) (hMY : ∀ n a, ∫ ω, |Ypotn n 1 a ω| ^ (4 : ℕ) ∂Pn n ≤ M_Y)
    (hPred : ∀ n, IsPredictableNuis (ℱn n) (m0n n) (m1n n) (Tn n))
    (hNuis : HasNuisStability Xn m0n m1n Pn Tn C_nuis)
    (hVG : HasVarGrowth ℱn Pn Tn (fun n ↦ centeredScore
      (scoredOutcome (An n) (Xn n) (Yn n) (m0n n) (m1n n) (pin n))
      (targetATE (Ypotn n) (Pn n))) vLow)
    (hσ_sm : ∀ n, StronglyMeasurable[ℱn n 0] (σ n)) (hvLowσ : 0 < vLowσ)
    (hσ_lb : ∀ n, ∀ᵐ ω ∂Pn n, vLowσ * ((Tn n).card : ℝ) ≤ σ n ω ^ 2)
    (hσ_nn : ∀ n, ∀ᵐ ω ∂Pn n, 0 ≤ σ n ω)
    (hV_div_σ : ∀ η > 0, Tendsto (fun n ↦ (Pn n).real {ω | η ≤ |predQuadVar (ℱn n) (Pn n) (Tn n)
      (centeredScore (scoredOutcome (An n) (Xn n) (Yn n) (m0n n) (m1n n) (pin n))
        (targetATE (Ypotn n) (Pn n))) ω / σ n ω ^ 2 - 1|}) atTop (𝓝 0))
    (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution (fun n ω ↦ scoreSum (Tn n) (centeredScore
        (scoredOutcome (An n) (Xn n) (Yn n) (m0n n) (m1n n) (pin n))
        (targetATE (Ypotn n) (Pn n))) ω / √((((Tn n).card : ℝ) - 1) * sampleVarEst (Tn n)
          (scoredOutcome (An n) (Xn n) (Yn n) (m0n n) (m1n n) (pin n)) ω)) atTop Z Pn P' ∧
    TendstoInDistribution (fun n ω ↦ √((Tn n).card : ℝ) * (ateEst (Tn n)
        (scoredOutcome (An n) (Xn n) (Yn n) (m0n n) (m1n n) (pin n)) ω -
        targetATE (Ypotn n) (Pn n)) / √(sampleVarEst (Tn n)
          (scoredOutcome (An n) (Xn n) (Yn n) (m0n n) (m1n n) (pin n)) ω)) atTop Z Pn P' ∧
    TendstoInDistribution (fun n ω ↦ (ateEst (Tn n)
        (scoredOutcome (An n) (Xn n) (Yn n) (m0n n) (m1n n) (pin n)) ω -
        targetATE (Ypotn n) (Pn n)) / waldSE (Tn n) (sampleVarEst (Tn n)
          (scoredOutcome (An n) (Xn n) (Yn n) (m0n n) (m1n n) (pin n))) ω) atTop Z Pn P' ∧
    ∀ α ∈ Set.Ioo (0 : ℝ) 1, Tendsto (fun n ↦ (Pn n).real {ω | inWaldCI (Tn n)
        (ateEst (Tn n) (scoredOutcome (An n) (Xn n) (Yn n) (m0n n) (m1n n) (pin n)))
        (sampleVarEst (Tn n) (scoredOutcome (An n) (Xn n) (Yn n) (m0n n) (m1n n) (pin n)))
        ((gaussianReal 0 1).quantile (1 - α / 2)) (targetATE (Ypotn n) (Pn n)) ω})
      atTop (𝓝 (1 - α)) :=
  tendstoInDistribution_studentized_of_selfNorm
    (aemeasurable_scoredOutcome_of_adapt hPred hAdapt) ((hasVarGrowth_iff ..).mp hVG).2.1
    (tendstoInDistribution_scoreSum_div_sqrt_realizedQuadVar_of_condStab hXn hAn hYpotn hpin hGn
      hDet hAdapt hSUTVA hIID hLog hExog hSeq hOverlap hMom hMY_nn hMY hPred hNuis hVG hσ_sm
      hvLowσ hσ_lb hσ_nn hV_div_σ hZ)
    hZ

end StudentizedMain

/-! ### Design A Random-Variance Non-Vacuity Witness (`sec:sim_A`) -/

section DesignAWitness

@[instance_reducible]
private def mCoord (S : Set (ℕ × Fin 3)) : MeasurableSpace (ℕ → Fin 3 → ℝ) :=
  MeasurableSpace.comap (fun ω (p : S) ↦ ω p.1.1 p.1.2) inferInstance

private lemma measurable_coord_mCoord {S : Set (ℕ × Fin 3)} {t : ℕ} {j : Fin 3} (hp : (t, j) ∈ S) :
    Measurable[mCoord S] (fun ω : ℕ → Fin 3 → ℝ ↦ ω t j) :=
  (measurable_pi_apply (⟨(t, j), hp⟩ : S)).comp
    (@comap_measurable _ _ MeasurableSpace.pi (fun (ω : ℕ → Fin 3 → ℝ) (p : S) ↦ ω p.1.1 p.1.2))

private lemma measurable_bool_and {Ω : Type*} {m : MeasurableSpace Ω} {f g : Ω → Bool}
    (hf : Measurable[m] f) (hg : Measurable[m] g) : Measurable[m] (fun ω ↦ f ω && g ω) := by
  have heq : (fun ω ↦ f ω && g ω) = fun ω ↦ if f ω = true then g ω else false := by
    ext ω; cases f ω <;> rfl
  rw [heq]; exact Measurable.ite (hf (measurableSet_singleton true)) hg measurable_const

private lemma indep_of_disjoint_coordSet {P₀ : Measure (ℕ → Fin 3 → ℝ)}
    (hind : iIndepFun (fun (p : ℕ × Fin 3) ω ↦ ω p.1 p.2) P₀)
    {S T : Set (ℕ × Fin 3)} (hST : Disjoint S T) {m₁ m₂ : MeasurableSpace (ℕ → Fin 3 → ℝ)}
    (hm₁ : m₁ ≤ mCoord S) (hm₂ : m₂ ≤ mCoord T) : Indep m₁ m₂ P₀ := by
  have hind_set := hind.indepFun_set S T hST
    (fun p ↦ (measurable_pi_apply p.2).comp (measurable_pi_apply p.1))
  rw [IndepFun_iff_Indep] at hind_set
  exact indep_of_indep_of_le hind_set hm₁ hm₂

/-- **Design A non-vacuity witness (`sec:sim_A`)**: on `Ω₀ := ℕ → Fin 3 → ℝ` equipped with i.i.d.
3-coordinate Rademacher triples, burn-in `t = 1` (`π_1 = 1/2`), post-burn-in scored set
`𝒯_n = {2, ..., n + 2}` (`h_n = n + 2`), regime-dependent executed propensity
`π_t = 1/2` if `A_1 = 1` and `π_t = 1/4` if `A_1 = 0`, potential outcomes `Y_t(0) = η_t`,
`Y_t(1) = 3 η_t`, and zero nuisances, ALL standing assumptions hold wrt `dataFiltration`,
`V_𝒯^2 / |𝒯_n| →^P v` with bimodal `v ∈ {20, 112/3}` (`P₀{v = 20} = P₀{v = 112/3} = 1/2`),
NO deterministic `IsVarStabilized` limit exists, yet `S_𝒯 / √Q_𝒯 ⇒ N(0, 1)`,
`√|𝒯_n|(θ̂_n - θ_0)/√V̂_n ⇒ N(0, 1)`, and Wald confidence intervals achieve asymptotic coverage
`1 - α`. -/
theorem exists_designA_randomVar_studentized_witness :
    Nontrivial (ℕ → Fin 3 → ℝ) ∧ Nontrivial ℝ ∧
      ∃ (P₀ : ProbabilityMeasure (ℕ → Fin 3 → ℝ))
        (X : ℕ → (ℕ → Fin 3 → ℝ) → Unit) (A : ℕ → (ℕ → Fin 3 → ℝ) → Bool)
        (Y pi : ℕ → (ℕ → Fin 3 → ℝ) → ℝ) (Ypot : ℕ → Bool → (ℕ → Fin 3 → ℝ) → ℝ)
        (m0 m1 : ℕ → (ℕ → Fin 3 → ℝ) → Unit → ℝ)
        (Tn : ℕ → Finset ℕ) (hn : ℕ → ℕ) (v : (ℕ → Fin 3 → ℝ) → ℝ)
        (hX : ∀ t, Measurable (X t)) (hA : ∀ t, Measurable (A t))
        (hY : ∀ t, Measurable (Y t)) (hpi : ∀ t, Measurable (pi t)),
        IsDeterministicScoredSet Tn hn ∧
        (∀ n, IsSUTVA A Y Ypot (P₀ : Measure _) (Tn n)) ∧
        (∀ n, IsIIDArrivals (dataFiltration X A Y pi hX hA hY hpi) X Ypot (P₀ : Measure _)
          (Tn n)) ∧
        (∀ n, IsLoggingIntegrity (dataFiltration X A Y pi hX hA hY hpi) X A pi (P₀ : Measure _)
          (Tn n)) ∧
        (∀ n, IsExogenousPropensity (dataFiltration X A Y pi hX hA hY hpi) X Ypot pi
          (P₀ : Measure _) hX (Tn n)) ∧
        (∀ n, IsSeqRandomized (dataFiltration X A Y pi hX hA hY hpi) X A Ypot pi (P₀ : Measure _)
          (fun s ↦ preTreatSigma_le _ (hX s) (hpi s)) (Tn n)) ∧
        (∃ ε > 0, ∀ n, HasOverlap pi (P₀ : Measure _) (Tn n) ε) ∧
        HasOutcomeMoments Ypot (P₀ : Measure _) ∧
        (∀ n, IsPredictableNuis (dataFiltration X A Y pi hX hA hY hpi) m0 m1 (Tn n)) ∧
        (∃ C_nuis : ℝ, HasNuisStability (fun _ ↦ X) (fun _ ↦ m0) (fun _ ↦ m1)
          (fun _ ↦ (P₀ : Measure _)) Tn C_nuis) ∧
        (∃ vLow : ℝ, HasVarGrowth
          (fun _ ↦ dataFiltration X A Y pi hX hA hY hpi) (fun _ ↦ (P₀ : Measure _)) Tn
          (fun _ ↦ centeredScore (scoredOutcome A X Y m0 m1 pi) (targetATE Ypot (P₀ : Measure _)))
          vLow) ∧
        (∀ᵐ ω ∂(P₀ : Measure _), 0 < v ω) ∧
        (P₀ : Measure _).real {ω | v ω = 20} = 1 / 2 ∧
        (P₀ : Measure _).real {ω | v ω = 112 / 3} = 1 / 2 ∧
        (∀ η > 0, Tendsto (fun n ↦ (P₀ : Measure _).real {ω | η ≤
          |predQuadVar (dataFiltration X A Y pi hX hA hY hpi) (P₀ : Measure _) (Tn n)
            (centeredScore (scoredOutcome A X Y m0 m1 pi) (targetATE Ypot (P₀ : Measure _))) ω /
              ((Tn n).card : ℝ) - v ω|}) atTop (𝓝 0)) ∧
        (¬ ∃ V : ℝ, IsVarStabilized
          (fun _ ↦ dataFiltration X A Y pi hX hA hY hpi) (fun _ ↦ (P₀ : Measure _)) Tn
          (fun _ ↦ centeredScore (scoredOutcome A X Y m0 m1 pi) (targetATE Ypot (P₀ : Measure _)))
          V) ∧
        TendstoInDistribution (fun n ω ↦
          scoreSum (Tn n) (centeredScore (scoredOutcome A X Y m0 m1 pi)
            (targetATE Ypot (P₀ : Measure _))) ω /
          √(realizedQuadVar (Tn n) (centeredScore (scoredOutcome A X Y m0 m1 pi)
            (targetATE Ypot (P₀ : Measure _))) ω))
          atTop (id : ℝ → ℝ) (fun _ ↦ (P₀ : Measure _)) (gaussianReal 0 1) ∧
        TendstoInDistribution (fun n ω ↦
          √((Tn n).card : ℝ) * (ateEst (Tn n) (scoredOutcome A X Y m0 m1 pi) ω -
            targetATE Ypot (P₀ : Measure _)) /
          √(sampleVarEst (Tn n) (scoredOutcome A X Y m0 m1 pi) ω))
          atTop (id : ℝ → ℝ) (fun _ ↦ (P₀ : Measure _)) (gaussianReal 0 1) ∧
        (∀ α ∈ Set.Ioo (0 : ℝ) 1,
          Tendsto (fun n ↦ (P₀ : Measure _).real {ω | inWaldCI (Tn n)
            (ateEst (Tn n) (scoredOutcome A X Y m0 m1 pi))
            (sampleVarEst (Tn n) (scoredOutcome A X Y m0 m1 pi))
            ((gaussianReal 0 1).quantile (1 - α / 2)) (targetATE Ypot (P₀ : Measure _)) ω})
            atTop (𝓝 (1 - α))) := by
  classical
  let Ω₀ := ℕ → Fin 3 → ℝ
  let ρ : Measure ℝ := TauCeti.Probability.rademacherMeasure
  let ρ3 : Measure (Fin 3 → ℝ) := Measure.pi (fun _ : Fin 3 ↦ ρ)
  let P₀ : Measure Ω₀ := Measure.infinitePi (fun _ : ℕ ↦ ρ3)
  let X : ℕ → Ω₀ → Unit := fun _ _ ↦ ()
  let U : ℕ → Ω₀ → Bool := fun t ω ↦ if ω t 0 = 1 then true else false
  let V : ℕ → Ω₀ → Bool := fun t ω ↦ if ω t 1 = 1 then true else false
  let η : ℕ → Ω₀ → ℝ := fun t ω ↦ ω t 2
  let A : ℕ → Ω₀ → Bool := fun t ω ↦
    if t ≤ 1 then U t ω else if U 1 ω then U t ω else (U t ω && V t ω)
  let pi : ℕ → Ω₀ → ℝ := fun t ω ↦
    if t ≤ 1 then 1 / 2 else if U 1 ω then 1 / 2 else 1 / 4
  let Ypot : ℕ → Bool → Ω₀ → ℝ := fun t b ω ↦ if b then 3 * η t ω else η t ω
  let Y : ℕ → Ω₀ → ℝ := fun t ω ↦ realizedOutcome (A t) (Ypot t) ω
  let m0 : ℕ → Ω₀ → Unit → ℝ := fun _ _ _ ↦ 0
  let m1 : ℕ → Ω₀ → Unit → ℝ := fun _ _ _ ↦ 0
  let Tn : ℕ → Finset ℕ := fun n ↦ Finset.Icc 2 (n + 2)
  let hn : ℕ → ℕ := fun n ↦ n + 2
  let v : Ω₀ → ℝ := fun ω ↦ if U 1 ω then 20 else 112 / 3
  have hcoord_meas (t : ℕ) (j : Fin 3) : Measurable (fun ω : Ω₀ ↦ ω t j) :=
    (measurable_pi_apply j).comp (measurable_pi_apply t)
  have hU_m {S : Set (ℕ × Fin 3)} {t : ℕ} (h : (t, 0) ∈ S) : Measurable[mCoord S] (U t) :=
    Measurable.ite ((measurable_coord_mCoord h) (measurableSet_singleton 1))
      measurable_const measurable_const
  have hV_m {S : Set (ℕ × Fin 3)} {t : ℕ} (h : (t, 1) ∈ S) : Measurable[mCoord S] (V t) :=
    Measurable.ite ((measurable_coord_mCoord h) (measurableSet_singleton 1))
      measurable_const measurable_const
  have hA_m {S : Set (ℕ × Fin 3)} {t : ℕ} (h1 : (1, 0) ∈ S) (h0 : (t, 0) ∈ S)
      (h1t : (t, 1) ∈ S) : Measurable[mCoord S] (A t) := by
    dsimp only [A]; split_ifs
    · exact hU_m h0
    · exact Measurable.ite ((hU_m h1) (measurableSet_singleton true))
        (hU_m h0) (measurable_bool_and (hU_m h0) (hV_m h1t))
  have hpi_m {S : Set (ℕ × Fin 3)} {t : ℕ} (h1 : (1, 0) ∈ S) : Measurable[mCoord S] (pi t) := by
    dsimp only [pi]; split_ifs
    · exact measurable_const
    · exact Measurable.ite ((hU_m h1) (measurableSet_singleton true))
        measurable_const measurable_const
  have h_univ_le : mCoord Set.univ ≤ (inferInstance : MeasurableSpace Ω₀) :=
    (Measurable.of_eval fun (p : ↥(Set.univ : Set (ℕ × Fin 3))) ↦
      hcoord_meas p.1.1 p.1.2).comap_le
  have hX : ∀ t, Measurable (X t) := fun _ ↦ measurable_const
  have hU_meas (t : ℕ) : Measurable (U t) := (hU_m (mem_univ (t, 0))).mono h_univ_le le_rfl
  have hV_meas (t : ℕ) : Measurable (V t) := (hV_m (mem_univ (t, 1))).mono h_univ_le le_rfl
  have hA (t : ℕ) : Measurable (A t) :=
    (hA_m (mem_univ _) (mem_univ _) (mem_univ _)).mono h_univ_le le_rfl
  have hpi (t : ℕ) : Measurable (pi t) := (hpi_m (mem_univ _)).mono h_univ_le le_rfl
  have hYpot (t : ℕ) (a : Bool) : Measurable (Ypot t a) := by
    cases a
    · exact hcoord_meas t 2
    · exact (measurable_const.mul (hcoord_meas t 2) : Measurable (fun ω ↦ 3 * η t ω))
  have hY (t : ℕ) : Measurable (Y t) := (hA t).realizedOutcome (hYpot t false) (hYpot t true)
  let ℱ : Filtration ℕ inferInstance := dataFiltration X A Y pi hX hA hY hpi
  have hP₀_eq : P₀ = Measure.infinitePi (fun _ : ℕ ↦ Measure.infinitePi (fun _ : Fin 3 ↦ ρ)) := by
    simp only [P₀, ρ3, Measure.infinitePi_eq_pi]
  have h_all_indep : iIndepFun (fun (p : ℕ × Fin 3) (ω : Ω₀) ↦ ω p.1 p.2) P₀ := by
    rw [hP₀_eq]
    exact iIndepFun_uncurry_infinitePi' (fun (_ : ℕ) (_ : Fin 3) ↦ ρ) (fun _ _ ↦ measurable_id)
  have hmp (t : ℕ) (j : Fin 3) : MeasurePreserving (fun ω : Ω₀ ↦ ω t j) P₀ ρ :=
    (measurePreserving_eval (fun _ : Fin 3 ↦ ρ) j).comp
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ρ3) t)
  have hcoord_sq_ae (t : ℕ) (j : Fin 3) : ∀ᵐ ω ∂P₀, ω t j ^ 2 = 1 :=
    (TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
      (hmp t j).map_eq).mono fun _ hω ↦ by rcases hω with h | h <;> simp [h]
  have hcoord_abs_le (t : ℕ) (j : Fin 3) : ∀ᵐ ω ∂P₀, |ω t j| ≤ 1 :=
    (TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
      (hmp t j).map_eq).mono fun _ hω ↦ by rcases hω with h | h <;> simp [h]
  have hcoord_mean (t : ℕ) (j : Fin 3) : ∫ ω, ω t j ∂P₀ = 0 := by
    have hm := integral_map (μ := P₀) (φ := fun ω : Ω₀ ↦ ω t j) (hcoord_meas t j).aemeasurable
      (f := fun u : ℝ ↦ u) measurable_id.aestronglyMeasurable
    rw [(hmp t j).map_eq] at hm
    exact hm.symm.trans TauCeti.Probability.integral_id_rademacherMeasure
  have hcoord_prob (t : ℕ) (j : Fin 3) : P₀ ((fun ω : Ω₀ ↦ ω t j) ⁻¹' {(1 : ℝ)}) = 1 / 2 := by
    rw [← Measure.map_apply (hcoord_meas t j) (measurableSet_singleton 1),
      (hmp t j).map_eq, TauCeti.Probability.rademacherMeasure_singleton]; simp
  have hU_prob (t : ℕ) : P₀ {ω | U t ω = true} = (1 / 2 : ℝ≥0∞) := by
    have hset : {ω : Ω₀ | U t ω = true} = (fun ω ↦ ω t 0) ⁻¹' {(1 : ℝ)} := by
      ext ω; dsimp only [U]; by_cases h : ω t 0 = 1 <;> simp [h]
    rw [hset, hcoord_prob t 0]
  have hUV_prob (t : ℕ) : P₀ {ω | (U t ω && V t ω) = true} = (1 / 4 : ℝ≥0∞) := by
    have hset : {ω : Ω₀ | (U t ω && V t ω) = true} =
        (fun ω ↦ ω t 0) ⁻¹' {(1 : ℝ)} ∩ (fun ω ↦ ω t 1) ⁻¹' {(1 : ℝ)} := by
      ext ω; dsimp only [U, V]
      by_cases h0 : ω t 0 = 1 <;> by_cases h1 : ω t 1 = 1 <;> simp [h0, h1]
    have hind01 := h_all_indep.indepFun (show (t, (0 : Fin 3)) ≠ (t, (1 : Fin 3)) by simp)
    rw [hset, hind01.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton 1)
      (measurableSet_singleton 1), hcoord_prob t 0, hcoord_prob t 1,
      one_div, ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num
  have hℱ_le_lt (t : ℕ) : ℱ (t - 1) ≤ mCoord {p | p.1 < t} := by
    by_cases ht1 : t - 1 = 0
    · simp only [ℱ, dataFiltration_def, ht1, ↓reduceIte]; exact bot_le
    · simp only [ℱ, dataFiltration_def, ht1, ↓reduceIte]
      refine iSup₂_le fun s hs ↦ ?_
      rcases Finset.mem_Icc.mp hs with ⟨hs1, hst⟩
      have h1t : (1, (0 : Fin 3)) ∈ {p : ℕ × Fin 3 | p.1 < t} := by simp; omega
      have hs0 : (s, (0 : Fin 3)) ∈ {p : ℕ × Fin 3 | p.1 < t} := by simp; omega
      have hs1' : (s, (1 : Fin 3)) ∈ {p : ℕ × Fin 3 | p.1 < t} := by simp; omega
      have hs2 : (s, (2 : Fin 3)) ∈ {p : ℕ × Fin 3 | p.1 < t} := by simp; omega
      have hAs := hA_m h1t hs0 hs1'
      have hYs : Measurable[mCoord {p | p.1 < t}] (Y s) := by
        refine @Measurable.realizedOutcome _ _ (mCoord _) inferInstance (A s) (Ypot s) hAs
          (measurable_coord_mCoord hs2) ?_
        exact (measurable_const.mul (measurable_coord_mCoord hs2) :
          Measurable[mCoord _] (fun ω ↦ 3 * η s ω))
      have hrec : Measurable[mCoord {p | p.1 < t}] (dataRecord X A Y pi s) := by
        rw [dataRecord_def]
        exact (measurable_const : Measurable[mCoord _] (X s)).prodMk
          (hAs.prodMk (hYs.prodMk (hpi_m (t := s) h1t)))
      exact hrec.comap_le
  have hDet : IsDeterministicScoredSet Tn hn :=
    (isDeterministicScoredSet_iff ..).mpr fun n t ht ↦ by
      rcases Finset.mem_Icc.mp ht with ⟨ht2, htn⟩; exact Finset.mem_Icc.mpr ⟨by omega, htn⟩
  have hSUTVA : ∀ n, IsSUTVA A Y Ypot P₀ (Tn n) :=
    fun _ ↦ (isSUTVA_iff ..).mpr fun _ _ ↦ EventuallyEq.rfl
  have hIID : ∀ n, IsIIDArrivals ℱ X Ypot P₀ (Tn n) := fun n ↦ by
    rw [isIIDArrivals_iff]; intro t ht
    have ht2 : 2 ≤ t := (Finset.mem_Icc.mp ht).1
    refine ⟨?_, indep_of_disjoint_coordSet h_all_indep (S := {(t, (2 : Fin 3))})
      (T := {p : ℕ × Fin 3 | p.1 < t}) (Set.disjoint_left.mpr fun p hp1 hp2 ↦ by
        rcases Set.mem_singleton_iff.mp hp1 with rfl
        simp only [Set.mem_ofPred_eq] at hp2; omega) ?_ (hℱ_le_lt t)⟩
    · have hid2 : IdentDistrib (fun ω : Ω₀ ↦ ω t 2) (fun ω : Ω₀ ↦ ω 1 2) P₀ P₀ :=
        ⟨(hcoord_meas t 2).aemeasurable, (hcoord_meas 1 2).aemeasurable,
          (hmp t 2).map_eq.trans (hmp 1 2).map_eq.symm⟩
      exact hid2.comp
        (measurable_const.prodMk (measurable_id.prodMk (measurable_const.mul measurable_id)))
    · have ht2_mem : (t, (2 : Fin 3)) ∈ ({(t, (2 : Fin 3))} : Set (ℕ × Fin 3)) := rfl
      exact ((measurable_const : Measurable[mCoord _] (X t)).prodMk
        ((measurable_coord_mCoord ht2_mem).prodMk
          (measurable_const.mul (measurable_coord_mCoord ht2_mem) :
            Measurable[mCoord _] (fun ω ↦ 3 * η t ω)))).comap_le
  have hA1_ℱ (t : ℕ) (ht2 : 2 ≤ t) : Measurable[ℱ (t - 1)] (A 1) :=
    measurable_A_dataFiltration X A Y pi hX hA hY hpi le_rfl (by omega : 1 ≤ t - 1)
  have hU1_eq_A1 : U 1 = A 1 := by ext ω; simp [A]
  have hpi_ℱ (t : ℕ) (ht2 : 2 ≤ t) : Measurable[ℱ (t - 1)] (pi t) := by
    have hpi_eq : pi t = fun ω ↦ if A 1 ω then 1 / 2 else 1 / 4 := by
      ext ω; simp [pi, show ¬ t ≤ 1 by omega, hU1_eq_A1]
    rw [hpi_eq]
    exact Measurable.ite ((hA1_ℱ t ht2) (measurableSet_singleton true))
      measurable_const measurable_const
  have hpreTreat_eq (t : ℕ) (ht2 : 2 ≤ t) : preTreatSigma ℱ X pi t = ℱ (t - 1) := by
    have hX_le : MeasurableSpace.comap (X t) inferInstance ≤ ℱ (t - 1) :=
      (measurable_const : Measurable[ℱ (t - 1)] (X t)).comap_le
    rw [preTreatSigma_def, sup_eq_left.mpr hX_le, sup_eq_left.mpr (hpi_ℱ t ht2).comap_le]
  have hExog : ∀ n, IsExogenousPropensity ℱ X Ypot pi P₀ hX (Tn n) :=
    fun n ↦ (isExogenousPropensity_iff ..).mpr fun t ht ↦
      condIndep_preTreatSigma_of_pi_le ℱ X Ypot pi P₀ hX (hYpot t false) (hYpot t true)
        ((hpi_ℱ t (Finset.mem_Icc.mp ht).1).mono le_sup_left le_rfl)
        (((isIIDArrivals_iff ..).mp (hIID n) t ht).2)
  have hLog : ∀ n, IsLoggingIntegrity ℱ X A pi P₀ (Tn n) :=
    fun n ↦ (isLoggingIntegrity_iff ..).mpr fun t ht ↦ by
      have ht2 : 2 ≤ t := (Finset.mem_Icc.mp ht).1
      refine ⟨(comap_measurable (pi t)).mono (comap_pi_le_preTreatSigma ℱ X pi t) le_rfl,
        .of_forall fun ω ↦ by dsimp only [pi]; split_ifs <;> norm_num, ?_⟩
      rw [propensityScore_def, hpreTreat_eq t ht2]
      let ind1 : Ω₀ → ℝ := {ω' | U 1 ω' = true}.indicator (fun _ ↦ (1 : ℝ))
      let ind0 : Ω₀ → ℝ := {ω' | U 1 ω' = false}.indicator (fun _ ↦ (1 : ℝ))
      let indU : Ω₀ → ℝ := {ω' | U t ω' = true}.indicator (fun _ ↦ (1 : ℝ))
      let indUV : Ω₀ → ℝ := {ω' | (U t ω' && V t ω') = true}.indicator (fun _ ↦ (1 : ℝ))
      have hind1_sm : StronglyMeasurable[ℱ (t - 1)] ind1 :=
        stronglyMeasurable_const.indicator
          ((hU1_eq_A1 ▸ hA1_ℱ t ht2) (measurableSet_singleton true))
      have hind0_sm : StronglyMeasurable[ℱ (t - 1)] ind0 :=
        stronglyMeasurable_const.indicator
          ((hU1_eq_A1 ▸ hA1_ℱ t ht2) (measurableSet_singleton false))
      have hdecomp : {ω' | A t ω' = true}.indicator (fun _ ↦ (1 : ℝ)) =
          ind1 * indU + ind0 * indUV := by
        ext ω; simp only [Pi.add_apply, Pi.mul_apply, ind1, ind0, indU, indUV, A,
          show ¬ t ≤ 1 by omega, ↓reduceIte]
        by_cases h1 : U 1 ω = true <;> by_cases hUω : U t ω = true <;>
          by_cases hVω : V t ω = true <;> simp [h1, hUω, hVω]
      have hindU_meas : Measurable indU :=
        measurable_const.indicator ((hU_meas t) (measurableSet_singleton true))
      have hindUV_meas : Measurable indUV := measurable_const.indicator
        ((measurable_bool_and (hU_meas t) (hV_meas t)) (measurableSet_singleton true))
      have hU_indep : Indep (MeasurableSpace.comap indU inferInstance) (ℱ (t - 1)) P₀ :=
        indep_of_disjoint_coordSet h_all_indep (S := {(t, (0 : Fin 3))})
          (T := {p : ℕ × Fin 3 | p.1 < t}) (Set.disjoint_left.mpr fun p hp1 hp2 ↦ by
            rcases Set.mem_singleton_iff.mp hp1 with rfl
            simp only [Set.mem_ofPred_eq] at hp2; omega)
          (measurable_const.indicator ((hU_m rfl) (measurableSet_singleton true))).comap_le
          (hℱ_le_lt t)
      have hUV_indep : Indep (MeasurableSpace.comap indUV inferInstance) (ℱ (t - 1)) P₀ :=
        indep_of_disjoint_coordSet h_all_indep (S := {(t, (0 : Fin 3)), (t, (1 : Fin 3))})
          (T := {p : ℕ × Fin 3 | p.1 < t}) (Set.disjoint_left.mpr fun p hp1 hp2 ↦ by
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp1
            rcases hp1 with rfl | rfl <;> (simp only [Set.mem_ofPred_eq] at hp2; omega))
          (measurable_const.indicator ((measurable_bool_and (hU_m (Or.inl rfl))
            (hV_m (Or.inr rfl))) (measurableSet_singleton true))).comap_le (hℱ_le_lt t)
      have hindU_int : Integrable indU P₀ :=
        (integrable_const (1 : ℝ)).indicator ((hU_meas t) (measurableSet_singleton true))
      have hindUV_int : Integrable indUV P₀ := (integrable_const (1 : ℝ)).indicator
        ((measurable_bool_and (hU_meas t) (hV_meas t)) (measurableSet_singleton true))
      have hceU : P₀[indU | ℱ (t - 1)] =ᵐ[P₀] fun _ ↦ (1 / 2 : ℝ) := by
        refine (condExp_indep_eq hindU_meas.comap_le (ℱ.le (t - 1))
          (comap_measurable indU).stronglyMeasurable hU_indep).trans (.of_eq (funext fun _ ↦ ?_))
        dsimp only [indU]
        change ∫ x, (U t ⁻¹' {true}).indicator 1 x ∂P₀ = 1 / 2
        rw [integral_indicator_one ((hU_meas t) (measurableSet_singleton true)),
          measureReal_def, show U t ⁻¹' {(true : Bool)} = {ω | U t ω = true} from rfl,
          hU_prob t]
        norm_num
      have hceUV : P₀[indUV | ℱ (t - 1)] =ᵐ[P₀] fun _ ↦ (1 / 4 : ℝ) := by
        refine (condExp_indep_eq hindUV_meas.comap_le (ℱ.le (t - 1))
          (comap_measurable indUV).stronglyMeasurable hUV_indep).trans (.of_eq (funext fun _ ↦ ?_))
        dsimp only [indUV]
        change ∫ x, ((fun ω ↦ U t ω && V t ω) ⁻¹' {true}).indicator 1 x ∂P₀ = 1 / 4
        rw [integral_indicator_one ((measurable_bool_and (hU_meas t) (hV_meas t))
          (measurableSet_singleton true)), measureReal_def,
          show (fun ω ↦ U t ω && V t ω) ⁻¹' {(true : Bool)} =
            {ω | (U t ω && V t ω) = true} from rfl, hUV_prob t]
        norm_num
      have hind1_bdd : ∀ᵐ ω ∂P₀, ‖ind1 ω‖ ≤ 1 := .of_forall fun ω ↦ by
        simpa only [norm_one] using norm_indicator_le_norm_self (fun _ ↦ (1 : ℝ)) ω
      have hind0_bdd : ∀ᵐ ω ∂P₀, ‖ind0 ω‖ ≤ 1 := .of_forall fun ω ↦ by
        simpa only [norm_one] using norm_indicator_le_norm_self (fun _ ↦ (1 : ℝ)) ω
      rw [hdecomp]
      refine (condExp_add (hindU_int.bdd_mul (hind1_sm.mono (ℱ.le (t - 1))).aestronglyMeasurable
        hind1_bdd) (hindUV_int.bdd_mul (hind0_sm.mono (ℱ.le (t - 1))).aestronglyMeasurable
        hind0_bdd) (ℱ (t - 1))).trans ?_
      filter_upwards [condExp_stronglyMeasurable_mul_of_bound (ℱ.le (t - 1)) hind1_sm hindU_int 1
          hind1_bdd, condExp_stronglyMeasurable_mul_of_bound (ℱ.le (t - 1)) hind0_sm hindUV_int 1
          hind0_bdd, hceU, hceUV] with ω h1 h0 hUω hUVω
      change P₀[ind1 * indU | ℱ (t - 1)] ω + P₀[ind0 * indUV | ℱ (t - 1)] ω = pi t ω
      rw [h1, h0]
      simp only [Pi.mul_apply, hUω, hUVω]
      dsimp only [ind1, ind0, pi]; split_ifs with hle h1U
      · omega
      · simp [h1U]
      · simp [h1U]
  have hSeq : ∀ n, IsSeqRandomized ℱ X A Ypot pi P₀
      (fun s ↦ preTreatSigma_le _ (hX s) (hpi s)) (Tn n) :=
    fun n ↦ (isSeqRandomized_iff ..).mpr fun t ht ↦ by
      have ht2 : 2 ≤ t := (Finset.mem_Icc.mp ht).1
      rw [isUnconfounded_iff]
      refine TauCeti.Probability.condIndep_of_indicator_condExp_eq
        (hA t).comap_le (preTreatSigma_le ℱ (hX t) (hpi t))
        ((hYpot t false).prodMk (hYpot t true)).comap_le fun H hH ↦ ?_
      let S_A : Set (ℕ × Fin 3) := {p | p.1 < t ∨ (p.1 = t ∧ p.2 ≠ 2)}
      have hdisj : Disjoint S_A {(t, (2 : Fin 3))} := Set.disjoint_left.mpr fun p hp1 hp2 ↦ by
        rcases Set.mem_singleton_iff.mp hp2 with rfl
        rcases hp1 with hlt | ⟨_, hne⟩ <;> simp_all
      have hG_le : preTreatSigma ℱ X pi t ≤ mCoord S_A := by
        rw [hpreTreat_eq t ht2]
        have hm : Measurable[mCoord S_A]
            (fun (ω : Ω₀) (p : ↥{p : ℕ × Fin 3 | p.1 < t}) ↦ ω p.1.1 p.1.2) :=
          @Measurable.of_eval _ _ _ (mCoord S_A) _ _ fun p ↦ measurable_coord_mCoord (Or.inl p.2)
        exact (hℱ_le_lt t).trans hm.comap_le
      have hA_le : MeasurableSpace.comap (A t) inferInstance ≤ mCoord S_A :=
        (hA_m (Or.inl (by omega)) (Or.inr ⟨rfl, by simp⟩) (Or.inr ⟨rfl, by simp⟩)).comap_le
      have hY_le : MeasurableSpace.comap (fun ω ↦ (Ypot t false ω, Ypot t true ω)) inferInstance ≤
          mCoord {(t, (2 : Fin 3))} := by
        have hm2 : (t, (2 : Fin 3)) ∈ ({(t, (2 : Fin 3))} : Set (ℕ × Fin 3)) := rfl
        exact ((measurable_coord_mCoord hm2).prodMk
          (measurable_const.mul (measurable_coord_mCoord hm2) :
            Measurable[mCoord _] (fun ω ↦ 3 * η t ω))).comap_le
      have hind_AG := indep_of_disjoint_coordSet h_all_indep hdisj (sup_le hA_le hG_le) hY_le
      have hind_G := indep_of_indep_of_le_left hind_AG le_sup_right
      have hH_sm : StronglyMeasurable[MeasurableSpace.comap
          (fun ω ↦ (Ypot t false ω, Ypot t true ω)) inferInstance]
          (H.indicator (fun _ ↦ (1 : ℝ))) := (measurable_const.indicator hH).stronglyMeasurable
      have hce1 := condExp_indep_eq ((hYpot t false).prodMk (hYpot t true)).comap_le
        (sup_le (hA t).comap_le (preTreatSigma_le ℱ (hX t) (hpi t))) hH_sm hind_AG.symm
      have hce2 := condExp_indep_eq ((hYpot t false).prodMk (hYpot t true)).comap_le
        (preTreatSigma_le ℱ (hX t) (hpi t)) hH_sm hind_G.symm
      exact hce1.trans hce2.symm
  have hOverlap : ∃ ε > 0, ∀ n, HasOverlap pi P₀ (Tn n) ε :=
    ⟨1 / 4, by norm_num, fun _ ↦ (hasOverlap_iff ..).mpr
      ⟨by norm_num, fun _ _ ↦ .of_forall fun _ ↦ by dsimp only [pi]; split_ifs <;> norm_num⟩⟩
  have hMom : HasOutcomeMoments Ypot P₀ := (hasOutcomeMoments_iff ..).mpr fun a ↦ by
    refine MemLp.of_bound (hYpot 1 a).aestronglyMeasurable 3 ?_
    filter_upwards [hcoord_abs_le 1 2] with ω hω
    cases a <;> simp only [Ypot, η, Bool.false_eq_true, ↓reduceIte, Real.norm_eq_abs, abs_mul,
      show |(3 : ℝ)| = 3 by norm_num] <;> linarith
  have hMY : ∀ a : Bool, ∫ ω, |Ypot 1 a ω| ^ (4 : ℕ) ∂P₀ ≤ 81 := fun a ↦ by
    have ha4 : Integrable (fun ω ↦ |Ypot 1 a ω| ^ (4 : ℕ)) P₀ := by
      simpa only [Real.norm_eq_abs, show (4 : ℝ≥0∞).toReal = ((4 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast] using
        ((hasOutcomeMoments_iff ..).mp hMom a).integrable_norm_rpow (by norm_num) (by norm_num)
    refine (integral_mono_ae ha4 (integrable_const (81 : ℝ)) ?_).trans_eq (by simp)
    filter_upwards [hcoord_abs_le 1 2] with ω hω
    cases a <;> simp only [Ypot, η, Bool.false_eq_true, ↓reduceIte, abs_mul,
      show |(3 : ℝ)| = 3 by norm_num]
    · exact (pow_le_one₀ (abs_nonneg _) hω).trans (by norm_num)
    · calc (3 * |ω 1 2|) ^ 4 = 81 * |ω 1 2| ^ 4 := by ring
        _ ≤ 81 * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (abs_nonneg _) hω) (by norm_num)
        _ = 81 := mul_one 81
  have hPred : ∀ n, IsPredictableNuis ℱ m0 m1 (Tn n) := fun _ ↦
    (isPredictableNuis_iff ..).mpr fun _ _ ↦
      ⟨stronglyMeasurable_const, stronglyMeasurable_const⟩
  have hNuis : HasNuisStability (fun _ ↦ X) (fun _ ↦ m0) (fun _ ↦ m1) (fun _ ↦ P₀) Tn 0 :=
    (hasNuisStability_iff ..).mpr ⟨le_rfl, fun _ _ _ ↦ by
      dsimp only [m0, m1]; exact ⟨⟨MemLp.zero, by simp⟩, ⟨MemLp.zero, by simp⟩⟩⟩
  have hθ0 : targetATE Ypot P₀ = 0 := by
    rw [targetATE_def, avgTreatmentEffect_eq_sub
      (((hasOutcomeMoments_iff ..).mp hMom false).integrable (by norm_num))
      (((hasOutcomeMoments_iff ..).mp hMom true).integrable (by norm_num))]
    have h1 : ∫ ω, Ypot 1 true ω ∂P₀ = 0 := by
      simp only [Ypot, η, ↓reduceIte, integral_const_mul, hcoord_mean 1 2, mul_zero]
    have h0 : ∫ ω, Ypot 1 false ω ∂P₀ = 0 := by
      simp only [Ypot, η, Bool.false_eq_true, ↓reduceIte, hcoord_mean 1 2]
    rw [h1, h0, sub_zero]
  have hpred_ae (n : ℕ) :
      predQuadVar ℱ P₀ (Tn n) (centeredScore (scoredOutcome A X Y m0 m1 pi)
        (targetATE Ypot P₀)) =ᵐ[P₀] fun ω ↦ ((Tn n).card : ℝ) * v ω := by
    have hstep (t : ℕ) (ht : t ∈ Tn n) :
        P₀[fun ω' ↦ centeredScore (scoredOutcome A X Y m0 m1 pi) (targetATE Ypot P₀) t ω' ^ 2 |
          ℱ (t - 1)] =ᵐ[P₀] v := by
      have ht2 : 2 ≤ t := (Finset.mem_Icc.mp ht).1
      have hpi_not1 : ¬ t ≤ 1 := by omega
      have hsq_ae : (fun ω' ↦ centeredScore (scoredOutcome A X Y m0 m1 pi)
            (targetATE Ypot P₀) t ω' ^ 2) =ᵐ[P₀]
          fun ω' ↦ (9 / pi t ω' ^ 2) * trtIndReal (A t) ω' +
            (1 / (1 - pi t ω') ^ 2) * (1 - trtIndReal (A t) ω') := by
        filter_upwards [hcoord_sq_ae t 2] with ω hη2
        rw [centeredScore_apply, hθ0, sub_zero, scoredOutcome_apply, drScore_apply,
          trtIndReal_apply]
        dsimp only [m0, m1, Y, Ypot, η]
        rw [realizedOutcome_apply]
        cases hAω : A t ω <;> simp only [hAω, Set.mem_ofPred_eq, Bool.false_eq_true,
          Bool.true_eq_false, not_false_eq_true, Set.indicator_of_mem,
          Set.indicator_of_notMem, ↓reduceIte, zero_div, zero_mul, sub_zero, add_zero, sub_self,
          zero_add, mul_zero]
        · rw [zero_sub, neg_sq, mul_pow, div_pow, one_pow, hη2]
        · rw [mul_pow, div_pow, one_pow, mul_pow, hη2]; ring
      have hc1_sm : StronglyMeasurable[ℱ (t - 1)] (fun ω ↦ 9 / pi t ω ^ 2) :=
        (measurable_const.div ((hpi_ℱ t ht2).pow_const 2)).stronglyMeasurable
      have hc0_sm : StronglyMeasurable[ℱ (t - 1)] (fun ω ↦ 1 / (1 - pi t ω) ^ 2) :=
        (measurable_const.div ((measurable_const.sub (hpi_ℱ t ht2)).pow_const 2)).stronglyMeasurable
      have hc1_bdd : ∀ ω, ‖9 / pi t ω ^ 2‖ ≤ 144 := fun ω ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        have hsq : (1 / 16 : ℝ) ≤ pi t ω ^ 2 := by
          have : 1 / 4 ≤ pi t ω := by dsimp only [pi]; split_ifs <;> norm_num
          nlinarith
        exact (div_le_div_of_nonneg_left (by norm_num) (by positivity) hsq).trans_eq (by norm_num)
      have hc0_bdd : ∀ ω, ‖1 / (1 - pi t ω) ^ 2‖ ≤ 16 := fun ω ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        have hsq : (1 / 4 : ℝ) ≤ (1 - pi t ω) ^ 2 := by
          have : pi t ω ≤ 1 / 2 := by dsimp only [pi]; split_ifs <;> norm_num
          nlinarith
        exact (div_le_div_of_nonneg_left (by norm_num) (by positivity) hsq).trans (by norm_num)
      have hind1_int : Integrable (trtIndReal (A t)) P₀ := by
        rw [trtIndReal_def]
        exact (integrable_const (1 : ℝ)).indicator ((hA t) (measurableSet_singleton true))
      have hind0_int : Integrable (fun ω ↦ 1 - trtIndReal (A t) ω) P₀ :=
        (integrable_const (1 : ℝ)).sub hind1_int
      have hpi_int : Integrable (pi t) P₀ :=
        (integrable_const (1 : ℝ)).mono' (hpi t).aestronglyMeasurable
          (.of_forall fun ω ↦ by
            dsimp only [pi]; rw [Real.norm_of_nonneg] <;> split_ifs <;> norm_num)
      have hce_A : P₀[trtIndReal (A t) | ℱ (t - 1)] =ᵐ[P₀] pi t := by
        have hlog_ce := (condExp_trtIndReal_sub_pi_ae_eq_zero ℱ ht (hX t) (hA t) (hpi t) (hLog n)).2
        have hsub := condExp_sub hind1_int hpi_int (ℱ (t - 1))
        have hpi_ce := condExp_of_stronglyMeasurable (ℱ.le (t - 1))
          (hpi_ℱ t ht2).stronglyMeasurable hpi_int
        rw [show trtIndReal (A t) - pi t =
          fun ω ↦ trtIndReal (A t) ω - pi t ω from rfl] at hsub
        filter_upwards [hlog_ce, hsub] with ω h1 h2
        simp only [Pi.sub_apply, Pi.zero_apply] at h1 h2
        rw [h2, congrFun hpi_ce ω] at h1; linarith
      have hce_1A : P₀[fun ω ↦ 1 - trtIndReal (A t) ω | ℱ (t - 1)] =ᵐ[P₀] fun ω ↦ 1 - pi t ω := by
        refine (condExp_sub (integrable_const (1 : ℝ)) hind1_int (ℱ (t - 1))).trans ?_
        rw [condExp_const (ℱ.le (t - 1))]; exact .sub .rfl hce_A
      refine (condExp_congr_ae hsq_ae).trans ?_
      filter_upwards [condExp_add
          (hind1_int.bdd_mul (hc1_sm.mono (ℱ.le (t - 1))).aestronglyMeasurable (.of_forall hc1_bdd))
          (hind0_int.bdd_mul (hc0_sm.mono (ℱ.le (t - 1))).aestronglyMeasurable (.of_forall hc0_bdd))
          (ℱ (t - 1)),
        condExp_stronglyMeasurable_mul_of_bound (ℱ.le (t - 1)) hc1_sm hind1_int 144
          (.of_forall hc1_bdd),
        condExp_stronglyMeasurable_mul_of_bound (ℱ.le (t - 1)) hc0_sm hind0_int 16
          (.of_forall hc0_bdd),
        hce_A, hce_1A] with ω hadd h1 h0 hAω h1Aω
      simp only [Pi.add_apply, Pi.mul_apply] at hadd h1 h0 ⊢
      rw [show (fun x ↦ 9 / pi t x ^ 2 * trtIndReal (A t) x) +
            (fun x ↦ 1 / (1 - pi t x) ^ 2 * (1 - trtIndReal (A t) x)) =
          fun ω' ↦ 9 / pi t ω' ^ 2 * trtIndReal (A t) ω' +
            1 / (1 - pi t ω') ^ 2 * (1 - trtIndReal (A t) ω') from rfl] at hadd
      rw [show (fun ω' ↦ 9 / pi t ω' ^ 2) * trtIndReal (A t) =
          fun ω' ↦ 9 / pi t ω' ^ 2 * trtIndReal (A t) ω' from rfl] at h1
      rw [show (fun ω' ↦ 1 / (1 - pi t ω') ^ 2) * (fun ω' ↦ 1 - trtIndReal (A t) ω') =
          fun ω' ↦ 1 / (1 - pi t ω') ^ 2 * (1 - trtIndReal (A t) ω') from rfl] at h0
      rw [hadd, h1, h0, hAω, h1Aω]
      dsimp only [pi, v]; simp only [hpi_not1, ↓reduceIte]; split_ifs <;> norm_num
    filter_upwards [(ae_ball_iff (Finset.countable_toSet (Tn n))).mpr hstep] with ω hω
    rw [predQuadVar_apply, Finset.sum_congr rfl hω, Finset.sum_const, nsmul_eq_mul]
  have hV_prob : ∀ η > 0, Tendsto (fun n ↦ P₀.real {ω | η ≤
      |predQuadVar ℱ P₀ (Tn n) (centeredScore (scoredOutcome A X Y m0 m1 pi)
        (targetATE Ypot P₀)) ω / ((Tn n).card : ℝ) - v ω|}) atTop (𝓝 0) := fun η hη ↦ by
    refine tendsto_const_nhds.congr fun n ↦ ((measureReal_eq_zero_iff (μ := P₀)).mpr ?_).symm
    have hcard_pos : (0 : ℝ) < (Tn n).card := Nat.cast_pos.mpr (by rw [Nat.card_Icc]; omega)
    have hnull : P₀ {ω | predQuadVar ℱ P₀ (Tn n) (centeredScore (scoredOutcome A X Y m0 m1 pi)
        (targetATE Ypot P₀)) ω ≠ ((Tn n).card : ℝ) * v ω} = 0 := ae_iff.mp (hpred_ae n)
    refine measure_mono_null (show {ω | η ≤ |predQuadVar ℱ P₀ (Tn n)
        (centeredScore (scoredOutcome A X Y m0 m1 pi) (targetATE Ypot P₀)) ω /
        ((Tn n).card : ℝ) - v ω|} ⊆ {ω | predQuadVar ℱ P₀ (Tn n)
        (centeredScore (scoredOutcome A X Y m0 m1 pi) (targetATE Ypot P₀)) ω ≠
        ((Tn n).card : ℝ) * v ω} from fun ω hω hpred ↦ ?_) hnull
    simp only [Set.mem_ofPred_eq, hpred, mul_div_cancel_left₀ _ hcard_pos.ne', sub_self,
      abs_zero] at hω
    linarith
  have hv_pos : ∀ᵐ ω ∂P₀, 0 < v ω := .of_forall fun ω ↦ by dsimp only [v]; split_ifs <;> norm_num
  have hVG : HasVarGrowth (fun _ ↦ ℱ) (fun _ ↦ P₀) Tn
      (fun _ ↦ centeredScore (scoredOutcome A X Y m0 m1 pi) (targetATE Ypot P₀)) 20 := by
    rw [hasVarGrowth_iff]
    refine ⟨by norm_num, ?_, tendsto_const_nhds.congr fun n ↦ ?_⟩
    · have hcard_eq : ∀ n, (Tn n).card = n + 1 := fun n ↦ by
        dsimp only [Tn]; rw [Nat.card_Icc]; omega
      simp_rw [hcard_eq]
      exact tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    · have hae : ∀ᵐ ω ∂P₀, 20 * ((Tn n).card : ℝ) ≤ predQuadVar ℱ P₀ (Tn n)
          (centeredScore (scoredOutcome A X Y m0 m1 pi) (targetATE Ypot P₀)) ω := by
        filter_upwards [hpred_ae n] with ω hω
        have hv20 : 20 ≤ v ω := by dsimp only [v]; split_ifs <;> norm_num
        rw [hω, mul_comm (20 : ℝ)]
        exact mul_le_mul_of_nonneg_left hv20 (Nat.cast_nonneg _)
      have hmeas : Measurable (predQuadVar ℱ P₀ (Tn n)
          (centeredScore (scoredOutcome A X Y m0 m1 pi) (targetATE Ypot P₀))) := by
        rw [predQuadVar_def]; exact Finset.measurable_sum _ fun t _ ↦
          (stronglyMeasurable_condExp.mono (ℱ.le (t - 1))).measurable
      change (1 : ℝ) = (P₀ {ω | 20 * ((Tn n).card : ℝ) ≤ predQuadVar ℱ P₀ (Tn n)
        (centeredScore (scoredOutcome A X Y m0 m1 pi) (targetATE Ypot P₀)) ω}).toReal
      rw [(mem_ae_iff_prob_eq_one (measurableSet_le measurable_const hmeas)).mp hae]; simp
  have hv_20 : P₀.real {ω | v ω = 20} = 1 / 2 := by
    have hset : {ω : Ω₀ | v ω = 20} = {ω : Ω₀ | U 1 ω = true} := by
      ext ω; dsimp only [v]; by_cases h : U 1 ω = true <;> simp [h]; norm_num
    rw [hset, measureReal_def, hU_prob 1]; norm_num
  have hv_112 : P₀.real {ω | v ω = 112 / 3} = 1 / 2 := by
    have hset : {ω : Ω₀ | v ω = 112 / 3} = {ω : Ω₀ | U 1 ω = true}ᶜ := by
      ext ω; dsimp only [v]; by_cases h : U 1 ω = true <;> simp [h]; norm_num
    have hadd := measureReal_add_measureReal_compl ((hU_meas 1) (measurableSet_singleton true))
      (μ := P₀)
    rw [probReal_univ] at hadd
    change P₀.real {ω | U 1 ω = true} + P₀.real {ω | U 1 ω = true}ᶜ = 1 at hadd
    rw [show P₀.real {ω | U 1 ω = true} = 1 / 2 by
      rw [measureReal_def, hU_prob 1]; norm_num] at hadd
    rw [hset]; linarith
  have hnot_stab : ¬ ∃ Vlim : ℝ, IsVarStabilized (fun _ ↦ ℱ) (fun _ ↦ P₀) Tn
      (fun _ ↦ centeredScore (scoredOutcome A X Y m0 m1 pi) (targetATE Ypot P₀)) Vlim := by
    rintro ⟨Vlim, hV_stab⟩
    obtain ⟨_, hV_lim⟩ := (isVarStabilized_iff ..).mp hV_stab
    have hconst : Tendsto (fun _ : ℕ ↦ P₀.real {ω | (1 : ℝ) ≤ |v ω - Vlim|}) atTop (𝓝 0) := by
      refine (hV_lim 1 zero_lt_one).congr fun n ↦ measureReal_congr ?_
      have hcard_pos : (0 : ℝ) < (Tn n).card := Nat.cast_pos.mpr (by rw [Nat.card_Icc]; omega)
      exact (hpred_ae n).mono fun ω hω ↦ by
        rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hω, mul_div_cancel_left₀ (v ω) hcard_pos.ne']
    have hp0 : P₀.real {ω | (1 : ℝ) ≤ |v ω - Vlim|} = 0 := tendsto_const_nhds_iff.mp hconst
    have hex20 : ∃ ω, v ω = 20 ∧ |v ω - Vlim| < 1 := by
      by_contra hnone; push Not at hnone
      linarith [measureReal_mono (show {ω | v ω = 20} ⊆ {ω | (1 : ℝ) ≤ |v ω - Vlim|}
        from fun _ hω ↦ hnone _ hω) (μ := P₀)]
    have hex112 : ∃ ω, v ω = 112 / 3 ∧ |v ω - Vlim| < 1 := by
      by_contra hnone; push Not at hnone
      linarith [measureReal_mono (show {ω | v ω = 112 / 3} ⊆ {ω | (1 : ℝ) ≤ |v ω - Vlim|}
        from fun _ hω ↦ hnone _ hω) (μ := P₀)]
    rcases hex20 with ⟨ω1, h1v, h1d⟩; rcases hex112 with ⟨ω2, h2v, h2d⟩
    rw [h1v] at h1d; rw [h2v] at h2d
    rcases abs_lt.mp h1d with ⟨h1a, h1b⟩; rcases abs_lt.mp h2d with ⟨h2a, h2b⟩; linarith
  obtain ⟨hSN, _, hSt, _, hCI⟩ := tendstoInDistribution_studentized_of_nested_dataFiltration
    (fun _ ↦ hX) (fun _ ↦ hA) (fun _ ↦ hY) (fun _ ↦ hYpot) (fun _ ↦ hpi)
    (fun _ _ ↦ le_rfl) hDet hSUTVA hIID hLog hExog hSeq
    hOverlap.choose_spec.2 (fun _ ↦ hMom) (by norm_num) (fun _ a ↦ hMY a)
    hPred hNuis ((hasVarGrowth_iff ..).mpr (by
      obtain ⟨hv20, hc, hg⟩ := (hasVarGrowth_iff ..).mp hVG; exact ⟨hv20, hc, hg⟩))
    hv_pos hV_prob HasLaw.id
  exact ⟨inferInstance, inferInstance, ⟨P₀, inferInstance⟩, X, A, Y, pi, Ypot, m0, m1, Tn, hn,
    v, hX, hA, hY, hpi, hDet, hSUTVA, hIID, hLog, hExog, hSeq, hOverlap, hMom, hPred,
    ⟨0, hNuis⟩, ⟨20, hVG⟩, hv_pos, hv_20, hv_112, hV_prob, hnot_stab, hSN, hSt, hCI⟩

end DesignAWitness

end Papers.arxiv_2602_15559

end
