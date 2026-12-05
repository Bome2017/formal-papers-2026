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

public import Papers.arxiv_2602_15559.Martingale
public import PaperLib.Probability.CentralLimitTheorem.RandomWeightLyapunov

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Probability.Moments.Variance

/-!
# Studentizer Feasibility, Zero-Padded Array Bridges, and Quadratic Variation Ratio

Formalizes `\eqref{eq:vhat_qT}`, `prop:feasibility` (making the tacit nonzero-denominator
condition `P(Q_𝒯 > 0) → 1` explicit), zero-padded triangular-array bridges for
`ProbabilityTheory.IsMartingaleDiffArray`, and Step 1 of `app:proof_studentized`
(`Q_𝒯 / V_𝒯^2 →_p 1`, `P(Q_𝒯 > 0) → 1`, `L⁴` Lyapunov bound, and conditional stabilization) from
Gabriel Saco, *Fixed-Horizon Self-Normalized Inference for Adaptive Experiments via Martingale
AIPW/DML with Logged Propensities* (`arXiv:2602.15559v1`), under standard Lean axioms.

## Source correspondence

Formalizes `manuscript3.tex` (`arXiv:2602.15559v1`):
* `\label{rem:studentizer_qv}`, `\eqref{eq:vhat_qT}`: `real_card_sub_one_mul_sampleVarEst_eq`,
  `real_card_sub_one_mul_sampleVarEst_div_realizedQuadVar_eq`.
* `\label{prop:feasibility}`: `IsBoundedInProb`,
  `tendstoInProbability_sampleVarEst_div_realizedQuadVar`,
  `isBoundedInProb_and_quadVar_pos_of_tendstoInDistribution`,
  `tendstoInProbability_sampleVarEst_div_realizedQuadVar_of_tendstoInDistribution`.
* `\label{app:proof_studentized}`: `zeroPadScored`, `sum_range_zeroPadScored_eq_scoreSum`,
  `sum_range_zeroPadScored_sq_eq_realizedQuadVar`,
  `rowPredictableQuadVar_zeroPadScored_ae_eq_predQuadVar`, `integral_sq_sub_condExp_sq_le`,
  `tendstoInProbability_realizedQuadVar_div_predQuadVar`,
  `tendsto_prob_realizedQuadVar_pos_of_hasVarGrowth`, `tendsto_lyapunov_four_of_uniform_fourth`,
  `tendsto_condStab_of_predQuadVar_div`.

## Formalization notes

None for the results in this module (`prop:feasibility` makes the tacit nonzero-denominator
assumption `P(Q_𝒯 > 0) → 1` explicit).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2602_15559

/-! ### Studentizer Algebraic Identity (`eq:vhat_qT`) -/

section StudentizerAlgebra

/-- **Studentizer-quadratic-variation identity** (`\eqref{eq:vhat_qT}`): for `|𝒯| ≥ 2`,
`(|𝒯| - 1) V̂ = Q_𝒯 - |𝒯| (θ̂ - θ_0)^2`. -/
theorem real_card_sub_one_mul_sampleVarEst_eq {Ω : Type*} {Tset : Finset ℕ} {φ : ℕ → Ω → ℝ}
    (θ0 : ℝ) {ω : Ω} (hT : 2 ≤ Tset.card) :
    ((Tset.card : ℝ) - 1) * sampleVarEst Tset φ ω =
      realizedQuadVar Tset (centeredScore φ θ0) ω -
        (Tset.card : ℝ) * (ateEst Tset φ ω - θ0) ^ 2 := by
  have hmean : ∑ t ∈ Tset, (φ t ω - ateEst Tset φ ω) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ateEst_apply]
    field_simp [Nat.cast_ne_zero.mpr (by omega : Tset.card ≠ 0)]; ring
  have hexpand : realizedQuadVar Tset (centeredScore φ θ0) ω =
      ∑ t ∈ Tset, (φ t ω - ateEst Tset φ ω) ^ 2 +
        (Tset.card : ℝ) * (ateEst Tset φ ω - θ0) ^ 2 := by
    simp only [realizedQuadVar_apply, centeredScore_apply]
    simp_rw [show ∀ t, (φ t ω - θ0) ^ 2 = (φ t ω - ateEst Tset φ ω) ^ 2 +
      2 * (ateEst Tset φ ω - θ0) * (φ t ω - ateEst Tset φ ω) +
      (ateEst Tset φ ω - θ0) ^ 2 from fun _ ↦ by ring]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hmean,
      mul_zero, add_zero]
  have h2 : (2 : ℝ) ≤ Tset.card := by exact_mod_cast hT
  rw [sampleVarEst_apply, mul_inv_cancel_left₀ (by linarith)]; linarith

/-- **Normalized studentizer-quadratic-variation ratio identity** (`prop:feasibility` proof): for
`|𝒯| ≥ 2` and `Q_𝒯 > 0`, `(|𝒯| - 1) V̂ / Q_𝒯 = 1 - |𝒯|⁻¹ (S_𝒯 / √Q_𝒯)^2`. -/
theorem real_card_sub_one_mul_sampleVarEst_div_realizedQuadVar_eq {Ω : Type*} {Tset : Finset ℕ}
    {φ : ℕ → Ω → ℝ} {θ0 : ℝ} {ω : Ω} (hT : 2 ≤ Tset.card)
    (hQ : 0 < realizedQuadVar Tset (centeredScore φ θ0) ω) :
    ((Tset.card : ℝ) - 1) * sampleVarEst Tset φ ω /
        realizedQuadVar Tset (centeredScore φ θ0) ω =
      1 - (Tset.card : ℝ)⁻¹ * (scoreSum Tset (centeredScore φ θ0) ω /
        √(realizedQuadVar Tset (centeredScore φ θ0) ω)) ^ 2 := by
  have hcard : (Tset.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hate : ateEst Tset φ ω - θ0 = scoreSum Tset (centeredScore φ θ0) ω / (Tset.card : ℝ) := by
    simp only [ateEst_apply, scoreSum_apply, centeredScore_apply, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, div_eq_inv_mul]; field_simp [hcard]
  rw [real_card_sub_one_mul_sampleVarEst_eq θ0 hT, hate, div_pow, div_pow, Real.sq_sqrt hQ.le]
  field_simp [hcard, hQ.ne']

end StudentizerAlgebra

/-! ### Stochastic Boundedness and Repaired Feasibility (`prop:feasibility`) -/
section Feasibility

/-- **Stochastic boundedness** (`O_p(1)`): `X_n = O_{P_n}(1)` along `atTop`. -/
def IsBoundedInProb {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
    (P : (n : ℕ) → Measure (Ω n)) (X : (n : ℕ) → Ω n → ℝ) : Prop :=
  ∀ η > 0, ∃ M > 0, ∀ᶠ n in atTop, (P n).real {ω | M < |X n ω|} < η

theorem isBoundedInProb_def {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
    (P : (n : ℕ) → Measure (Ω n)) (X : (n : ℕ) → Ω n → ℝ) : IsBoundedInProb P X =
      (∀ η > 0, ∃ M > 0, ∀ᶠ n in atTop, (P n).real {ω | M < |X n ω|} < η) := by rfl

@[simp, grind =]
theorem isBoundedInProb_iff {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
    (P : (n : ℕ) → Measure (Ω n)) (X : (n : ℕ) → Ω n → ℝ) : IsBoundedInProb P X ↔
      ∀ η > 0, ∃ M > 0, ∀ᶠ n in atTop, (P n).real {ω | M < |X n ω|} < η := by rfl

private lemma tendsto_prob_gt_zero_of_le_zero {Ωs : ℕ → Type*} {mΩs : ∀ n, MeasurableSpace (Ωs n)}
    {Pn : (n : ℕ) → Measure (Ωs n)} [∀ n, IsProbabilityMeasure (Pn n)]
    {f : (n : ℕ) → Ωs n → ℝ} (hf : Tendsto (fun n ↦ (Pn n).real {ω | f n ω ≤ 0}) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (Pn n).real {ω | 0 < f n ω}) atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hf)
    tendsto_const_nhds (fun n ↦ ?_) (fun _ ↦ measureReal_le_one)
  have hu : ({ω | 0 < f n ω} ∪ {ω | f n ω ≤ 0} : Set (Ωs n)) = Set.univ := by ext ω; simp [lt_or_ge]
  linarith [measureReal_union_le (μ := Pn n) {ω | 0 < f n ω} {ω | f n ω ≤ 0},
    show (Pn n).real ({ω | 0 < f n ω} ∪ {ω | f n ω ≤ 0}) = 1 by rw [hu, probReal_univ]]

private lemma tendsto_prob_of_eventually_subset_union {Ωs : ℕ → Type*}
    {mΩs : ∀ n, MeasurableSpace (Ωs n)} {Pn : (n : ℕ) → Measure (Ωs n)}
    [∀ n, IsProbabilityMeasure (Pn n)] {A B C : (n : ℕ) → Set (Ωs n)}
    (hB : Tendsto (fun n ↦ (Pn n).real (B n)) atTop (𝓝 0))
    (hC : Tendsto (fun n ↦ (Pn n).real (C n)) atTop (𝓝 0))
    (hsub : ∀ᶠ n in atTop, A n ⊆ B n ∪ C n) : Tendsto (fun n ↦ (Pn n).real (A n)) atTop (𝓝 0) :=
  squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg)
    (hsub.mono fun _ hn ↦ (measureReal_mono hn).trans (measureReal_union_le _ _))
    (by simpa only [add_zero] using hB.add hC)

private lemma tendstoInProbability_sampleVarEst_div_realizedQuadVar_of_nonpos
    {Ωs : ℕ → Type*} {mΩs : ∀ n, MeasurableSpace (Ωs n)} {Pn : (n : ℕ) → Measure (Ωs n)}
    [∀ n, IsProbabilityMeasure (Pn n)] {Tn : ℕ → Finset ℕ} {φ : (n : ℕ) → ℕ → Ωs n → ℝ}
    {θ0 : ℕ → ℝ} (hCard : Tendsto (fun n ↦ (Tn n).card) atTop atTop)
    (hOp : IsBoundedInProb Pn (fun n ω ↦ scoreSum (Tn n) (centeredScore (φ n) (θ0 n)) ω /
      √(realizedQuadVar (Tn n) (centeredScore (φ n) (θ0 n)) ω)))
    (hQ_nonpos : Tendsto (fun n ↦ (Pn n).real
      {ω | realizedQuadVar (Tn n) (centeredScore (φ n) (θ0 n)) ω ≤ 0}) atTop (𝓝 0)) :
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (Pn n).real {ω | ε ≤
      |(((Tn n).card : ℝ) - 1) * sampleVarEst (Tn n) (φ n) ω /
        realizedQuadVar (Tn n) (centeredScore (φ n) (θ0 n)) ω - 1|}) atTop (𝓝 0)) ∧
    Tendsto (fun n ↦ (Pn n).real {ω | 0 < sampleVarEst (Tn n) (φ n) ω}) atTop (𝓝 1) := by
  have hratio (ε : ℝ) (hε : 0 < ε) : Tendsto (fun n ↦ (Pn n).real {ω | ε ≤
      |(((Tn n).card : ℝ) - 1) * sampleVarEst (Tn n) (φ n) ω /
        realizedQuadVar (Tn n) (centeredScore (φ n) (θ0 n)) ω - 1|}) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro η hη
    obtain ⟨M, _, hM_ev⟩ := (isBoundedInProb_iff ..).mp hOp (η / 2) (half_pos hη)
    filter_upwards [hM_ev, (tendsto_order.mp hQ_nonpos).2 (η / 2) (half_pos hη),
      hCard.eventually (eventually_ge_atTop 2),
      (tendsto_natCast_atTop_atTop.comp hCard).eventually (eventually_gt_atTop (M ^ 2 / ε))]
      with n hMn hQn h2 hCM
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    have hsub : {ω | ε ≤ |(((Tn n).card : ℝ) - 1) * sampleVarEst (Tn n) (φ n) ω /
          realizedQuadVar (Tn n) (centeredScore (φ n) (θ0 n)) ω - 1|} ⊆
        {ω | M < |scoreSum (Tn n) (centeredScore (φ n) (θ0 n)) ω /
          √(realizedQuadVar (Tn n) (centeredScore (φ n) (θ0 n)) ω)|} ∪
        {ω | realizedQuadVar (Tn n) (centeredScore (φ n) (θ0 n)) ω ≤ 0} := fun ω hω ↦ by
      by_contra hnot; simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt, not_le] at hnot
      have hc : (0 : ℝ) < (Tn n).card := Nat.cast_pos.mpr (by omega)
      have hsq : (scoreSum (Tn n) (centeredScore (φ n) (θ0 n)) ω /
          √(realizedQuadVar (Tn n) (centeredScore (φ n) (θ0 n)) ω)) ^ 2 ≤ M ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hnot.1 2
      change ε ≤ _ at hω
      rw [real_card_sub_one_mul_sampleVarEst_div_realizedQuadVar_eq h2 hnot.2, sub_sub_cancel_left,
        abs_neg, abs_mul, abs_of_nonneg (inv_nonneg.mpr hc.le), abs_sq] at hω
      exact not_lt_of_ge hω ((mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr hc.le)).trans_lt
        ((inv_mul_lt_iff₀ hc).mpr ((div_lt_iff₀ hε).mp hCM)))
    exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans_lt (by linarith)
  refine ⟨hratio, tendsto_prob_gt_zero_of_le_zero (tendsto_prob_of_eventually_subset_union
    (hratio (1 / 2) (by norm_num)) hQ_nonpos ?_)⟩
  filter_upwards [hCard.eventually (eventually_ge_atTop 2)] with n h2 ω hω
  by_contra hnot; simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
  have h2r : (2 : ℝ) ≤ (Tn n).card := by exact_mod_cast h2
  have hmul := mul_pos (by linarith [(abs_lt.mp hnot.1).1] : 0 < (((Tn n).card : ℝ) - 1) *
    sampleVarEst (Tn n) (φ n) ω / realizedQuadVar (Tn n) (centeredScore (φ n) (θ0 n)) ω) hnot.2
  rw [div_mul_cancel₀ _ hnot.2.ne'] at hmul
  exact not_lt_of_ge hω ((mul_pos_iff_of_pos_left (by linarith)).mp hmul)

/-- **Studentizer feasibility** (`prop:feasibility`): if `|𝒯_n| → ∞`,
`S_𝒯 / √Q_𝒯 = O_p(1)`, and `P_n(Q_𝒯 > 0) → 1`, then `(|𝒯_n| - 1) V̂ / Q_𝒯 →^P 1` and
`P_n(V̂ > 0) → 1`. -/
theorem tendstoInProbability_sampleVarEst_div_realizedQuadVar
    {Ωs : ℕ → Type*} {mΩs : ∀ n, MeasurableSpace (Ωs n)} {Pn : (n : ℕ) → Measure (Ωs n)}
    [∀ n, IsProbabilityMeasure (Pn n)] {Tn : ℕ → Finset ℕ} {φ : (n : ℕ) → ℕ → Ωs n → ℝ}
    {θ0 : ℕ → ℝ} (hφ : ∀ n, ∀ t ∈ Tn n, AEMeasurable (φ n t) (Pn n))
    (hCard : Tendsto (fun n ↦ (Tn n).card) atTop atTop)
    (hOp : IsBoundedInProb Pn (fun n ω ↦ scoreSum (Tn n) (centeredScore (φ n) (θ0 n)) ω /
      √(realizedQuadVar (Tn n) (centeredScore (φ n) (θ0 n)) ω)))
    (hQ_pos : Tendsto (fun n ↦ (Pn n).real
      {ω | 0 < realizedQuadVar (Tn n) (centeredScore (φ n) (θ0 n)) ω}) atTop (𝓝 1)) :
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (Pn n).real {ω | ε ≤
      |(((Tn n).card : ℝ) - 1) * sampleVarEst (Tn n) (φ n) ω /
        realizedQuadVar (Tn n) (centeredScore (φ n) (θ0 n)) ω - 1|}) atTop (𝓝 0)) ∧
    Tendsto (fun n ↦ (Pn n).real {ω | 0 < sampleVarEst (Tn n) (φ n) ω}) atTop (𝓝 1) := by
  refine tendstoInProbability_sampleVarEst_div_realizedQuadVar_of_nonpos hCard hOp ?_
  refine ((tendsto_const_nhds (x := (1 : ℝ))).sub hQ_pos).congr' (.of_forall fun n ↦ ?_)
    |>.trans (by simp)
  have hQ_aem : AEMeasurable
      (fun ω ↦ realizedQuadVar (Tn n) (centeredScore (φ n) (θ0 n)) ω) (Pn n) := by
    simp only [realizedQuadVar_apply, centeredScore_apply]
    exact Finset.aemeasurable_fun_sum _ fun t ht ↦ ((hφ n t ht).sub aemeasurable_const).pow_const 2
  rw [show {ω | realizedQuadVar (Tn n) (centeredScore (φ n) (θ0 n)) ω ≤ 0} =
      {ω | 0 < realizedQuadVar (Tn n) (centeredScore (φ n) (θ0 n)) ω}ᶜ by ext ω; simp [not_lt],
    probReal_compl_eq_one_sub₀ (nullMeasurableSet_lt aemeasurable_const hQ_aem)]

/-- Self-normalized Gaussian weak convergence automatically implies both stochastic boundedness
`S_𝒯 / √Q_𝒯 = O_p(1)` and asymptotic positivity `P_n(Q_𝒯 > 0) → 1`. -/
theorem isBoundedInProb_and_quadVar_pos_of_tendstoInDistribution
    {Ωs : ℕ → Type*} {mΩs : ∀ n, MeasurableSpace (Ωs n)} {Pn : (n : ℕ) → Measure (Ωs n)}
    [∀ n, IsProbabilityMeasure (Pn n)] {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {Tn : ℕ → Finset ℕ}
    {ξ : (n : ℕ) → ℕ → Ωs n → ℝ} {Z : Ω' → ℝ}
    (hT : TendstoInDistribution (fun n ω ↦
      scoreSum (Tn n) (ξ n) ω / √(realizedQuadVar (Tn n) (ξ n) ω)) atTop Z Pn P')
    (hZ : HasLaw Z (gaussianReal 0 1) P') :
    IsBoundedInProb Pn (fun n ω ↦
      scoreSum (Tn n) (ξ n) ω / √(realizedQuadVar (Tn n) (ξ n) ω)) ∧
    Tendsto (fun n ↦ (Pn n).real {ω | 0 < realizedQuadVar (Tn n) (ξ n) ω}) atTop (𝓝 1) := by
  refine ⟨fun η hη ↦ ?_, ?_⟩
  · have h_zero : Tendsto (fun M : ℝ ↦
        1 - cdf (gaussianReal 0 1) M + cdf (gaussianReal 0 1) (-M)) atTop (𝓝 0) := by
      simpa only [sub_self, add_zero, Function.comp_apply] using
        ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_cdf_atTop (gaussianReal 0 1))).add
          ((tendsto_cdf_atBot (gaussianReal 0 1)).comp tendsto_neg_atTop_atBot)
    obtain ⟨M, _, hM_pos⟩ :=
      ((h_zero.eventually (gt_mem_nhds (half_pos hη))).and (eventually_gt_atTop (0 : ℝ))).exists
    have hlim := tendsto_prob_abs_gt_gaussianReal_of_tendstoInDistribution hM_pos.le hT hZ
    simp only [sub_zero] at hlim; exact ⟨M, hM_pos, hlim.eventually (gt_mem_nhds (by linarith))⟩
  · have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
    have hc := Measure.continuous_cdf_of_noAtoms (gaussianReal 0 1)
    have hlim0 : Tendsto (fun q : ℝ ↦ 1 - (cdf (gaussianReal 0 1) q : ℝ) +
        cdf (gaussianReal 0 1) (-q)) (𝓝 0) (𝓝 1) := by
      have hct : ContinuousAt (fun q : ℝ ↦
          1 - (cdf (gaussianReal 0 1) q : ℝ) + cdf (gaussianReal 0 1) (-q)) 0 :=
        (continuousAt_const.sub hc.continuousAt).add (hc.comp continuous_neg).continuousAt
      simpa only [neg_zero, sub_add_cancel] using hct.tendsto
    rw [Metric.tendsto_nhds]; intro η hη
    obtain ⟨q, hq_val, hq_pos⟩ :=
      (((hlim0.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).eventually
        (lt_mem_nhds (by linarith : 1 - η / 2 < 1))).and self_mem_nhdsWithin).exists
    have hlim := tendsto_prob_abs_gt_gaussianReal_of_tendstoInDistribution hq_pos.le hT hZ
    simp only [sub_zero] at hlim
    filter_upwards [hlim.eventually (lt_mem_nhds hq_val)] with n hn
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (measureReal_le_one (μ := Pn n))), neg_sub]
    have hsub : {ω | q < |scoreSum (Tn n) (ξ n) ω / √(realizedQuadVar (Tn n) (ξ n) ω)|} ⊆
        {ω | 0 < realizedQuadVar (Tn n) (ξ n) ω} := fun ω hω ↦ by
      by_contra hnot; have h0 := Real.sqrt_eq_zero_of_nonpos (not_lt.mp hnot)
      change q < |scoreSum (Tn n) (ξ n) ω / √(realizedQuadVar (Tn n) (ξ n) ω)| at hω
      rw [h0, div_zero, abs_zero] at hω; linarith
    linarith [measureReal_mono hsub (μ := Pn n)]

/-- **Feasibility under asymptotic normality** (`prop:feasibility`, second sentence): whenever
`S_𝒯 / √Q_𝒯 ⇒ N(0, 1)` and `|𝒯_n| → ∞`, `(|𝒯_n| - 1) V̂ / Q_𝒯 →^P 1` and `P_n(V̂ > 0) → 1`. -/
theorem tendstoInProbability_sampleVarEst_div_realizedQuadVar_of_tendstoInDistribution
    {Ωs : ℕ → Type*} {mΩs : ∀ n, MeasurableSpace (Ωs n)} {Pn : (n : ℕ) → Measure (Ωs n)}
    [∀ n, IsProbabilityMeasure (Pn n)] {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {Tn : ℕ → Finset ℕ}
    {φ : (n : ℕ) → ℕ → Ωs n → ℝ} {θ0 : ℕ → ℝ} {Z : Ω' → ℝ}
    (hφ : ∀ n, ∀ t ∈ Tn n, AEMeasurable (φ n t) (Pn n))
    (hCard : Tendsto (fun n ↦ (Tn n).card) atTop atTop)
    (hT : TendstoInDistribution (fun n ω ↦ scoreSum (Tn n) (centeredScore (φ n) (θ0 n)) ω /
      √(realizedQuadVar (Tn n) (centeredScore (φ n) (θ0 n)) ω)) atTop Z Pn P')
    (hZ : HasLaw Z (gaussianReal 0 1) P') :
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (Pn n).real {ω | ε ≤
      |(((Tn n).card : ℝ) - 1) * sampleVarEst (Tn n) (φ n) ω /
        realizedQuadVar (Tn n) (centeredScore (φ n) (θ0 n)) ω - 1|}) atTop (𝓝 0)) ∧
    Tendsto (fun n ↦ (Pn n).real {ω | 0 < sampleVarEst (Tn n) (φ n) ω}) atTop (𝓝 1) :=
  let ⟨hOp, hQ⟩ := isBoundedInProb_and_quadVar_pos_of_tendstoInDistribution hT hZ
  tendstoInProbability_sampleVarEst_div_realizedQuadVar hφ hCard hOp hQ

end Feasibility

/-! ### Zero-Padded Triangular-Array Bridges -/
section ZeroPaddedBridges

/-- Zero-padded `0`-indexed triangular array matching `ProbabilityTheory.IsMartingaleDiffArray`:
at index `j`, takes value `ξ n (j + 1) ω` when `j + 1 ∈ Tn n`, and `0` otherwise. -/
def zeroPadScored {Ωs : ℕ → Type*} (Tn : ℕ → Finset ℕ) (ξ : (n : ℕ) → ℕ → Ωs n → ℝ)
    (n j : ℕ) (ω : Ωs n) : ℝ :=
  if j + 1 ∈ Tn n then ξ n (j + 1) ω else 0

theorem zeroPadScored_def {Ωs : ℕ → Type*} (Tn : ℕ → Finset ℕ) (ξ : (n : ℕ) → ℕ → Ωs n → ℝ) :
    zeroPadScored Tn ξ = fun n j ω ↦ if j + 1 ∈ Tn n then ξ n (j + 1) ω else 0 := by rfl

@[simp, grind =]
theorem zeroPadScored_apply {Ωs : ℕ → Type*} (Tn : ℕ → Finset ℕ) (ξ : (n : ℕ) → ℕ → Ωs n → ℝ)
    (n j : ℕ) (ω : Ωs n) :
    zeroPadScored Tn ξ n j ω = if j + 1 ∈ Tn n then ξ n (j + 1) ω else 0 := by rfl

private lemma sum_range_ite_succ_mem {Tn : Finset ℕ} {h : ℕ} (hDet : Tn ⊆ Finset.Icc 1 h)
    (f : ℕ → ℝ) :
    ∑ j ∈ Finset.range h, (if j + 1 ∈ Tn then f (j + 1) else 0) = ∑ t ∈ Tn, f t := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun j _ ↦ j + 1) (fun _ hj ↦ (Finset.mem_filter.mp hj).2)
    (fun _ _ _ _ hij ↦ by omega) (fun t ht ↦ ?_) (fun _ _ ↦ rfl)
  obtain ⟨ht1, _⟩ := Finset.mem_Icc.mp (hDet ht)
  exact ⟨t - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
    by rwa [Nat.sub_add_cancel ht1]⟩, by omega⟩

/-- Zero-padded sum over `j < hn n` equals `scoreSum (Tn n) (ξ n) ω`. -/
theorem sum_range_zeroPadScored_eq_scoreSum {Ωs : ℕ → Type*} {Tn : ℕ → Finset ℕ} {hn : ℕ → ℕ}
    (hDet : IsDeterministicScoredSet Tn hn) (ξ : (n : ℕ) → ℕ → Ωs n → ℝ) (n : ℕ) (ω : Ωs n) :
    ∑ j ∈ Finset.range (hn n), zeroPadScored Tn ξ n j ω = scoreSum (Tn n) (ξ n) ω := by
  simp only [zeroPadScored_apply, scoreSum_apply]
  exact sum_range_ite_succ_mem ((isDeterministicScoredSet_iff ..).mp hDet n) (fun t ↦ ξ n t ω)

/-- Zero-padded sum of squares over `j < hn n` equals `realizedQuadVar (Tn n) (ξ n) ω`. -/
theorem sum_range_zeroPadScored_sq_eq_realizedQuadVar {Ωs : ℕ → Type*} {Tn : ℕ → Finset ℕ}
    {hn : ℕ → ℕ} (hDet : IsDeterministicScoredSet Tn hn) (ξ : (n : ℕ) → ℕ → Ωs n → ℝ)
    (n : ℕ) (ω : Ωs n) :
    ∑ j ∈ Finset.range (hn n), zeroPadScored Tn ξ n j ω ^ 2 = realizedQuadVar (Tn n) (ξ n) ω := by
  simp only [zeroPadScored_apply, realizedQuadVar_apply, ite_pow, zero_pow two_ne_zero]
  exact sum_range_ite_succ_mem ((isDeterministicScoredSet_iff ..).mp hDet n) (fun t ↦ ξ n t ω ^ 2)

/-- Zero-padded `rowPredictableQuadVar` equals `predQuadVar` pointwise. -/
theorem rowPredictableQuadVar_zeroPadScored_eq_predQuadVar {Ωs : ℕ → Type*}
    {mΩs : ∀ n, MeasurableSpace (Ωs n)} {Tn : ℕ → Finset ℕ} {hn : ℕ → ℕ}
    (hDet : IsDeterministicScoredSet Tn hn) (ξ : (n : ℕ) → ℕ → Ωs n → ℝ)
    (ℱn : (n : ℕ) → Filtration ℕ (mΩs n)) (Pn : (n : ℕ) → Measure (Ωs n)) (n : ℕ) (ω : Ωs n) :
    rowPredictableQuadVar (zeroPadScored Tn ξ) ℱn hn Pn n ω =
      predQuadVar (ℱn n) (Pn n) (Tn n) (ξ n) ω := by
  rw [rowPredictableQuadVar_def, predQuadVar_apply]
  simp_rw [show ∀ j : ℕ, ((Pn n)[fun ω' ↦ zeroPadScored Tn ξ n j ω' ^ 2 | ℱn n j]) ω =
    if j + 1 ∈ Tn n then ((Pn n)[fun ω' ↦ ξ n (j + 1) ω' ^ 2 | ℱn n ((j + 1) - 1)]) ω else 0
    from fun j ↦ by by_cases hj : j + 1 ∈ Tn n <;> simp [zeroPadScored_apply, hj]]
  exact sum_range_ite_succ_mem ((isDeterministicScoredSet_iff ..).mp hDet n)
    (fun t ↦ ((Pn n)[fun ω' ↦ ξ n t ω' ^ 2 | ℱn n (t - 1)]) ω)

/-- Almost-everywhere equality between zero-padded `rowPredictableQuadVar` and `predQuadVar`. -/
theorem rowPredictableQuadVar_zeroPadScored_ae_eq_predQuadVar {Ωs : ℕ → Type*}
    {mΩs : ∀ n, MeasurableSpace (Ωs n)} {Tn : ℕ → Finset ℕ} {hn : ℕ → ℕ}
    (hDet : IsDeterministicScoredSet Tn hn) (ξ : (n : ℕ) → ℕ → Ωs n → ℝ)
    (ℱn : (n : ℕ) → Filtration ℕ (mΩs n)) (Pn : (n : ℕ) → Measure (Ωs n)) (n : ℕ) :
    rowPredictableQuadVar (zeroPadScored Tn ξ) ℱn hn Pn n =ᵐ[Pn n]
      predQuadVar (ℱn n) (Pn n) (Tn n) (ξ n) :=
  EventuallyEq.of_eq (funext fun ω ↦
    rowPredictableQuadVar_zeroPadScored_eq_predQuadVar hDet ξ ℱn Pn n ω)

end ZeroPaddedBridges

/-! ### Step 1 of `app:proof_studentized`: Variance Ratio, Positivity, and Lyapunov Bounds -/
section VarianceRatioAndLyapunov

private lemma memLp_sq_of_memLp_four {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {f : Ω → ℝ} (hf : MemLp f 4 P) : MemLp (fun ω ↦ f ω ^ 2) 2 P := by
  have : ENNReal.HolderTriple 4 4 2 := .of_toReal (by norm_num [Real.holderTriple_iff])
  simpa only [sq] using hf.fun_mul hf

private lemma memLp_four_zeroPadScored {Ωs : ℕ → Type*} {mΩs : ∀ n, MeasurableSpace (Ωs n)}
    {Pn : (n : ℕ) → Measure (Ωs n)} {Tn : ℕ → Finset ℕ} {ξ : (n : ℕ) → ℕ → Ωs n → ℝ}
    (hMem4 : ∀ n, ∀ t ∈ Tn n, MemLp (ξ n t) 4 (Pn n)) (n j : ℕ) :
    MemLp (zeroPadScored Tn ξ n j) 4 (Pn n) := by
  by_cases hjT : j + 1 ∈ Tn n
  · rw [show zeroPadScored Tn ξ n j = ξ n (j + 1) by ext ω; simp [hjT]]; exact hMem4 n (j + 1) hjT
  · rw [show zeroPadScored Tn ξ n j = 0 by ext ω; simp [hjT]]; exact MemLp.zero

private lemma memLp_two_sum {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ι : Type*}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ t ∈ s, MemLp (f t) 2 P) :
    MemLp (fun ω ↦ ∑ t ∈ s, f t ω) 2 P := by
  rw [show (fun ω ↦ ∑ t ∈ s, f t ω) = ∑ t ∈ s, f t by ext ω; simp]
  exact Finset.sum_induction f (fun g ↦ MemLp g 2 P) (fun _ _ ha hb ↦ ha.add hb) MemLp.zero hf

private lemma tendsto_prob_predQuadVar_lt {Ωs : ℕ → Type*} {mΩs : ∀ n, MeasurableSpace (Ωs n)}
    {ℱn : (n : ℕ) → Filtration ℕ (mΩs n)} {Pn : (n : ℕ) → Measure (Ωs n)}
    [∀ n, IsProbabilityMeasure (Pn n)] {Tn : ℕ → Finset ℕ} {ξ : (n : ℕ) → ℕ → Ωs n → ℝ}
    {vLow : ℝ} (hVG : HasVarGrowth ℱn Pn Tn ξ vLow) :
    Tendsto (fun n ↦ (Pn n).real
      {ω | predQuadVar (ℱn n) (Pn n) (Tn n) (ξ n) ω < vLow * ((Tn n).card : ℝ)}) atTop (𝓝 0) := by
  refine ((tendsto_const_nhds (x := (1 : ℝ))).sub ((hasVarGrowth_iff ..).mp hVG).2.2).congr'
    (.of_forall fun n ↦ ?_) |>.trans (by simp)
  have hsm : StronglyMeasurable (predQuadVar (ℱn n) (Pn n) (Tn n) (ξ n)) := by
    rw [predQuadVar_def]; exact Finset.stronglyMeasurable_fun_sum _ fun t _ ↦
      stronglyMeasurable_condExp.mono ((ℱn n).le (t - 1))
  rw [show {ω | predQuadVar (ℱn n) (Pn n) (Tn n) (ξ n) ω < vLow * ((Tn n).card : ℝ)} =
      (predQuadVar (ℱn n) (Pn n) (Tn n) (ξ n) ⁻¹' Ici (vLow * ((Tn n).card : ℝ)))ᶜ by
        ext ω; simp [not_le], probReal_compl_eq_one_sub (hsm.measurable measurableSet_Ici)]; rfl

/-- Conditional second-moment residual bound for `f ∈ L⁴(P)`:
`E[(f^2 - E[f^2 | m])^2] ≤ 4 * E[f^4]`. -/
theorem integral_sq_sub_condExp_sq_le {Ω : Type*} {m mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (hm : m ≤ mΩ) {f : Ω → ℝ} (hf : MemLp f 4 P) :
    ∫ ω, (f ω ^ 2 - (P[fun ω' ↦ f ω' ^ 2 | m]) ω) ^ 2 ∂P ≤ 4 * ∫ ω, f ω ^ 4 ∂P := by
  have hg := memLp_sq_of_memLp_four hf
  have hce : MemLp (P[fun ω' ↦ f ω' ^ 2 | m]) 2 P := hg.condExp one_le_two
  have hcross_int : Integrable (fun ω ↦ f ω ^ 2 * (P[fun ω' ↦ f ω' ^ 2 | m]) ω) P :=
    hg.integrable_mul hce
  have hcross : ∫ ω, f ω ^ 2 * (P[fun ω' ↦ f ω' ^ 2 | m]) ω ∂P =
      ∫ ω, ((P[fun ω' ↦ f ω' ^ 2 | m]) ω) ^ 2 ∂P := by
    rw [show (fun ω ↦ f ω ^ 2 * (P[fun ω' ↦ f ω' ^ 2 | m]) ω) =
      (fun ω ↦ f ω ^ 2) * P[fun ω' ↦ f ω' ^ 2 | m] from rfl, ← integral_condExp hm]
    exact integral_congr_ae <| (condExp_mul_of_stronglyMeasurable_right
      (stronglyMeasurable_condExp : StronglyMeasurable[m] (P[fun ω' ↦ f ω' ^ 2 | m]))
      (by simpa only [Pi.mul_def] using hcross_int) (hg.integrable one_le_two)).mono fun ω hω ↦
        by simpa only [Pi.mul_apply, sq] using hω
  change ∫ ω, _ ∂P ≤ _
  rw [show (fun ω ↦ (f ω ^ 2 - (P[fun ω' ↦ f ω' ^ 2 | m]) ω) ^ 2) = fun ω ↦ (f ω ^ 4 -
      2 * (f ω ^ 2 * (P[fun ω' ↦ f ω' ^ 2 | m]) ω)) + ((P[fun ω' ↦ f ω' ^ 2 | m]) ω) ^ 2 by
      ext ω; ring, integral_add (f := fun ω ↦ f ω ^ 4 - 2 * (f ω ^ 2 * _))
      ((hg.integrable_sq.congr (.of_forall fun _ ↦ by ring)).sub (hcross_int.const_mul 2))
      hce.integrable_sq,
    integral_sub (hg.integrable_sq.congr (.of_forall fun _ ↦ by ring)) (hcross_int.const_mul 2),
    integral_const_mul, hcross]
  have hce_nn : 0 ≤ ∫ ω, ((P[fun ω' ↦ f ω' ^ 2 | m]) ω) ^ 2 ∂P := integral_nonneg fun _ ↦
    sq_nonneg _
  have hf4_nn : 0 ≤ ∫ ω, f ω ^ 4 ∂P := integral_nonneg fun ω ↦ by positivity
  linarith

private lemma integral_sub_quadVar_sq_le {Ωs : ℕ → Type*} {mΩs : ∀ n, MeasurableSpace (Ωs n)}
    {ℱn : (n : ℕ) → Filtration ℕ (mΩs n)} {Pn : (n : ℕ) → Measure (Ωs n)}
    [∀ n, IsProbabilityMeasure (Pn n)] {Tn : ℕ → Finset ℕ} {hn : ℕ → ℕ}
    {ξ : (n : ℕ) → ℕ → Ωs n → ℝ} {C4 : ℝ} (hDet : IsDeterministicScoredSet Tn hn)
    (hMDS : IsMartingaleDiffArray (zeroPadScored Tn ξ) ℱn hn Pn)
    (hMem4 : ∀ n, ∀ t ∈ Tn n, MemLp (ξ n t) 4 (Pn n))
    (hBdd4 : ∀ n, ∀ t ∈ Tn n, ∫ ω, |ξ n t ω| ^ (4 : ℕ) ∂Pn n ≤ C4) (n : ℕ) :
    ∫ ω, (realizedQuadVar (Tn n) (ξ n) ω - predQuadVar (ℱn n) (Pn n) (Tn n) (ξ n) ω) ^ 2
        ∂Pn n ≤ 4 * C4 * ((Tn n).card : ℝ) := by
  let ζ : (r : ℕ) → ℕ → Ωs r → ℝ := fun r j ω ↦
    zeroPadScored Tn ξ r j ω ^ 2 - ((Pn r)[fun ω' ↦ zeroPadScored Tn ξ r j ω' ^ 2 | ℱn r j]) ω
  have hζ_MDS : IsMartingaleDiffArray ζ ℱn hn Pn := isMartingaleDiffArray_iff.mpr fun r j hj ↦ by
    have hsq := memLp_sq_of_memLp_four (memLp_four_zeroPadScored hMem4 r j)
    have hmem2 := hsq.sub (hsq.condExp (m := ℱn r j) one_le_two)
    refine ⟨((hMDS.stronglyMeasurable r hj).pow 2).sub (stronglyMeasurable_condExp.mono
      ((ℱn r).mono (Nat.le_succ j))), hmem2, hmem2.integrable one_le_two,
      (condExp_sub (hMDS.integrable_sq r hj) integrable_condExp _).trans (.of_eq (by
        rw [condExp_of_stronglyMeasurable ((ℱn r).le j) stronglyMeasurable_condExp
          integrable_condExp, sub_self]))⟩
  rw [show (fun ω ↦ (realizedQuadVar (Tn n) (ξ n) ω -
        predQuadVar (ℱn n) (Pn n) (Tn n) (ξ n) ω) ^ 2) =
      fun ω ↦ (∑ j ∈ Finset.range (hn n), ζ n j ω) ^ 2 by ext ω; rw [
        ← sum_range_zeroPadScored_sq_eq_realizedQuadVar hDet,
        ← rowPredictableQuadVar_zeroPadScored_eq_predQuadVar hDet, rowPredictableQuadVar_def,
        ← Finset.sum_sub_distrib], hζ_MDS.integral_sum_sq_eq n]
  simp_rw [rowPredictableQuadVar_def]
  rw [integral_finsetSum _ fun _ _ ↦ integrable_condExp,
    Finset.sum_congr rfl fun j _ ↦ integral_condExp ((ℱn n).le j)]
  refine (Finset.sum_le_sum fun j _ ↦ ?_).trans_eq <|
    (sum_range_ite_succ_mem ((isDeterministicScoredSet_iff ..).mp hDet n) (fun _ ↦ 4 * C4)).trans
      (by rw [Finset.sum_const, nsmul_eq_mul, mul_comm])
  by_cases hjT : j + 1 ∈ Tn n
  · simp only [hjT, ↓reduceIte]
    have hbd4 : ∫ ω, zeroPadScored Tn ξ n j ω ^ 4 ∂Pn n ≤ C4 := by
      simpa only [show (fun ω ↦ zeroPadScored Tn ξ n j ω ^ 4) = fun ω ↦ |ξ n (j + 1) ω| ^ (4 : ℕ)
        by ext ω; simp only [zeroPadScored_apply, hjT, ↓reduceIte,
          show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs]] using hBdd4 n (j + 1) hjT
    linarith [integral_sq_sub_condExp_sq_le ((ℱn n).le j) (memLp_four_zeroPadScored hMem4 n j)]
  · simp [hjT, show (fun ω ↦ ζ n j ω ^ 2) = 0 by ext ω; simp [ζ, hjT]]

/-- **Quadratic variation ratio consistency** (`app:proof_studentized`, Step 1): under
uniform `L⁴` bounds on `ξ_n` and `HasVarGrowth`, `Q_𝒯 / V_𝒯^2 →^P 1`. -/
theorem tendstoInProbability_realizedQuadVar_div_predQuadVar
    {Ωs : ℕ → Type*} {mΩs : ∀ n, MeasurableSpace (Ωs n)} {ℱn : (n : ℕ) → Filtration ℕ (mΩs n)}
    {Pn : (n : ℕ) → Measure (Ωs n)} [∀ n, IsProbabilityMeasure (Pn n)] {Tn : ℕ → Finset ℕ}
    {hn : ℕ → ℕ} {ξ : (n : ℕ) → ℕ → Ωs n → ℝ} {vLow C4 : ℝ}
    (hDet : IsDeterministicScoredSet Tn hn)
    (hMDS : IsMartingaleDiffArray (zeroPadScored Tn ξ) ℱn hn Pn)
    (hMem4 : ∀ n, ∀ t ∈ Tn n, MemLp (ξ n t) 4 (Pn n))
    (hBdd4 : ∀ n, ∀ t ∈ Tn n, ∫ ω, |ξ n t ω| ^ (4 : ℕ) ∂Pn n ≤ C4)
    (hVG : HasVarGrowth ℱn Pn Tn ξ vLow) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (Pn n).real {ω | ε ≤
      |realizedQuadVar (Tn n) (ξ n) ω / predQuadVar (ℱn n) (Pn n) (Tn n) (ξ n) ω - 1|})
      atTop (𝓝 0) := by
  obtain ⟨hvLow, hCard, _⟩ := (hasVarGrowth_iff ..).mp hVG
  intro ε hε; rw [Metric.tendsto_nhds]; intro η hη
  filter_upwards [(tendsto_order.mp (tendsto_prob_predQuadVar_lt hVG)).2 (η / 2) (half_pos hη),
    (tendsto_natCast_atTop_atTop.comp hCard).eventually
      (eventually_gt_atTop (8 * C4 / (ε ^ 2 * vLow ^ 2 * η))),
    hCard.eventually (eventually_ge_atTop 1)] with n hVn hCn h1n
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have hcard_pos : (0 : ℝ) < (Tn n).card := Nat.cast_pos.mpr h1n
  have hQ_mem : MemLp (realizedQuadVar (Tn n) (ξ n)) 2 (Pn n) :=
    realizedQuadVar_def (Tn n) (ξ n) ▸ memLp_two_sum _ fun t ht ↦
      memLp_sq_of_memLp_four (hMem4 n t ht)
  have hV_mem : MemLp (predQuadVar (ℱn n) (Pn n) (Tn n) (ξ n)) 2 (Pn n) :=
    predQuadVar_def (ℱn n) (Pn n) (Tn n) (ξ n) ▸ memLp_two_sum _ fun t ht ↦
      (memLp_sq_of_memLp_four (hMem4 n t ht)).condExp one_le_two
  have hM_le := (mul_meas_ge_le_integral_of_nonneg (f := fun ω ↦
      (realizedQuadVar (Tn n) (ξ n) ω - predQuadVar (ℱn n) (Pn n) (Tn n) (ξ n) ω) ^ 2)
    (.of_forall fun _ ↦ sq_nonneg _) (by simpa only [Pi.sub_apply] using
      (hQ_mem.sub hV_mem).integrable_sq) (ε ^ 2 * vLow ^ 2 * ((Tn n).card : ℝ) ^ 2)).trans
    (integral_sub_quadVar_sq_le hDet hMDS hMem4 hBdd4 n)
  have hmul : 8 * C4 < ((Tn n).card : ℝ) * (ε ^ 2 * vLow ^ 2 * η) := by
    simpa only [Function.comp_apply] using (div_lt_iff₀ (by positivity)).mp hCn
  have hprob_lt : (Pn n).real {ω | ε ^ 2 * vLow ^ 2 * ((Tn n).card : ℝ) ^ 2 ≤
      (realizedQuadVar (Tn n) (ξ n) ω - predQuadVar (ℱn n) (Pn n) (Tn n) (ξ n) ω) ^ 2} <
      η / 2 := lt_of_mul_lt_mul_left (hM_le.trans_lt (by
    nlinarith [mul_lt_mul_of_pos_left hmul hcard_pos,
      show ((Tn n).card : ℝ) * (((Tn n).card : ℝ) * (ε ^ 2 * vLow ^ 2 * η)) =
        2 * (ε ^ 2 * vLow ^ 2 * ((Tn n).card : ℝ) ^ 2 * (η / 2)) by ring])) (by positivity)
  have hsub : {ω | ε ≤
      |realizedQuadVar (Tn n) (ξ n) ω / predQuadVar (ℱn n) (Pn n) (Tn n) (ξ n) ω - 1|} ⊆
      {ω | predQuadVar (ℱn n) (Pn n) (Tn n) (ξ n) ω < vLow * ((Tn n).card : ℝ)} ∪
      {ω | ε ^ 2 * vLow ^ 2 * ((Tn n).card : ℝ) ^ 2 ≤
        (realizedQuadVar (Tn n) (ξ n) ω - predQuadVar (ℱn n) (Pn n) (Tn n) (ξ n) ω) ^ 2} := by
    intro ω hω; by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt, not_le] at hnot
    let Q := realizedQuadVar (Tn n) (ξ n) ω; let V := predQuadVar (ℱn n) (Pn n) (Tn n) (ξ n) ω
    have hV_pos : 0 < V := lt_of_lt_of_le (by positivity) hnot.1
    change ε ≤ |Q / V - 1| at hω
    rw [show Q / V - 1 = (Q - V) / V by field_simp [hV_pos.ne'], abs_div, abs_of_pos hV_pos,
      le_div_iff₀ hV_pos] at hω
    have hsq1 := pow_le_pow_left₀ (by positivity : 0 ≤ ε * (vLow * ((Tn n).card : ℝ)))
      ((mul_le_mul_of_nonneg_left hnot.1 hε.le).trans hω) 2
    rw [show (ε * (vLow * ((Tn n).card : ℝ))) ^ 2 = ε ^ 2 * vLow ^ 2 * ((Tn n).card : ℝ) ^ 2 by
      ring, sq_abs] at hsq1; linarith [hnot.2]
  exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans_lt (by linarith)

/-- **Positivity of realized quadratic variation** (`app:proof_studentized`, Step 1): under
uniform `L⁴` bounds and `HasVarGrowth`, `P_n(Q_𝒯 > 0) → 1`. -/
theorem tendsto_prob_realizedQuadVar_pos_of_hasVarGrowth
    {Ωs : ℕ → Type*} {mΩs : ∀ n, MeasurableSpace (Ωs n)} {ℱn : (n : ℕ) → Filtration ℕ (mΩs n)}
    {Pn : (n : ℕ) → Measure (Ωs n)} [∀ n, IsProbabilityMeasure (Pn n)] {Tn : ℕ → Finset ℕ}
    {hn : ℕ → ℕ} {ξ : (n : ℕ) → ℕ → Ωs n → ℝ} {vLow C4 : ℝ}
    (hDet : IsDeterministicScoredSet Tn hn)
    (hMDS : IsMartingaleDiffArray (zeroPadScored Tn ξ) ℱn hn Pn)
    (hMem4 : ∀ n, ∀ t ∈ Tn n, MemLp (ξ n t) 4 (Pn n))
    (hBdd4 : ∀ n, ∀ t ∈ Tn n, ∫ ω, |ξ n t ω| ^ (4 : ℕ) ∂Pn n ≤ C4)
    (hVG : HasVarGrowth ℱn Pn Tn ξ vLow) :
    Tendsto (fun n ↦ (Pn n).real {ω | 0 < realizedQuadVar (Tn n) (ξ n) ω}) atTop (𝓝 1) := by
  refine tendsto_prob_gt_zero_of_le_zero (tendsto_prob_of_eventually_subset_union
    (tendstoInProbability_realizedQuadVar_div_predQuadVar hDet hMDS hMem4 hBdd4 hVG (1 / 2)
      (by norm_num)) (tendsto_prob_predQuadVar_lt hVG) (.of_forall fun n ω hω ↦ by
    by_contra hnot; simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le, not_lt] at hnot
    have hQ0 : realizedQuadVar (Tn n) (ξ n) ω = 0 := le_antisymm hω
      (by rw [realizedQuadVar_apply]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    rw [hQ0, zero_div, zero_sub, abs_neg, abs_one] at hnot; linarith))

private lemma sum_integral_rpow_four_zeroPadScored_le {Ωs : ℕ → Type*}
    {mΩs : ∀ n, MeasurableSpace (Ωs n)} {Pn : (n : ℕ) → Measure (Ωs n)}
    {Tn : ℕ → Finset ℕ} {hn : ℕ → ℕ} {ξ : (n : ℕ) → ℕ → Ωs n → ℝ} {C4 : ℝ}
    (hDet : IsDeterministicScoredSet Tn hn)
    (hBdd4 : ∀ n, ∀ t ∈ Tn n, ∫ ω, |ξ n t ω| ^ (4 : ℕ) ∂Pn n ≤ C4) (n : ℕ) :
    ∑ j ∈ Finset.range (hn n), ∫ ω, |zeroPadScored Tn ξ n j ω| ^ (4 : ℝ) ∂Pn n ≤
      C4 * ((Tn n).card : ℝ) := by
  refine (Finset.sum_le_sum fun j _ ↦ ?_).trans_eq <|
    (sum_range_ite_succ_mem ((isDeterministicScoredSet_iff ..).mp hDet n) (fun _ ↦ C4)).trans
      (by rw [Finset.sum_const, nsmul_eq_mul, mul_comm])
  by_cases hjT : j + 1 ∈ Tn n
  · simp only [hjT, ↓reduceIte]
    rw [show (fun ω ↦ |zeroPadScored Tn ξ n j ω| ^ (4 : ℝ)) = fun ω ↦ |ξ n (j + 1) ω| ^ (4 : ℕ)
      by ext ω; simp only [zeroPadScored_apply, hjT, ↓reduceIte]; norm_cast]
    exact hBdd4 n (j + 1) hjT
  · simp [hjT]

private lemma tendsto_const_mul_card_inv {Tn : ℕ → Finset ℕ}
    (hCard : Tendsto (fun n ↦ (Tn n).card) atTop atTop) (c : ℝ) :
    Tendsto (fun n ↦ c * ((Tn n).card : ℝ)⁻¹) atTop (𝓝 0) := by
  simpa only [mul_zero, Function.comp_apply] using (tendsto_const_nhds (x := c)).mul
    (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hCard))

/-- **Lyapunov fourth-moment condition** (`app:proof_studentized`, Step 1):
`|𝒯_n|⁻¹ ^ 2 * ∑_{j < hn n} E[|zeroPadScored Tn ξ n j|^4] → 0`. -/
theorem tendsto_lyapunov_four_of_uniform_fourth
    {Ωs : ℕ → Type*} {mΩs : ∀ n, MeasurableSpace (Ωs n)} {Pn : (n : ℕ) → Measure (Ωs n)}
    {Tn : ℕ → Finset ℕ} {hn : ℕ → ℕ} {ξ : (n : ℕ) → ℕ → Ωs n → ℝ} {C4 : ℝ}
    (hDet : IsDeterministicScoredSet Tn hn) (hCard : Tendsto (fun n ↦ (Tn n).card) atTop atTop)
    (hBdd4 : ∀ n, ∀ t ∈ Tn n, ∫ ω, |ξ n t ω| ^ (4 : ℕ) ∂Pn n ≤ C4) :
    Tendsto (fun n ↦ ((Tn n).card : ℝ)⁻¹ ^ 2 *
      ∑ j ∈ Finset.range (hn n), ∫ ω, |zeroPadScored Tn ξ n j ω| ^ (4 : ℝ) ∂Pn n) atTop (𝓝 0) := by
  refine squeeze_zero' (.of_forall fun _ ↦ mul_nonneg (sq_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _))
    (hCard.eventually (eventually_ge_atTop 1) |>.mono fun n h1n ↦ ?_)
    (tendsto_const_mul_card_inv hCard C4)
  exact (mul_le_mul_of_nonneg_left (sum_integral_rpow_four_zeroPadScored_le hDet hBdd4 n)
    (sq_nonneg _)).trans_eq (by
      have hc : (0 : ℝ) < (Tn n).card := Nat.cast_pos.mpr h1n; field_simp [hc.ne'])

private lemma fold_max_zero_le (s : Finset ℕ) {f : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ j ∈ s, f j ≤ c) : s.fold max (0 : ℝ) f ≤ c := by
  classical induction s using Finset.induction with
  | empty => simpa using hc | insert a t _ ih =>
    rw [Finset.fold_insert_idem]; refine max_le (hf a (Finset.mem_insert_self a t)) ?_
    exact ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)

private lemma fold_max_zero_nonneg (s : Finset ℕ) (f : ℕ → ℝ) : 0 ≤ s.fold max (0 : ℝ) f := by
  classical induction s using Finset.induction with
  | empty => simp | insert _ _ _ ih => rw [Finset.fold_insert_idem]; exact le_max_of_le_right ih

private lemma rpow_four_fold_max_zero_abs_le_sum (s : Finset ℕ) (f : ℕ → ℝ) :
    (s.fold max (0 : ℝ) (fun j ↦ |f j|)) ^ (4 : ℝ) ≤ ∑ j ∈ s, |f j| ^ (4 : ℝ) := by
  classical induction s using Finset.induction with
  | empty => simp | insert a t hat ih =>
    rw [Finset.fold_insert_idem, Finset.sum_insert hat]
    have ha : 0 ≤ |f a| ^ (4 : ℝ) := Real.rpow_nonneg (abs_nonneg _) _
    have ht : 0 ≤ ∑ j ∈ t, |f j| ^ (4 : ℝ) := Finset.sum_nonneg fun _ _ ↦ by positivity
    rcases le_total |f a| (t.fold max (0 : ℝ) (fun j ↦ |f j|)) with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith

private lemma fold_max_zero_sq_le_one_add_sum_rpow_four (s : Finset ℕ) (f : ℕ → ℝ) :
    s.fold max (0 : ℝ) (fun j ↦ f j ^ 2) ≤ 1 + ∑ j ∈ s, |f j| ^ (4 : ℝ) := by
  refine fold_max_zero_le s (add_nonneg zero_le_one
    (Finset.sum_nonneg fun _ _ ↦ by positivity)) fun j hj ↦ ?_
  have h1 : f j ^ 2 ≤ 1 + |f j| ^ (4 : ℝ) := by
    rw [show |f j| ^ (4 : ℝ) = f j ^ 4 by
      norm_cast; rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]]
    nlinarith [sq_nonneg (f j ^ 2 - 1)]
  linarith [Finset.single_le_sum (fun r _ ↦ Real.rpow_nonneg (abs_nonneg (f r)) 4) hj]

private lemma stronglyMeasurable_fold_max_zero {Ω : Type*} {m : MeasurableSpace Ω}
    (s : Finset ℕ) {f : ℕ → Ω → ℝ} (hf : ∀ j ∈ s, StronglyMeasurable[m] (f j)) :
    StronglyMeasurable[m] (fun ω ↦ s.fold max (0 : ℝ) (fun j ↦ f j ω)) := by
  classical induction s using Finset.induction with
  | empty => simp [stronglyMeasurable_const] | insert a t _ ih =>
    rw [show (fun ω ↦ (insert a t).fold max (0 : ℝ) (fun j ↦ f j ω)) = fun ω ↦ max (f a ω)
      (t.fold max (0 : ℝ) (fun j ↦ f j ω)) from funext fun _ ↦ Finset.fold_insert_idem]
    exact (hf a (Finset.mem_insert_self a t)).sup (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- **Conditional-stabilization bridge**: verifies all five analytic conditions needed to invoke
`ProbabilityTheory.IsMartingaleDiffArray.tendstoInDistribution_div_sqrt_of_condStab` on
`zeroPadScored Tn ξ` with an `ℱ n 0`-measurable nonnegative random scale `σ n` satisfying
`vLowσ * |𝒯_n| ≤ σ n ^ 2` a.e. and `V_𝒯^2 / σ n ^ 2 →^P 1`. -/
theorem tendsto_condStab_of_predQuadVar_div
    {Ωs : ℕ → Type*} {mΩs : ∀ n, MeasurableSpace (Ωs n)} {ℱn : (n : ℕ) → Filtration ℕ (mΩs n)}
    {Pn : (n : ℕ) → Measure (Ωs n)} [∀ n, IsProbabilityMeasure (Pn n)] {Tn : ℕ → Finset ℕ}
    {hn : ℕ → ℕ} {ξ : (n : ℕ) → ℕ → Ωs n → ℝ} {σ : (n : ℕ) → Ωs n → ℝ} {vLow C4 vLowσ : ℝ}
    (hDet : IsDeterministicScoredSet Tn hn) (hTn_ne : ∀ n, (Tn n).Nonempty)
    (hMDS : IsMartingaleDiffArray (zeroPadScored Tn ξ) ℱn hn Pn)
    (hMem4 : ∀ n, ∀ t ∈ Tn n, MemLp (ξ n t) 4 (Pn n))
    (hBdd4 : ∀ n, ∀ t ∈ Tn n, ∫ ω, |ξ n t ω| ^ (4 : ℕ) ∂Pn n ≤ C4)
    (hVG : HasVarGrowth ℱn Pn Tn ξ vLow) (hσ_sm : ∀ n, StronglyMeasurable[ℱn n 0] (σ n))
    (hvLowσ : 0 < vLowσ) (hσ_lb : ∀ n, ∀ᵐ ω ∂Pn n, vLowσ * ((Tn n).card : ℝ) ≤ σ n ω ^ 2)
    (hσ_nn : ∀ n, ∀ᵐ ω ∂Pn n, 0 ≤ σ n ω)
    (hV_div_σ : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (Pn n).real {ω | ε ≤
      |predQuadVar (ℱn n) (Pn n) (Tn n) (ξ n) ω / σ n ω ^ 2 - 1|}) atTop (𝓝 0)) :
    (∀ n, ∀ᵐ ω ∂Pn n, 0 < σ n ω) ∧
    (∀ n, ∀ j < hn n, MemLp (fun ω ↦ zeroPadScored Tn ξ n j ω / σ n ω) 2 (Pn n)) ∧
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (Pn n).real {ω | ε ≤
      (Finset.range (hn n)).fold max (0 : ℝ) (fun j ↦ |zeroPadScored Tn ξ n j ω / σ n ω|)})
      atTop (𝓝 0)) ∧
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (Pn n).real {ω | ε ≤
      |(∑ j ∈ Finset.range (hn n), zeroPadScored Tn ξ n j ω ^ 2) / σ n ω ^ 2 - 1|}) atTop (𝓝 0)) ∧
    (∃ B : ℝ, ∀ n, ∫ ω, (Finset.range (hn n)).fold max (0 : ℝ)
      (fun j ↦ (zeroPadScored Tn ξ n j ω / σ n ω) ^ 2) ∂Pn n ≤ B) := by
  have hCard := ((hasVarGrowth_iff ..).mp hVG).2.1
  have hC4_nn : 0 ≤ C4 := let ⟨t₀, ht₀⟩ := hTn_ne 0
    (integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) _).trans (hBdd4 0 t₀ ht₀)
  have hdiv_mem4 (n j : ℕ) (hj : j < hn n) :
      MemLp (fun ω ↦ zeroPadScored Tn ξ n j ω / σ n ω) 4 (Pn n) := by
    have hlow : 0 < √(vLowσ * ((Tn n).card : ℝ)) :=
      Real.sqrt_pos.mpr (mul_pos hvLowσ (Nat.cast_pos.mpr (hTn_ne n).card_pos))
    refine (memLp_four_zeroPadScored hMem4 n j).of_le_mul (c := (√(vLowσ * ((Tn n).card : ℝ)))⁻¹)
      (((hMDS.stronglyMeasurable_ambient n hj).measurable.div
        (((hσ_sm n).mono ((ℱn n).le 0)).measurable)).aestronglyMeasurable) ?_
    filter_upwards [hσ_lb n] with ω hω
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, div_eq_mul_inv, mul_comm]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hlow ((Real.sqrt_le_sqrt hω).trans_eq
      (Real.sqrt_sq_eq_abs _))) (abs_nonneg _)
  have hsum4 (n : ℕ) : Integrable (fun ω ↦
      ∑ j ∈ Finset.range (hn n), |zeroPadScored Tn ξ n j ω / σ n ω| ^ (4 : ℝ)) (Pn n) :=
    integrable_finsetSum _ fun j hj ↦ by
      simpa only [Real.norm_eq_abs, show (4 : ℝ≥0∞).toReal = 4 by norm_num] using
        (hdiv_mem4 n j (Finset.mem_range.mp hj)).integrable_norm_rpow (by norm_num) (by norm_num)
  have hsum4_ae (n : ℕ) :
      ∫ ω, ∑ j ∈ Finset.range (hn n), |zeroPadScored Tn ξ n j ω / σ n ω| ^ (4 : ℝ) ∂Pn n ≤
        (C4 / vLowσ ^ 2) * ((Tn n).card : ℝ)⁻¹ := by
    have hc_pos : (0 : ℝ) < (Tn n).card := Nat.cast_pos.mpr (hTn_ne n).card_pos
    have h04 (j : ℕ) : Integrable (fun ω ↦ |zeroPadScored Tn ξ n j ω| ^ (4 : ℝ)) (Pn n) :=
      ((memLp_four_zeroPadScored hMem4 n j).integrable_norm_rpow (by norm_num)
        (by norm_num)).congr (.of_forall fun _ ↦ by simp)
    have hle : ∫ ω, ∑ j ∈ Finset.range (hn n), |zeroPadScored Tn ξ n j ω / σ n ω| ^ (4 : ℝ)
          ∂Pn n ≤ (∫ ω, ∑ j ∈ Finset.range (hn n), |zeroPadScored Tn ξ n j ω| ^ (4 : ℝ) ∂Pn n) /
          (vLowσ * ((Tn n).card : ℝ)) ^ 2 := by
      refine (integral_mono_ae (hsum4 n) ((integrable_finsetSum _ fun j _ ↦ h04 j).div_const _)
        ?_).trans_eq (integral_div _ _)
      filter_upwards [hσ_lb n] with ω hω
      have h2 : (vLowσ * ((Tn n).card : ℝ)) ^ 2 ≤ |σ n ω| ^ (4 : ℝ) :=
        (pow_le_pow_left₀ (by positivity) hω 2).trans_eq
          (by rw [← sq_abs (σ n ω), ← pow_mul]; norm_cast)
      rw [Finset.sum_div]; refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [abs_div, Real.div_rpow (abs_nonneg _) (abs_nonneg _)]
      exact div_le_div_of_nonneg_left (Real.rpow_nonneg (abs_nonneg _) _) (by positivity) h2
    rw [integral_finsetSum _ fun j _ ↦ h04 j] at hle
    exact (hle.trans (div_le_div_of_nonneg_right
      (sum_integral_rpow_four_zeroPadScored_le hDet hBdd4 n) (by positivity))).trans_eq
      (by field_simp [hvLowσ.ne', hc_pos.ne'])
  refine ⟨fun n ↦ ?_, fun n j hj ↦ (hdiv_mem4 n j hj).mono_exponent (by norm_num),
    fun ε hε ↦ squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) (.of_forall fun n ↦ ?_)
      (tendsto_const_mul_card_inv hCard (C4 / vLowσ ^ 2 / ε ^ 4)),
    fun ε hε ↦ ?_, ⟨1 + C4 / vLowσ ^ 2, fun n ↦ ?_⟩⟩
  · filter_upwards [hσ_lb n, hσ_nn n] with ω hlb hnn
    exact lt_of_le_of_ne hnn fun h0 ↦ by
      have := lt_of_lt_of_le (mul_pos hvLowσ (Nat.cast_pos.mpr (hTn_ne n).card_pos)) hlb
      simp [← h0] at this
  · have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (.of_forall fun ω ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      (hsum4 n) (ε ^ 4)
    have hsub : (Pn n).real {ω | ε ≤ (Finset.range (hn n)).fold max (0 : ℝ)
          (fun j ↦ |zeroPadScored Tn ξ n j ω / σ n ω|)} ≤ (Pn n).real {ω | ε ^ 4 ≤
          ∑ j ∈ Finset.range (hn n), |zeroPadScored Tn ξ n j ω / σ n ω| ^ (4 : ℝ)} :=
      measureReal_mono fun ω hω ↦ (by norm_cast : ε ^ 4 = ε ^ (4 : ℝ)) ▸
        (Real.rpow_le_rpow hε.le hω (by norm_num)).trans
          (rpow_four_fold_max_zero_abs_le_sum (Finset.range (hn n)) _)
    exact ((le_div_iff₀' (by positivity : 0 < ε ^ 4)).mpr (((mul_le_mul_of_nonneg_left hsub
      (by positivity)).trans hmarkov).trans (hsum4_ae n))).trans_eq (by ring)
  · refine tendsto_prob_of_eventually_subset_union
      (tendstoInProbability_realizedQuadVar_div_predQuadVar hDet hMDS hMem4 hBdd4
        hVG (min 1 (ε / 2)) (by positivity))
      (hV_div_σ (ε / 4) (by positivity)) (.of_forall fun n ω hω ↦ ?_)
    by_contra hnot; simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
    change ε ≤ |(∑ j ∈ Finset.range (hn n), zeroPadScored Tn ξ n j ω ^ 2) / σ n ω ^ 2 - 1| at hω
    rw [sum_range_zeroPadScored_sq_eq_realizedQuadVar hDet ξ n ω] at hω
    let Q := realizedQuadVar (Tn n) (ξ n) ω; let V := predQuadVar (ℱn n) (Pn n) (Tn n) (ξ n) ω
    have hV_ne : V ≠ 0 := fun h0 ↦ by
      have : |Q / V - 1| = 1 := by rw [h0, div_zero, zero_sub, abs_neg, abs_one]
      linarith [min_le_left 1 (ε / 2), hnot.1]
    have hV_abs : |V / σ n ω ^ 2| ≤ 1 + ε / 4 := by
      linarith [abs_sub_abs_le_abs_sub (V / σ n ω ^ 2) 1, hnot.2]
    have hterm1 : |(Q / V - 1) * (V / σ n ω ^ 2)| < ε / 2 + ε / 4 := by
      rw [abs_mul]
      have h1 := (mul_le_mul_of_nonneg_left hV_abs (abs_nonneg _)).trans_lt
        (mul_lt_mul_of_pos_right hnot.1 (by positivity))
      nlinarith [min_le_right 1 (ε / 2), min_le_left 1 (ε / 2)]
    rw [show Q / σ n ω ^ 2 - 1 = (Q / V - 1) * (V / σ n ω ^ 2) + (V / σ n ω ^ 2 - 1) by
      field_simp [hV_ne]; ring] at hω
    linarith [abs_add_le ((Q / V - 1) * (V / σ n ω ^ 2)) (V / σ n ω ^ 2 - 1), hnot.2]
  · have hmax_int : Integrable (fun ω ↦ (Finset.range (hn n)).fold max (0 : ℝ)
        (fun j ↦ (zeroPadScored Tn ξ n j ω / σ n ω) ^ 2)) (Pn n) :=
      ((integrable_const (1 : ℝ)).add (hsum4 n)).mono' (stronglyMeasurable_fold_max_zero
        (Finset.range (hn n)) fun j hj ↦ ((hMDS.stronglyMeasurable_ambient n
          (Finset.mem_range.mp hj)).div ((hσ_sm n).mono ((ℱn n).le 0))).pow 2).aestronglyMeasurable
        (.of_forall fun ω ↦ (Real.norm_of_nonneg (fold_max_zero_nonneg _ _)).symm ▸
          fold_max_zero_sq_le_one_add_sum_rpow_four _ _)
    have h1_int : ∫ ω, ((1 : ℝ) + ∑ j ∈ Finset.range (hn n),
        |zeroPadScored Tn ξ n j ω / σ n ω| ^ (4 : ℝ)) ∂Pn n = 1 +
        ∫ ω, ∑ j ∈ Finset.range (hn n), |zeroPadScored Tn ξ n j ω / σ n ω| ^ (4 : ℝ) ∂Pn n :=
      (integral_add (integrable_const (1 : ℝ)) (hsum4 n)).trans (by simp)
    have h4_le := (hsum4_ae n).trans (mul_le_of_le_one_right (div_nonneg hC4_nn (sq_nonneg _))
      (inv_le_one_of_one_le₀ (by exact_mod_cast (hTn_ne n).card_pos)))
    linarith [(integral_mono hmax_int ((integrable_const (1 : ℝ)).add (hsum4 n)) fun ω ↦
      fold_max_zero_sq_le_one_add_sum_rpow_four _ _).trans_eq h1_int]

end VarianceRatioAndLyapunov

end Papers.arxiv_2602_15559

end
