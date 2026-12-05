module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuche Wang, Adarsh Barik, Vincent Y. F.
   Tan, "Bandit Convex Optimization with Gradient Prediction Adaptivity", arXiv:2605.22191 (v1),
   https://arxiv.org/abs/2605.22191v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_22191.EpochRollout

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Support

/-!
# Adaptive Phase Lyapunov Bounds, Stopping-Round Bias Split, and Conditioning Counterexample

Reusable phase-level Lyapunov residual/budget bounds (`lem:phase-residual-vs-Sbar`), stopping-round
bias decomposition (`J_e^\circ = J_e \ O_e`), Cauchy–Schwarz trigger control, and the explicit
`d = 9` counterexample for the stopping-round conditioning step in `lem:epoch-regret-anytime` and
`lem:dyn-epoch` of `arXiv:2605.22191v1`.

## Main declarations

- `Papers.arxiv_2605_22191.adaptiveSmin`, `Papers.arxiv_2605_22191.adaptiveDelta`:
  adaptive base sensitivity budget `max 1 (L ^ 2)` and epoch perturbation radius schedule
  `δ = min (√S / (d β H)) (min (1 / (β √H)) (r / 2))`.
- `Papers.arxiv_2605_22191.expected_phaseObsResidual_le`,
  `Papers.arxiv_2605_22191.expected_phaseObsResidual_le_const`,
  `Papers.arxiv_2605_22191.expected_finalBudget_le`,
  `Papers.arxiv_2605_22191.expected_finalBudget_le_const`: all four parts of Lemma
  `lem:phase-residual-vs-Sbar` on an arbitrary phase interval `Finset.Ico a b`.
- `Papers.arxiv_2605_22191.sum_goodRounds_eq_sum_rounds_sub_trigger`,
  `Papers.arxiv_2605_22191.expected_epochRounds_bias_le`,
  `Papers.arxiv_2605_22191.expected_epochRounds_bias_le_sqrt`,
  `Papers.arxiv_2605_22191.sum_trigger_inner_le`,
  `Papers.arxiv_2605_22191.sum_trigger_norm_le_sqrt`: stopping-round bias decomposition and
  phase-wide trigger Cauchy–Schwarz bound.
- `Papers.arxiv_2605_22191.exists_goodPrefix_condBias_exceeds`: genuine-carrier counterexample
  on `unitBallDomain 9` showing that the `J_e^\circ`-restricted expected gradient-bias inner
  product can strictly exceed `(D d β δ / 2) E[|J_e^\circ|]`.

## Source correspondence

Corresponds to `arXiv:2605.22191v1`, Appendix `app_two_point.tex` lines 683–1130:
- Lemma `lem:phase-residual-vs-Sbar` (`app_two_point.tex:828–886`): `expected_phaseObsResidual_le`,
  `expected_phaseObsResidual_le_const`, `expected_finalBudget_le`,
  `expected_finalBudget_le_const`.
- Stopping-round bias repair for `lem:epoch-regret-anytime` (`app_two_point.tex:699`) and
  `lem:dyn-epoch` (`app_implications.tex:192`): `sum_goodRounds_eq_sum_rounds_sub_trigger`,
  `expected_epochRounds_bias_le`, `sum_trigger_inner_le`, `sum_trigger_norm_le_sqrt`, and
  counterexample `exists_goodPrefix_condBias_exceeds`.

## Formalization Notes

See `README.md#formalization-notes` for the stopping-round conditioning erratum on
`lem:epoch-regret-anytime` (`app_two_point.tex:699`) and `lem:dyn-epoch`
(`app_implications.tex:192`), witnessed by `exists_goodPrefix_condBias_exceeds`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2605_22191

/-! ### Adaptive Base Budget and Perturbation Schedule -/

section AdaptiveSchedule

/-- Base sensitivity budget `S_min = max 1 (L ^ 2)` used in `TP-VR-Opt+` and `TP-VR-Opt++`. -/
def adaptiveSmin (L : ℝ) : ℝ := max 1 (L ^ 2)

lemma adaptiveSmin_def : adaptiveSmin = fun L ↦ max 1 (L ^ 2) := by rfl

@[simp] lemma adaptiveSmin_apply (L : ℝ) : adaptiveSmin L = max 1 (L ^ 2) := by rfl

lemma adaptiveSmin_pos (L : ℝ) : 0 < adaptiveSmin L :=
  lt_of_lt_of_le zero_lt_one (le_max_left 1 (L ^ 2))

lemma one_le_adaptiveSmin (L : ℝ) : 1 ≤ adaptiveSmin L := le_max_left 1 (L ^ 2)

lemma sq_le_adaptiveSmin (L : ℝ) : L ^ 2 ≤ adaptiveSmin L := le_max_right 1 (L ^ 2)

/-- Epoch perturbation radius `δ = min (√S / (d β H)) (min (1 / (β √H)) (r / 2))`. -/
def adaptiveDelta {d : ℕ} (dom : BcoDomain d) (β : ℝ) (H : ℕ) (S : ℝ) : ℝ :=
  min (Real.sqrt S / ((d : ℝ) * β * H)) (min (1 / (β * Real.sqrt H)) (dom.r / 2))

lemma adaptiveDelta_def {d : ℕ} :
    @adaptiveDelta d = fun (dom : BcoDomain d) (β : ℝ) (H : ℕ) (S : ℝ) ↦
      min (Real.sqrt S / ((d : ℝ) * β * H)) (min (1 / (β * Real.sqrt H)) (dom.r / 2)) := by rfl

@[simp] lemma adaptiveDelta_apply {d : ℕ} (dom : BcoDomain d) (β : ℝ) (H : ℕ) (S : ℝ) :
    adaptiveDelta dom β H S =
      min (Real.sqrt S / ((d : ℝ) * β * H)) (min (1 / (β * Real.sqrt H)) (dom.r / 2)) := by rfl

lemma adaptiveDelta_pos {d : ℕ} [NeZero d] (dom : BcoDomain d) {β S : ℝ} {H : ℕ}
    (hβ : 0 < β) (hH : 1 ≤ H) (hS : 0 < S) : 0 < adaptiveDelta dom β H S := by
  rw [adaptiveDelta_apply]
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 (NeZero.pos d)
  have hH' : (0 : ℝ) < H := by exact_mod_cast hH
  have hr : 0 < dom.r := dom.r_pos
  exact lt_min (by positivity) (lt_min (by positivity) (by positivity))

lemma adaptiveDelta_nonneg {d : ℕ} (dom : BcoDomain d) {β S : ℝ} {H : ℕ} (hβ : 0 ≤ β) :
    0 ≤ adaptiveDelta dom β H S := by
  rw [adaptiveDelta_apply]
  have hr : 0 < dom.r := dom.r_pos
  exact le_min (by positivity) (le_min (by positivity) (by positivity))

lemma adaptiveDelta_le_half_r {d : ℕ} (dom : BcoDomain d) (β : ℝ) (H : ℕ) (S : ℝ) :
    adaptiveDelta dom β H S ≤ dom.r / 2 :=
  (min_le_right _ _).trans (min_le_right _ _)

lemma adaptiveDelta_le_r {d : ℕ} (dom : BcoDomain d) (β : ℝ) (H : ℕ) (S : ℝ) :
    adaptiveDelta dom β H S ≤ dom.r :=
  (adaptiveDelta_le_half_r dom β H S).trans (by linarith [dom.r_pos])

lemma adaptiveDelta_le_sqrt_div {d : ℕ} (dom : BcoDomain d) (β : ℝ) (H : ℕ) (S : ℝ) :
    adaptiveDelta dom β H S ≤ Real.sqrt S / ((d : ℝ) * β * H) :=
  min_le_left _ _

lemma adaptiveDelta_le_inv_sqrt {d : ℕ} (dom : BcoDomain d) (β : ℝ) (H : ℕ) (S : ℝ) :
    adaptiveDelta dom β H S ≤ 1 / (β * Real.sqrt H) :=
  (min_le_right _ _).trans (min_le_left _ _)

/-- Key quadratic bound in `lem:phase-residual-vs-Sbar`:
`((d^2 / 2) + 4 d) β^2 (adaptiveDelta dom β H S)^2 ≤ (9 / 2) S / H^2`. -/
lemma adaptiveDelta_sq_mul_le {d : ℕ} [NeZero d] (dom : BcoDomain d) {β S : ℝ} {H : ℕ}
    (hβ : 0 < β) (hH : 1 ≤ H) (hS : 0 ≤ S) :
    ((d : ℝ) ^ 2 / 2 + 4 * (d : ℝ)) * β ^ 2 * (adaptiveDelta dom β H S) ^ 2 ≤
      (9 / 2) * S / (H : ℝ) ^ 2 := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast NeZero.one_le (n := d)
  have hd0 : (d : ℝ) ≠ 0 := by linarith
  have hH0 : (H : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ H := by exact_mod_cast hH
    linarith
  have hδ_nn : 0 ≤ adaptiveDelta dom β H S := adaptiveDelta_nonneg dom hβ.le
  have hδ_le : adaptiveDelta dom β H S ≤ Real.sqrt S / ((d : ℝ) * β * H) :=
    adaptiveDelta_le_sqrt_div dom β H S
  have hsq : (adaptiveDelta dom β H S) ^ 2 ≤ S / (((d : ℝ) * β * H) ^ 2) := by
    have h1 := pow_le_pow_left₀ hδ_nn hδ_le 2
    rwa [div_pow, Real.sq_sqrt hS] at h1
  have hcoef : (1 : ℝ) / 2 + 4 / (d : ℝ) ≤ 9 / 2 := by
    have : 4 / (d : ℝ) ≤ 4 := (div_le_iff₀ (by linarith)).2 (by linarith)
    linarith
  calc ((d : ℝ) ^ 2 / 2 + 4 * (d : ℝ)) * β ^ 2 * (adaptiveDelta dom β H S) ^ 2
      ≤ ((d : ℝ) ^ 2 / 2 + 4 * (d : ℝ)) * β ^ 2 * (S / (((d : ℝ) * β * H) ^ 2)) :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = ((1 : ℝ) / 2 + 4 / (d : ℝ)) * (S / (H : ℝ) ^ 2) := by
        field_simp [hd0, hβ.ne', hH0]
    _ ≤ (9 / 2) * (S / (H : ℝ) ^ 2) := mul_le_mul_of_nonneg_right hcoef (by positivity)
    _ = (9 / 2) * S / (H : ℝ) ^ 2 := by ring

end AdaptiveSchedule

/-! ### Lemma `lem:phase-residual-vs-Sbar` (`app_two_point.tex:828–886`) -/

section PhaseLyapunov

private lemma meas_mono_lyap {Ω α : Type*} [MeasurableSpace α] {m mΩ : MeasurableSpace Ω}
    (hm : m ≤ mΩ) {f : Ω → α} (hf : Measurable[m] f) : Measurable[mΩ] f :=
  hf.mono hm le_rfl

private lemma integral_step_secondMoment_epoch_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} [NeZero d] {m : MeasurableSpace Ω}
    (hm : m ≤ mΩ) {v : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hv_meas : Measurable[mΩ] v)
    (hv_law : HasLaw v (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) P)
    (hv_indep : Indep m (MeasurableSpace.comap v inferInstance) P)
    (dom : BcoDomain d) {L β : ℝ} (f : SmoothConvexLoss dom.X L β) (hβ : 0 < β)
    {H : ℕ} (hH : 1 ≤ H) {Smin : ℝ} (hSmin : 0 < Smin)
    {ep : Ω → ℕ} (hep : Measurable[m] ep) {N : ℕ} (hep_le : ∀ ω, ep ω ≤ N)
    {y mPred : Ω → EuclideanSpace ℝ (Fin d)} (hy_meas : Measurable[m] y)
    (hy_mem : ∀ ω, y ω ∈ dom.shrunkSet
      (adaptiveDelta dom β H (phaseBudget Smin (ep ω)) / dom.r))
    (hm_meas : Measurable[m] mPred) (hm_bdd : ∀ ω, ‖mPred ω‖ ≤ L) :
    let δ : Ω → ℝ := fun ω ↦ adaptiveDelta dom β H (phaseBudget Smin (ep ω))
    ∫ ω, ‖tpvrGradEst d f.fn (y ω) (mPred ω) (v ω : EuclideanSpace ℝ (Fin d)) (δ ω) -
        mPred ω‖ ^ 2 ∂P ≤
      4 * (d : ℝ) * ∫ ω, ‖f.grad (y ω + δ ω • (v ω : EuclideanSpace ℝ (Fin d))) -
          mPred ω‖ ^ 2 ∂P +
        ∫ ω, ((d : ℝ) ^ 2 / 2 + 4 * (d : ℝ)) * β ^ 2 * (δ ω) ^ 2 ∂P := by
  intro δ
  have hL : 0 ≤ L := f.nonneg_L_of_nonempty dom.nonempty
  have hy0 := meas_mono_lyap hm hy_meas
  have hm0 := meas_mono_lyap hm hm_meas
  have hep0 := meas_mono_lyap hm hep
  have hv0 := continuous_subtype_val.measurable.comp hv_meas
  let δe : ℕ → ℝ := fun e ↦ adaptiveDelta dom β H (phaseBudget Smin e)
  let A : ℕ → Set Ω := fun e ↦ {ω | ep ω = e}
  have hA_m : ∀ e, MeasurableSet[m] (A e) := fun e ↦ hep (MeasurableSet.singleton e)
  have hA_mΩ : ∀ e, MeasurableSet[mΩ] (A e) := fun e ↦ hm _ (hA_m e)
  let ye : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun e ↦ Set.piecewise (A e) y (fun _ ↦ 0)
  let me : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun e ↦ Set.piecewise (A e) mPred (fun _ ↦ 0)
  have hye_m : ∀ e, Measurable[m] (ye e) := fun e ↦ by
    let _ : MeasurableSpace Ω := m; exact Measurable.piecewise (hA_m e) hy_meas measurable_const
  have hme_m : ∀ e, Measurable[m] (me e) := fun e ↦ by
    let _ : MeasurableSpace Ω := m; exact Measurable.piecewise (hA_m e) hm_meas measurable_const
  have hye_mem : ∀ e ω, ye e ω ∈ dom.shrunkSet (δe e / dom.r) := fun e ω ↦ by
    by_cases h : ω ∈ A e
    · simp only [ye, Set.piecewise, h, ↓reduceIte]
      have h' : ep ω = e := h
      simpa [δe, h'] using hy_mem ω
    · simp only [ye, Set.piecewise, h, ↓reduceIte]; exact dom.zero_mem_shrunkSet _
  have hme_bdd : ∀ e ω, ‖me e ω‖ ≤ L := fun e ω ↦ by
    by_cases h : ω ∈ A e
    · simp only [me, Set.piecewise, h, ↓reduceIte]; exact hm_bdd ω
    · simp only [me, Set.piecewise, h, ↓reduceIte, norm_zero]; exact hL
  have hme_sq : ∀ e, Integrable (fun ω ↦ ‖me e ω‖ ^ 2) P := fun e ↦ by
    let _ : MeasurableSpace Ω := mΩ
    have hme0 : Measurable (me e) := meas_mono_lyap hm (hme_m e)
    refine Integrable.of_bound (hme0.norm.pow_const 2).aestronglyMeasurable (L ^ 2)
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hme_bdd e ω) 2
  have hδe_pos : ∀ e, 0 < δe e := fun e ↦
    adaptiveDelta_pos dom hβ hH (phaseBudget_pos hSmin e)
  have hδe_r : ∀ e, δe e ≤ dom.r := fun e ↦ adaptiveDelta_le_r dom β H _
  let gL : ℕ → Ω → ℝ := fun e ω ↦
    ‖tpvrGradEst d f.fn (ye e ω) (me e ω) (v ω : EuclideanSpace ℝ (Fin d)) (δe e) - me e ω‖ ^ 2
  let gR : ℕ → Ω → ℝ := fun e ω ↦
    ‖f.grad (ye e ω + δe e • (v ω : EuclideanSpace ℝ (Fin d))) - me e ω‖ ^ 2
  let cB : ℕ → ℝ := fun e ↦ ((d : ℝ) ^ 2 / 2 + 4 * (d : ℝ)) * β ^ 2 * (δe e) ^ 2
  have hgL_int : ∀ e, Integrable (gL e) P := fun e ↦ by
    let _ : MeasurableSpace Ω := mΩ
    have hye0 : Measurable (ye e) := meas_mono_lyap hm (hye_m e)
    have hme0 : Measurable (me e) := meas_mono_lyap hm (hme_m e)
    have hmeas : Measurable (gL e) :=
      (((measurable_tpvrGradEst_of f.fn f.measurable_fn hye0 hme0 hv_meas
        (δe e)).sub hme0).norm).pow_const 2
    refine Integrable.of_bound hmeas.aestronglyMeasurable (4 * (d : ℝ) ^ 2 * L ^ 2)
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact norm_tpvrGradEst_sub_pred_sq_le dom f hL (hδe_pos e) (hδe_r e)
      (hye_mem e ω) (hme_bdd e ω) (by simp)
  have hgR_int : ∀ e, Integrable (gR e) P := fun e ↦ by
    let _ : MeasurableSpace Ω := mΩ
    have hye0 : Measurable (ye e) := meas_mono_lyap hm (hye_m e)
    have hme0 : Measurable (me e) := meas_mono_lyap hm (hme_m e)
    have hmeas : Measurable (gR e) :=
      (((f.measurable_grad.comp (hye0.add (hv0.const_smul (δe e)))).sub hme0).norm).pow_const 2
    refine Integrable.of_bound hmeas.aestronglyMeasurable (4 * L ^ 2)
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hx : ye e ω + δe e • (v ω : EuclideanSpace ℝ (Fin d)) ∈ dom.X :=
      dom.add_perturbation_mem_X (hδe_pos e).le (hδe_r e) (hye_mem e ω) (by simp)
    have htri : ‖f.grad (ye e ω + δe e • (v ω : EuclideanSpace ℝ (Fin d))) - me e ω‖ ≤ 2 * L :=
      (norm_sub_le _ _).trans (by linarith [f.grad_norm_le _ hx, hme_bdd e ω])
    exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans_eq (by ring)
  have hper_e : ∀ e, ∫ ω, (A e).indicator (gL e) ω ∂P ≤
      4 * (d : ℝ) * ∫ ω, (A e).indicator (gR e) ω ∂P +
        ∫ ω, (A e).indicator (fun _ ↦ cB e) ω ∂P := fun e ↦ by
    have hce := condExp_tpvrGradEst_sub_pred_sq_le_play hm hv_meas hv_law hv_indep
      dom f hβ.le (hδe_pos e) (hδe_r e) (hye_m e) (hye_mem e) (hme_m e) (hme_sq e)
    have hind_L := condExp_indicator (μ := P) (m := m) (hgL_int e) (hA_m e)
    have hind_R := condExp_indicator (μ := P) (m := m) (hgR_int e) (hA_m e)
    have hmono_ae : (A e).indicator (P[gL e | m]) ≤ᵐ[P]
        fun ω ↦ 4 * (d : ℝ) * (A e).indicator (P[gR e | m]) ω +
          (A e).indicator (fun _ ↦ cB e) ω := by
      filter_upwards [hce] with ω hω
      by_cases h : ω ∈ A e
      · simp only [Set.indicator_of_mem h]; exact hω
      · simp [Set.indicator_of_notMem h]
    have hint_indL : Integrable ((A e).indicator (P[gL e | m])) P :=
      integrable_condExp.indicator (hA_mΩ e)
    have hint_indR : Integrable ((A e).indicator (P[gR e | m])) P :=
      integrable_condExp.indicator (hA_mΩ e)
    have hint_indC : Integrable ((A e).indicator (fun _ ↦ cB e)) P :=
      (integrable_const (cB e)).indicator (hA_mΩ e)
    have h1 := integral_mono_ae hint_indL ((hint_indR.const_mul (4 * (d : ℝ))).add hint_indC)
      hmono_ae
    simp only [Pi.add_apply] at h1
    rw [← integral_congr_ae hind_L, integral_condExp hm,
      integral_add (hint_indR.const_mul (4 * (d : ℝ))) hint_indC, integral_const_mul,
      ← integral_congr_ae hind_R, integral_condExp hm] at h1
    exact h1
  have hsum_L : (fun ω ↦ ‖tpvrGradEst d f.fn (y ω) (mPred ω)
      (v ω : EuclideanSpace ℝ (Fin d)) (δ ω) - mPred ω‖ ^ 2) =
      fun ω ↦ ∑ e ∈ Finset.range (N + 1), (A e).indicator (gL e) ω := by
    ext1 ω
    rw [Finset.sum_eq_single (ep ω)]
    · have hmem : ω ∈ A (ep ω) := rfl
      simp [gL, ye, me, δe, δ, Set.piecewise, hmem]
    · intro e _ hne
      have hnot : ω ∉ A e := fun h ↦ hne h.symm
      simp [Set.indicator_of_notMem hnot]
    · intro hnot; exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le (hep_le ω))) hnot
  have hsum_R : (fun ω ↦ ‖f.grad (y ω + δ ω • (v ω : EuclideanSpace ℝ (Fin d))) - mPred ω‖ ^ 2) =
      fun ω ↦ ∑ e ∈ Finset.range (N + 1), (A e).indicator (gR e) ω := by
    ext1 ω
    rw [Finset.sum_eq_single (ep ω)]
    · have hmem : ω ∈ A (ep ω) := rfl
      simp [gR, ye, me, δe, δ, Set.piecewise, hmem]
    · intro e _ hne
      have hnot : ω ∉ A e := fun h ↦ hne h.symm
      simp [Set.indicator_of_notMem hnot]
    · intro hnot; exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le (hep_le ω))) hnot
  have hsum_C : (fun ω ↦ ((d : ℝ) ^ 2 / 2 + 4 * (d : ℝ)) * β ^ 2 * (δ ω) ^ 2) =
      fun ω ↦ ∑ e ∈ Finset.range (N + 1), (A e).indicator (fun _ ↦ cB e) ω := by
    ext1 ω
    rw [Finset.sum_eq_single (ep ω)]
    · have hmem : ω ∈ A (ep ω) := rfl
      simp [cB, δe, δ, Set.indicator_of_mem hmem]
    · intro e _ hne
      have hnot : ω ∉ A e := fun h ↦ hne h.symm
      simp [Set.indicator_of_notMem hnot]
    · intro hnot; exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le (hep_le ω))) hnot
  rw [hsum_L, hsum_R, hsum_C,
    integral_finsetSum _ (fun e _ ↦ (hgL_int e).indicator (hA_mΩ e)),
    integral_finsetSum _ (fun e _ ↦ (hgR_int e).indicator (hA_mΩ e)),
    integral_finsetSum _ (fun e _ ↦ (integrable_const (cB e)).indicator (hA_mΩ e)),
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun e _ ↦ hper_e e

private lemma phase_lyapunov_core {α Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} [NeZero d] (F : Filtration ℕ mΩ)
    {v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hv_meas : ∀ t, Measurable[mΩ] (v t))
    (hv_law : ∀ t, HasLaw (v t)
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) P)
    (hv_indep : ∀ t, Indep (F t) (MeasurableSpace.comap (v t) inferInstance) P)
    (dom : BcoDomain d) {L β : ℝ} (f : ℕ → SmoothConvexLoss dom.X L β) (hβ : 0 < β)
    {H a b : ℕ} (hH : 1 ≤ H) (hbH : b - a ≤ H)
    (step : ℕ → ℕ → α → Ω → (α × ℝ)) {Smin : ℝ} (hSmin : 0 < Smin) (s₀ : α)
    (hep_meas : ∀ t ∈ Finset.Ico a b, Measurable[F t] (phaseRunEpoch step Smin d a s₀ t))
    (y m : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (hy_meas : ∀ t ∈ Finset.Ico a b, Measurable[F t] (y t))
    (hy_mem : ∀ t ∈ Finset.Ico a b, ∀ ω, y t ω ∈ dom.shrunkSet
      (adaptiveDelta dom β H (phaseBudget Smin (phaseRunEpoch step Smin d a s₀ t ω)) / dom.r))
    (hm_meas : ∀ t ∈ Finset.Ico a b, Measurable[F t] (m t))
    (hm_bdd : ∀ t ∈ Finset.Ico a b, ∀ ω, ‖m t ω‖ ≤ L)
    (hstepRes : ∀ t ∈ Finset.Ico a b, ∀ ω, phaseStepRes step Smin d a s₀ t ω =
      ‖tpvrGradEst d (f t).fn (y t ω) (m t ω) (v t ω : EuclideanSpace ℝ (Fin d))
        (adaptiveDelta dom β H (phaseBudget Smin (phaseRunEpoch step Smin d a s₀ t ω))) -
        m t ω‖ ^ 2) :
    let δ : ℕ → Ω → ℝ := fun t ω ↦
      adaptiveDelta dom β H (phaseBudget Smin (phaseRunEpoch step Smin d a s₀ t ω))
    let Sbar : ℝ := ∫ ω, ∑ t ∈ Finset.Ico a b,
      ‖(f t).grad (y t ω + δ t ω • (v t ω : EuclideanSpace ℝ (Fin d))) - m t ω‖ ^ 2 ∂P
    let Q : ℝ := ∫ ω, phaseObsResidual step Smin d a s₀ b ω ∂P
    let ES : ℝ := ∫ ω, phaseBudget Smin (phaseLastEpoch step Smin d a s₀ b ω) ∂P
    Q ≤ 4 * (d : ℝ) * Sbar + (9 / 2) * ES / (H : ℝ) ∧
      ES ≤ Smin + Q / (8 * (d : ℝ)) ∧ 0 ≤ Q := by
  intro δ Sbar Q ES
  have hL : 0 ≤ L := (f 0).nonneg_L_of_nonempty dom.nonempty
  have hδ_pos : ∀ t ω, 0 < δ t ω := fun t ω ↦
    adaptiveDelta_pos dom hβ hH (phaseBudget_pos hSmin _)
  have hδ_r : ∀ t ω, δ t ω ≤ dom.r := fun t ω ↦ adaptiveDelta_le_r dom β H _
  have hres_nn : ∀ t ∈ Finset.Ico a b, ∀ ω, 0 ≤ phaseStepRes step Smin d a s₀ t ω :=
    fun t ht ω ↦ by rw [hstepRes t ht ω]; positivity
  have hres_int : ∀ t ∈ Finset.Ico a b, Integrable (phaseStepRes step Smin d a s₀ t) P := by
    intro t ht
    have hmeas_t : Measurable[mΩ] (phaseStepRes step Smin d a s₀ t) := by
      have hep_t := meas_mono_lyap (F.le t) (hep_meas t ht)
      have hy_t := meas_mono_lyap (F.le t) (hy_meas t ht)
      have hm_t := meas_mono_lyap (F.le t) (hm_meas t ht)
      have hfn : phaseStepRes step Smin d a s₀ t = fun ω ↦
          ∑ e ∈ Finset.range (t - a + 1), {ω' | phaseRunEpoch step Smin d a s₀ t ω' = e}.indicator
            (fun ω' ↦ ‖tpvrGradEst d (f t).fn (y t ω') (m t ω')
              (v t ω' : EuclideanSpace ℝ (Fin d))
              (adaptiveDelta dom β H (phaseBudget Smin e)) - m t ω'‖ ^ 2) ω := by
        ext1 ω; rw [hstepRes t ht ω, Finset.sum_eq_single (phaseRunEpoch step Smin d a s₀ t ω)]
        · simp
        · intro e _ hne
          have hnot : ω ∉ {ω' | phaseRunEpoch step Smin d a s₀ t ω' = e} := fun h ↦ hne h.symm
          simp [Set.indicator_of_notMem hnot]
        · intro hnot
          exact absurd (Finset.mem_range.2
            (Nat.lt_succ_of_le (phaseRunEpoch_le_sub step Smin d a s₀ t ω))) hnot
      rw [hfn]
      refine Finset.measurable_sum _ fun e _ ↦ ?_
      exact (((measurable_tpvrGradEst_of (f t).fn (f t).measurable_fn hy_t hm_t (hv_meas t)
        (adaptiveDelta dom β H (phaseBudget Smin e))).sub hm_t).norm.pow_const 2).indicator
        (hep_t (MeasurableSet.singleton e))
    refine Integrable.of_bound hmeas_t.aestronglyMeasurable (4 * (d : ℝ) ^ 2 * L ^ 2)
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hres_nn t ht ω), hstepRes t ht ω]
    exact norm_tpvrGradEst_sub_pred_sq_le dom (f t) hL (hδ_pos t ω) (hδ_r t ω)
      (hy_mem t ht ω) (hm_bdd t ht ω) (by simp)
  have herr_int : ∀ t ∈ Finset.Ico a b, Integrable
      (fun ω ↦ ‖(f t).grad (y t ω + δ t ω • (v t ω : EuclideanSpace ℝ (Fin d))) - m t ω‖ ^ 2)
      P := by
    intro t ht
    have hδ_meas : Measurable[mΩ] (δ t) :=
      (measurable_of_countable (fun e : ℕ ↦ adaptiveDelta dom β H (phaseBudget Smin e))).comp
        (meas_mono_lyap (F.le t) (hep_meas t ht))
    have hx_meas : Measurable[mΩ]
        (fun ω ↦ y t ω + δ t ω • (v t ω : EuclideanSpace ℝ (Fin d))) :=
      (meas_mono_lyap (F.le t) (hy_meas t ht)).add
        (hδ_meas.smul (continuous_subtype_val.measurable.comp (hv_meas t)))
    refine Integrable.of_bound
      ((((f t).measurable_grad.comp hx_meas).sub
        (meas_mono_lyap (F.le t) (hm_meas t ht))).norm.pow_const 2).aestronglyMeasurable
      (4 * L ^ 2) (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hx : y t ω + δ t ω • (v t ω : EuclideanSpace ℝ (Fin d)) ∈ dom.X :=
      dom.add_perturbation_mem_X (hδ_pos t ω).le (hδ_r t ω) (hy_mem t ht ω) (by simp)
    have htri : ‖(f t).grad (y t ω + δ t ω • (v t ω : EuclideanSpace ℝ (Fin d))) - m t ω‖ ≤ 2 * L :=
      (norm_sub_le _ _).trans (by linarith [(f t).grad_norm_le _ hx, hm_bdd t ht ω])
    exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans_eq (by ring)
  have hδsq_int : ∀ t ∈ Finset.Ico a b,
      Integrable (fun ω ↦ ((d : ℝ) ^ 2 / 2 + 4 * (d : ℝ)) * β ^ 2 * (δ t ω) ^ 2) P := by
    intro t ht
    have hδ_meas : Measurable[mΩ] (δ t) :=
      (measurable_of_countable (fun e : ℕ ↦ adaptiveDelta dom β H (phaseBudget Smin e))).comp
        (meas_mono_lyap (F.le t) (hep_meas t ht))
    refine Integrable.of_bound
      ((measurable_const.mul (hδ_meas.pow_const 2))).aestronglyMeasurable
      (((d : ℝ) ^ 2 / 2 + 4 * (d : ℝ)) * β ^ 2 * dom.r ^ 2) (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hδ_pos t ω).le (hδ_r t ω) 2) (by positivity)
  have hlast_meas : Measurable[mΩ] (phaseLastEpoch step Smin d a s₀ b) := by
    have heq : phaseLastEpoch step Smin d a s₀ b = phaseRunEpoch step Smin d a s₀ (b - 1) := by
      ext1 ω; exact phaseLastEpoch_eq step Smin d a s₀ b ω
    rw [heq]
    rcases lt_or_ge a b with hab | hba
    · exact meas_mono_lyap (F.le (b - 1)) (hep_meas (b - 1) (Finset.mem_Ico.2 ⟨by omega, by omega⟩))
    · have hconst : phaseRunEpoch step Smin d a s₀ (b - 1) = fun _ ↦ 0 := by
        ext1 ω; exact phaseRunEpoch_of_le step Smin d a s₀ (by omega : b - 1 ≤ a) ω
      rw [hconst]; exact measurable_const
  have hbud_int : Integrable (fun ω ↦ phaseBudget Smin (phaseLastEpoch step Smin d a s₀ b ω)) P :=
    Integrable.of_bound
      ((measurable_of_countable (phaseBudget Smin)).comp hlast_meas).aestronglyMeasurable
      (phaseBudget Smin (b - 1 - a)) (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (phaseBudget_nonneg hSmin.le _), phaseLastEpoch_eq]
        exact phaseBudget_mono hSmin.le (phaseRunEpoch_le_sub step Smin d a s₀ (b - 1) ω))
  have hQ_eq : Q = ∑ t ∈ Finset.Ico a b, ∫ ω, phaseStepRes step Smin d a s₀ t ω ∂P := by
    dsimp only [Q]; simp_rw [phaseObsResidual_eq]; exact integral_finsetSum _ hres_int
  have hSbar_eq : Sbar = ∑ t ∈ Finset.Ico a b,
      ∫ ω, ‖(f t).grad (y t ω + δ t ω • (v t ω : EuclideanSpace ℝ (Fin d))) - m t ω‖ ^ 2 ∂P :=
    integral_finsetSum _ herr_int
  have hstep_sum : Q ≤ 4 * (d : ℝ) * Sbar +
      ∫ ω, ∑ t ∈ Finset.Ico a b, ((d : ℝ) ^ 2 / 2 + 4 * (d : ℝ)) * β ^ 2 * (δ t ω) ^ 2 ∂P := by
    rw [hQ_eq, hSbar_eq, Finset.mul_sum, integral_finsetSum _ hδsq_int, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t ht ↦ ?_
    have hcongr : ∫ ω, phaseStepRes step Smin d a s₀ t ω ∂P =
        ∫ ω, ‖tpvrGradEst d (f t).fn (y t ω) (m t ω) (v t ω : EuclideanSpace ℝ (Fin d)) (δ t ω) -
          m t ω‖ ^ 2 ∂P := integral_congr_ae (Eventually.of_forall fun ω ↦ hstepRes t ht ω)
    rw [hcongr]
    exact integral_step_secondMoment_epoch_le (F.le t) (hv_meas t) (hv_law t) (hv_indep t)
      dom (f t) hβ hH hSmin (hep_meas t ht) (phaseRunEpoch_le_sub step Smin d a s₀ t)
      (hy_meas t ht) (hy_mem t ht) (hm_meas t ht) (hm_bdd t ht)
  have hpw_δ : ∀ ω, ∑ t ∈ Finset.Ico a b,
      ((d : ℝ) ^ 2 / 2 + 4 * (d : ℝ)) * β ^ 2 * (δ t ω) ^ 2 ≤
        (9 / 2) * phaseBudget Smin (phaseLastEpoch step Smin d a s₀ b ω) / (H : ℝ) := fun ω ↦ by
    have hH0 : (H : ℝ) ≠ 0 := by
      have : (1 : ℝ) ≤ H := by exact_mod_cast hH
      linarith
    calc ∑ t ∈ Finset.Ico a b, ((d : ℝ) ^ 2 / 2 + 4 * (d : ℝ)) * β ^ 2 * (δ t ω) ^ 2
        ≤ ∑ t ∈ Finset.Ico a b,
            (9 / 2) * phaseBudget Smin (phaseRunEpoch step Smin d a s₀ t ω) / (H : ℝ) ^ 2 :=
          Finset.sum_le_sum fun t _ ↦
            adaptiveDelta_sq_mul_le dom hβ hH (phaseBudget_nonneg hSmin.le _)
      _ ≤ ∑ _ ∈ Finset.Ico a b,
            (9 / 2) * phaseBudget Smin (phaseLastEpoch step Smin d a s₀ b ω) / (H : ℝ) ^ 2 :=
          Finset.sum_le_sum fun t ht ↦ by
            rw [Finset.mem_Ico] at ht
            have hep_le : phaseRunEpoch step Smin d a s₀ t ω ≤
                phaseLastEpoch step Smin d a s₀ b ω := by
              rw [phaseLastEpoch_eq]
              exact phaseRunEpoch_le_of_le step Smin d a s₀ (by omega : t ≤ b - 1) ω
            exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left (phaseBudget_mono hSmin.le hep_le) (by norm_num))
              (by positivity)
      _ = ((b - a : ℕ) : ℝ) *
            ((9 / 2) * phaseBudget Smin (phaseLastEpoch step Smin d a s₀ b ω) / (H : ℝ) ^ 2) := by
          simp
      _ ≤ (H : ℝ) *
            ((9 / 2) * phaseBudget Smin (phaseLastEpoch step Smin d a s₀ b ω) / (H : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hbH)
            (div_nonneg (mul_nonneg (by norm_num) (phaseBudget_nonneg hSmin.le _)) (by positivity))
      _ = (9 / 2) * phaseBudget Smin (phaseLastEpoch step Smin d a s₀ b ω) / (H : ℝ) := by
          field_simp [hH0]
  have hint_δ : ∫ ω, ∑ t ∈ Finset.Ico a b,
      ((d : ℝ) ^ 2 / 2 + 4 * (d : ℝ)) * β ^ 2 * (δ t ω) ^ 2 ∂P ≤ (9 / 2) * ES / (H : ℝ) := by
    have h1 := integral_mono (integrable_finsetSum _ hδsq_int)
      ((hbud_int.const_mul (9 / 2)).div_const (H : ℝ)) hpw_δ
    simpa [ES, integral_div, integral_const_mul] using h1
  have hobs_int : Integrable (phaseObsResidual step Smin d a s₀ b) P := by
    rw [phaseObsResidual_def]; exact integrable_finsetSum _ hres_int
  have hES_le : ES ≤ Smin + Q / (8 * (d : ℝ)) := by
    have h1 := integral_mono hbud_int ((integrable_const Smin).add (hobs_int.div_const _))
      fun ω ↦ phaseBudget_lastEpoch_le step Smin (NeZero.one_le (n := d)) a s₀ b
        (fun t ht ↦ hres_nn t ht ω)
    simp only [Pi.add_apply] at h1
    rw [integral_add (integrable_const Smin) (hobs_int.div_const _), integral_const, smul_eq_mul,
      probReal_univ, one_mul, integral_div] at h1
    exact h1
  have hQ_nn : 0 ≤ Q := integral_nonneg fun ω ↦ by
    rw [phaseObsResidual_eq]; exact Finset.sum_nonneg fun t ht ↦ hres_nn t ht ω
  exact ⟨by linarith, hES_le, hQ_nn⟩

section PhaseResult

variable {α Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [IsProbabilityMeasure P] {d : ℕ} [NeZero d] (F : Filtration ℕ mΩ)
  {v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
  (hv_meas : ∀ t, Measurable[mΩ] (v t))
  (hv_law : ∀ t, HasLaw (v t)
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) P)
  (hv_indep : ∀ t, Indep (F t) (MeasurableSpace.comap (v t) inferInstance) P)
  (dom : BcoDomain d) {L β : ℝ} (f : ℕ → SmoothConvexLoss dom.X L β) (hβ : 0 < β)
  {H a b : ℕ} (hH : 1 ≤ H) (hbH : b - a ≤ H)
  (step : ℕ → ℕ → α → Ω → (α × ℝ)) {Smin : ℝ} (hSmin : 0 < Smin) (s₀ : α)
  (hep_meas : ∀ t ∈ Finset.Ico a b, Measurable[F t] (phaseRunEpoch step Smin d a s₀ t))
  (y m : ℕ → Ω → EuclideanSpace ℝ (Fin d))
  (hy_meas : ∀ t ∈ Finset.Ico a b, Measurable[F t] (y t))
  (hy_mem : ∀ t ∈ Finset.Ico a b, ∀ ω, y t ω ∈ dom.shrunkSet
    (adaptiveDelta dom β H (phaseBudget Smin (phaseRunEpoch step Smin d a s₀ t ω)) / dom.r))
  (hm_meas : ∀ t ∈ Finset.Ico a b, Measurable[F t] (m t))
  (hm_bdd : ∀ t ∈ Finset.Ico a b, ∀ ω, ‖m t ω‖ ≤ L)
  (hstepRes : ∀ t ∈ Finset.Ico a b, ∀ ω, phaseStepRes step Smin d a s₀ t ω =
    ‖tpvrGradEst d (f t).fn (y t ω) (m t ω) (v t ω : EuclideanSpace ℝ (Fin d))
      (adaptiveDelta dom β H (phaseBudget Smin (phaseRunEpoch step Smin d a s₀ t ω))) -
      m t ω‖ ^ 2)

include hv_meas hv_law hv_indep hβ hH hbH hSmin hep_meas hy_meas hy_mem hm_meas hm_bdd hstepRes

/-- **Lemma `lem:phase-residual-vs-Sbar` (part 1)**: exact phase-level Lyapunov bound on
`E[R^{obs}]` in terms of `Sbar` and `Smin / H`. -/
lemma expected_phaseObsResidual_le :
    let δ : ℕ → Ω → ℝ := fun t ω ↦
      adaptiveDelta dom β H (phaseBudget Smin (phaseRunEpoch step Smin d a s₀ t ω))
    let Sbar : ℝ := ∫ ω, ∑ t ∈ Finset.Ico a b,
      ‖(f t).grad (y t ω + δ t ω • (v t ω : EuclideanSpace ℝ (Fin d))) - m t ω‖ ^ 2 ∂P
    ∫ ω, phaseObsResidual step Smin d a s₀ b ω ∂P ≤
      (4 * (d : ℝ) * Sbar + (9 / 2) * (Smin / (H : ℝ))) /
        (1 - 9 / (16 * (d : ℝ) * (H : ℝ))) := by
  intro δ Sbar
  obtain ⟨hQ, hES, _⟩ := phase_lyapunov_core F hv_meas hv_law hv_indep dom f hβ hH hbH
    step hSmin s₀ hep_meas y m hy_meas hy_mem hm_meas hm_bdd hstepRes
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast NeZero.one_le (n := d)
  have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hden_pos : 0 < 1 - 9 / (16 * (d : ℝ) * (H : ℝ)) := by
    have hle : 9 / (16 * (d : ℝ) * (H : ℝ)) ≤ 9 / 16 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
    linarith
  have hcomb : (1 - 9 / (16 * (d : ℝ) * (H : ℝ))) *
      (∫ ω, phaseObsResidual step Smin d a s₀ b ω ∂P) ≤
      4 * (d : ℝ) * Sbar + (9 / 2) * (Smin / (H : ℝ)) := by
    have hmul : (9 / 2) * (∫ ω, phaseBudget Smin (phaseLastEpoch step Smin d a s₀ b ω) ∂P) /
        (H : ℝ) ≤ (9 / 2) * (Smin / (H : ℝ)) +
          9 / (16 * (d : ℝ) * (H : ℝ)) * (∫ ω, phaseObsResidual step Smin d a s₀ b ω ∂P) := by
      have h1 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hES (by norm_num : (0 : ℝ) ≤ 9 / 2))
        (by linarith : (0 : ℝ) ≤ H)
      have heq : (9 / 2) * (Smin + (∫ ω, phaseObsResidual step Smin d a s₀ b ω ∂P) /
          (8 * (d : ℝ))) / (H : ℝ) =
          (9 / 2) * (Smin / (H : ℝ)) +
            9 / (16 * (d : ℝ) * (H : ℝ)) * (∫ ω, phaseObsResidual step Smin d a s₀ b ω ∂P) := by
        field_simp [show (d : ℝ) ≠ 0 by linarith, show (H : ℝ) ≠ 0 by linarith]; ring
      linarith
    linarith
  exact (le_div_iff₀' hden_pos).2 hcomb

/-- **Lemma `lem:phase-residual-vs-Sbar` (part 2)**: simplified constant-factor bound
`E[R^{obs}] ≤ (64 / 7) d Sbar + (72 / 7) (Smin / H)`. -/
lemma expected_phaseObsResidual_le_const :
    let δ : ℕ → Ω → ℝ := fun t ω ↦
      adaptiveDelta dom β H (phaseBudget Smin (phaseRunEpoch step Smin d a s₀ t ω))
    let Sbar : ℝ := ∫ ω, ∑ t ∈ Finset.Ico a b,
      ‖(f t).grad (y t ω + δ t ω • (v t ω : EuclideanSpace ℝ (Fin d))) - m t ω‖ ^ 2 ∂P
    ∫ ω, phaseObsResidual step Smin d a s₀ b ω ∂P ≤
      (64 / 7) * (d : ℝ) * Sbar + (72 / 7) * (Smin / (H : ℝ)) := by
  intro δ Sbar
  have h1 := expected_phaseObsResidual_le F hv_meas hv_law hv_indep dom f hβ hH hbH
    step hSmin s₀ hep_meas y m hy_meas hy_mem hm_meas hm_bdd hstepRes
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast NeZero.one_le (n := d)
  have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hSbar_nn : 0 ≤ Sbar := integral_nonneg fun ω ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hden_ge : (7 : ℝ) / 16 ≤ 1 - 9 / (16 * (d : ℝ) * (H : ℝ)) := by
    have hle : 9 / (16 * (d : ℝ) * (H : ℝ)) ≤ 9 / 16 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
    linarith
  have hnum_nn : 0 ≤ 4 * (d : ℝ) * Sbar + (9 / 2) * (Smin / (H : ℝ)) := by positivity
  calc ∫ ω, phaseObsResidual step Smin d a s₀ b ω ∂P
      ≤ (4 * (d : ℝ) * Sbar + (9 / 2) * (Smin / (H : ℝ))) /
          (1 - 9 / (16 * (d : ℝ) * (H : ℝ))) := h1
    _ ≤ (4 * (d : ℝ) * Sbar + (9 / 2) * (Smin / (H : ℝ))) / (7 / 16) :=
        div_le_div_of_nonneg_left hnum_nn (by norm_num) hden_ge
    _ = (64 / 7) * (d : ℝ) * Sbar + (72 / 7) * (Smin / (H : ℝ)) := by ring

/-- **Lemma `lem:phase-residual-vs-Sbar` (part 3)**: exact bound on the expected final sensitivity
budget `E[S_{E}]`. -/
lemma expected_finalBudget_le :
    let δ : ℕ → Ω → ℝ := fun t ω ↦
      adaptiveDelta dom β H (phaseBudget Smin (phaseRunEpoch step Smin d a s₀ t ω))
    let Sbar : ℝ := ∫ ω, ∑ t ∈ Finset.Ico a b,
      ‖(f t).grad (y t ω + δ t ω • (v t ω : EuclideanSpace ℝ (Fin d))) - m t ω‖ ^ 2 ∂P
    ∫ ω, phaseBudget Smin (phaseLastEpoch step Smin d a s₀ b ω) ∂P ≤
      Smin + (1 / (8 * (d : ℝ))) *
        ((4 * (d : ℝ) * Sbar + (9 / 2) * (Smin / (H : ℝ))) /
          (1 - 9 / (16 * (d : ℝ) * (H : ℝ)))) := by
  intro δ Sbar
  obtain ⟨_, hES, _⟩ := phase_lyapunov_core F hv_meas hv_law hv_indep dom f hβ hH hbH
    step hSmin s₀ hep_meas y m hy_meas hy_mem hm_meas hm_bdd hstepRes
  have hQ := expected_phaseObsResidual_le F hv_meas hv_law hv_indep dom f hβ hH hbH
    step hSmin s₀ hep_meas y m hy_meas hy_mem hm_meas hm_bdd hstepRes
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 (NeZero.pos d)
  have hdiv := div_le_div_of_nonneg_right hQ (by positivity : (0 : ℝ) ≤ 8 * (d : ℝ))
  rw [one_div_mul_eq_div]
  linarith

/-- **Lemma `lem:phase-residual-vs-Sbar` (part 4)**: simplified constant-factor bound
`E[S_{E}] ≤ (8 / 7) Sbar + (16 / 7) Smin`. -/
lemma expected_finalBudget_le_const :
    let δ : ℕ → Ω → ℝ := fun t ω ↦
      adaptiveDelta dom β H (phaseBudget Smin (phaseRunEpoch step Smin d a s₀ t ω))
    let Sbar : ℝ := ∫ ω, ∑ t ∈ Finset.Ico a b,
      ‖(f t).grad (y t ω + δ t ω • (v t ω : EuclideanSpace ℝ (Fin d))) - m t ω‖ ^ 2 ∂P
    ∫ ω, phaseBudget Smin (phaseLastEpoch step Smin d a s₀ b ω) ∂P ≤
      (8 / 7) * Sbar + (16 / 7) * Smin := by
  intro δ Sbar
  obtain ⟨_, hES, _⟩ := phase_lyapunov_core F hv_meas hv_law hv_indep dom f hβ hH hbH
    step hSmin s₀ hep_meas y m hy_meas hy_mem hm_meas hm_bdd hstepRes
  have hQc := expected_phaseObsResidual_le_const F hv_meas hv_law hv_indep dom f hβ hH hbH
    step hSmin s₀ hep_meas y m hy_meas hy_mem hm_meas hm_bdd hstepRes
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast NeZero.one_le (n := d)
  have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hdiv : ((64 / 7) * (d : ℝ) * Sbar + (72 / 7) * (Smin / (H : ℝ))) / (8 * (d : ℝ)) =
      (8 / 7) * Sbar + (9 / 7) * Smin / ((d : ℝ) * (H : ℝ)) := by
    field_simp [show (d : ℝ) ≠ 0 by linarith, show (H : ℝ) ≠ 0 by linarith]; ring
  have hfrac : (9 / 7) * Smin / ((d : ℝ) * (H : ℝ)) ≤ (9 / 7) * Smin := by
    have hdH1 : (1 : ℝ) ≤ (d : ℝ) * (H : ℝ) := by nlinarith
    exact (div_le_iff₀ (by positivity)).2 (by nlinarith)
  have hQdiv := div_le_div_of_nonneg_right hQc (by positivity : (0 : ℝ) ≤ 8 * (d : ℝ))
  linarith

end PhaseResult

end PhaseLyapunov

/-! ### Stopping-Round Bias Decomposition and Trigger Cauchy–Schwarz -/

section StoppingRoundBias

/-- Exact algebraic split `∑_{t ∈ J_e^\circ} g t = ∑_{t ∈ J_e} g t - ∑_{t ∈ O_e} g t`. -/
lemma sum_goodRounds_eq_sum_rounds_sub_trigger {α Ω M : Type*} [AddCommGroup M]
    (step : ℕ → ℕ → α → Ω → (α × ℝ)) (Smin : ℝ) (d a : ℕ) (s₀ : α) (b e : ℕ) (ω : Ω)
    (g : ℕ → M) :
    ∑ t ∈ phaseEpochGoodRounds step Smin d a s₀ b e ω, g t =
      ∑ t ∈ phaseEpochRounds step Smin d a s₀ b e ω, g t -
        ∑ t ∈ phaseEpochTrigger step Smin d a s₀ b e ω, g t := by
  have hunion := phaseEpochGoodRounds_union_trigger step Smin d a s₀ b e ω
  have hdisj := disjoint_phaseEpochGoodRounds_trigger step Smin d a s₀ b e ω
  have hadd : ∑ t ∈ phaseEpochRounds step Smin d a s₀ b e ω, g t =
      ∑ t ∈ phaseEpochGoodRounds step Smin d a s₀ b e ω, g t +
        ∑ t ∈ phaseEpochTrigger step Smin d a s₀ b e ω, g t := by
    rw [← hunion, Finset.sum_union hdisj]
  exact eq_sub_of_add_eq hadd.symm

/-- Adapted epoch bias bound over the full epoch round set `J_e` (where `{ω | t ∈ J_e}` is
`F t`-measurable, so zero-mean sphere noise cancels cleanly under conditional expectation). -/
lemma expected_epochRounds_bias_le {α Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} [NeZero d] (F : Filtration ℕ mΩ)
    {v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hv_meas : ∀ t, Measurable[mΩ] (v t))
    (hv_law : ∀ t, HasLaw (v t)
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) P)
    (hv_indep : ∀ t, Indep (F t) (MeasurableSpace.comap (v t) inferInstance) P)
    (dom : BcoDomain d) {L β : ℝ} (f : ℕ → SmoothConvexLoss dom.X L β) (hβ : 0 ≤ β)
    (step : ℕ → ℕ → α → Ω → (α × ℝ)) (Smin : ℝ) (a : ℕ) (s₀ : α) (b e : ℕ)
    (hep_meas : ∀ t ∈ Finset.Ico a b, Measurable[F t] (phaseRunEpoch step Smin d a s₀ t))
    {δe : ℝ} (hδ0 : 0 < δe) (hδr : δe ≤ dom.r)
    (y m : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (hy_meas : ∀ t ∈ Finset.Ico a b, Measurable[F t] (y t))
    (hy_mem : ∀ t ∈ Finset.Ico a b, ∀ ω,
      t ∈ phaseEpochRounds step Smin d a s₀ b e ω → y t ω ∈ dom.shrunkSet (δe / dom.r))
    (hm_meas : ∀ t ∈ Finset.Ico a b, Measurable[F t] (m t))
    (hm_bdd : ∀ t ∈ Finset.Ico a b, ∀ ω, ‖m t ω‖ ≤ L)
    (u' : ℕ → EuclideanSpace ℝ (Fin d)) (hu' : ∀ t ∈ Finset.Ico a b, u' t ∈ dom.X) :
    ∫ ω, ∑ t ∈ phaseEpochRounds step Smin d a s₀ b e ω,
        ⟪(f t).grad (y t ω) -
            tpvrGradEst d (f t).fn (y t ω) (m t ω) (v t ω : EuclideanSpace ℝ (Fin d)) δe,
          y t ω - u' t⟫_ℝ ∂P ≤
      (dom.D * (d : ℝ) * β * δe / 2) *
        ∫ ω, ((phaseEpochRounds step Smin d a s₀ b e ω).card : ℝ) ∂P := by
  have hL : 0 ≤ L := (f 0).nonneg_L_of_nonempty dom.nonempty
  let A : ℕ → Set Ω := fun t ↦ {ω | t ∈ phaseEpochRounds step Smin d a s₀ b e ω}
  have hA_F : ∀ t ∈ Finset.Ico a b, MeasurableSet[F t] (A t) := fun t ht ↦
    measurableSet_mem_phaseEpochRounds_of_epoch step Smin d a s₀ b e t (hep_meas t ht)
  have hA_mΩ : ∀ t ∈ Finset.Ico a b, MeasurableSet (A t) := fun t ht ↦ F.le t _ (hA_F t ht)
  let yt : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun t ↦ Set.piecewise (A t) (y t) (fun _ ↦ 0)
  let mt : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun t ↦ Set.piecewise (A t) (m t) (fun _ ↦ 0)
  have hyt_F : ∀ t ∈ Finset.Ico a b, Measurable[F t] (yt t) := fun t ht ↦ by
    let _ : MeasurableSpace Ω := F t
    exact Measurable.piecewise (hA_F t ht) (hy_meas t ht) measurable_const
  have hmt_F : ∀ t ∈ Finset.Ico a b, Measurable[F t] (mt t) := fun t ht ↦ by
    let _ : MeasurableSpace Ω := F t
    exact Measurable.piecewise (hA_F t ht) (hm_meas t ht) measurable_const
  have hyt_mem : ∀ t ∈ Finset.Ico a b, ∀ ω, yt t ω ∈ dom.shrunkSet (δe / dom.r) := fun t ht ω ↦ by
    by_cases h : ω ∈ A t
    · simp only [yt, Set.piecewise, h, ↓reduceIte]; exact hy_mem t ht ω h
    · simp only [yt, Set.piecewise, h, ↓reduceIte]; exact dom.zero_mem_shrunkSet _
  have hyt_X : ∀ t ∈ Finset.Ico a b, ∀ ω, yt t ω ∈ dom.X := fun t ht ω ↦
    dom.shrunkSet_subset_X (div_nonneg hδ0.le dom.r_pos.le) ((div_le_one dom.r_pos).2 hδr)
      (hyt_mem t ht ω)
  have hmt_bdd : ∀ t ∈ Finset.Ico a b, ∀ ω, ‖mt t ω‖ ≤ L := fun t ht ω ↦ by
    by_cases h : ω ∈ A t
    · simp only [mt, Set.piecewise, h, ↓reduceIte]; exact hm_bdd t ht ω
    · simp only [mt, Set.piecewise, h, ↓reduceIte, norm_zero]; exact hL
  let term : ℕ → Ω → ℝ := fun t ω ↦
    ⟪(f t).grad (yt t ω) -
      tpvrGradEst d (f t).fn (yt t ω) (mt t ω) (v t ω : EuclideanSpace ℝ (Fin d)) δe,
      yt t ω - u' t⟫_ℝ
  have hterm_int : ∀ t ∈ Finset.Ico a b, Integrable (term t) P := fun t ht ↦ by
    let _ : MeasurableSpace Ω := mΩ
    have hyt0 : Measurable (yt t) := meas_mono_lyap (F.le t) (hyt_F t ht)
    have hmt0 : Measurable (mt t) := meas_mono_lyap (F.le t) (hmt_F t ht)
    have hg_meas := measurable_tpvrGradEst_of (f t).fn (f t).measurable_fn hyt0 hmt0 (hv_meas t) δe
    have hmeas := measurable_inner_of (((f t).measurable_grad.comp hyt0).sub hg_meas)
      (hyt0.sub_const (u' t))
    refine Integrable.of_bound hmeas.aestronglyMeasurable
      ((2 * L + 2 * (d : ℝ) * L) * dom.D) (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    have h1 : ‖(f t).grad (yt t ω) -
        tpvrGradEst d (f t).fn (yt t ω) (mt t ω) (v t ω : EuclideanSpace ℝ (Fin d)) δe‖ ≤
        2 * L + 2 * (d : ℝ) * L := by
      have hsplit : (f t).grad (yt t ω) -
          tpvrGradEst d (f t).fn (yt t ω) (mt t ω) (v t ω : EuclideanSpace ℝ (Fin d)) δe =
          ((f t).grad (yt t ω) - mt t ω) -
            (tpvrGradEst d (f t).fn (yt t ω) (mt t ω) (v t ω : EuclideanSpace ℝ (Fin d)) δe -
              mt t ω) := by abel
      rw [hsplit]
      have ha : ‖(f t).grad (yt t ω) - mt t ω‖ ≤ 2 * L :=
        (norm_sub_le _ _).trans (by linarith [(f t).grad_norm_le _ (hyt_X t ht ω), hmt_bdd t ht ω])
      have hv1 : ‖(v t ω : EuclideanSpace ℝ (Fin d))‖ ≤ 1 := by simp
      have hb := norm_tpvrGradEst_sub_pred_le_two_mul dom (f t) hL hδ0 hδr
        (hyt_mem t ht ω) (hmt_bdd t ht ω) hv1
      exact (norm_sub_le _ _).trans (add_le_add ha hb)
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul h1 (dom.norm_sub_le_D (hyt_X t ht ω) (hu' t ht)) (norm_nonneg _)
        (by positivity))
  have hper_t : ∀ t ∈ Finset.Ico a b, ∫ ω, (A t).indicator (term t) ω ∂P ≤
      (dom.D * (d : ℝ) * β * δe / 2) * ∫ ω, (A t).indicator (fun _ ↦ (1 : ℝ)) ω ∂P := by
    intro t ht
    have hyt0 := meas_mono_lyap (F.le t) (hyt_F t ht)
    have hmt0 := meas_mono_lyap (F.le t) (hmt_F t ht)
    have hmt_int : Integrable (mt t) P :=
      Integrable.of_bound hmt0.aestronglyMeasurable L (Eventually.of_forall (hmt_bdd t ht))
    have hgrad_int : Integrable (fun ω ↦ (f t).grad (yt t ω)) P :=
      Integrable.of_bound ((f t).measurable_grad.comp hyt0).aestronglyMeasurable L
        (Eventually.of_forall fun ω ↦ (f t).grad_norm_le _ (hyt_X t ht ω))
    have hgHat_int : Integrable (fun ω ↦
        tpvrGradEst d (f t).fn (yt t ω) (mt t ω) (v t ω : EuclideanSpace ℝ (Fin d)) δe) P := by
      have hg_meas :=
        measurable_tpvrGradEst_of (f t).fn (f t).measurable_fn hyt0 hmt0 (hv_meas t) δe
      refine Integrable.of_bound hg_meas.aestronglyMeasurable (L + 2 * (d : ℝ) * L)
        (Eventually.of_forall fun ω ↦ ?_)
      have hv1 : ‖(v t ω : EuclideanSpace ℝ (Fin d))‖ ≤ 1 := by simp
      have hsub := norm_tpvrGradEst_sub_pred_le_two_mul dom (f t) hL hδ0 hδr
        (hyt_mem t ht ω) (hmt_bdd t ht ω) hv1
      have h1 := norm_add_le (mt t ω)
        (tpvrGradEst d (f t).fn (yt t ω) (mt t ω) (v t ω : EuclideanSpace ℝ (Fin d)) δe - mt t ω)
      rw [add_sub_cancel] at h1
      linarith [hmt_bdd t ht ω]
    have hce_g := condExp_tpvrGradEst_eq (F.le t) (hv_meas t) (hv_law t) (hv_indep t)
      dom (f t) hβ hδ0 hδr (hyt_F t ht) (hyt_mem t ht) (hmt_F t ht) hmt_int
    have hce_grad := condExp_of_stronglyMeasurable (F.le t)
      ((f t).measurable_grad.comp (hyt_F t ht)).stronglyMeasurable hgrad_int
    have hce_sub : P[fun ω ↦ (f t).grad (yt t ω) -
        tpvrGradEst d (f t).fn (yt t ω) (mt t ω) (v t ω : EuclideanSpace ℝ (Fin d)) δe | F t] =ᵐ[P]
        fun ω ↦ -P[fun ω ↦ smoothnessBias d (f t).fn (f t).grad (yt t ω)
          (v t ω : EuclideanSpace ℝ (Fin d)) δe | F t] ω := by
      filter_upwards [condExp_sub hgrad_int hgHat_int (F t), hce_g] with ω hsub hg
      change P[(fun ω ↦ (f t).grad (yt t ω)) -
        fun ω ↦ tpvrGradEst d (f t).fn (yt t ω) (mt t ω) (v t ω : EuclideanSpace ℝ (Fin d)) δe |
        F t] ω = _
      rw [hsub, Pi.sub_apply, show P[fun ω ↦ (f t).grad (yt t ω) | F t] ω = (f t).grad (yt t ω) from
        congrFun hce_grad ω, hg]
      abel
    have hpull : P[term t | F t] =ᵐ[P] fun ω ↦
        ⟪P[fun ω ↦ (f t).grad (yt t ω) -
            tpvrGradEst d (f t).fn (yt t ω) (mt t ω) (v t ω : EuclideanSpace ℝ (Fin d)) δe | F t] ω,
          yt t ω - u' t⟫_ℝ :=
      condExp_bilin_of_aestronglyMeasurable_right (B := innerSL ℝ) (μ := P) (m := F t)
        ((hyt_F t ht).sub_const (u' t)).aestronglyMeasurable
        (hterm_int t ht) (hgrad_int.sub hgHat_int)
    have hbias := norm_condExp_smoothnessBias_le (P := P) (m := F t) dom (f t) hβ hδ0 hδr
      (hyt_mem t ht) (v t)
    have hind := condExp_indicator (μ := P) (m := F t) (hterm_int t ht) (hA_F t ht)
    have hle_ae : (A t).indicator (P[term t | F t]) ≤ᵐ[P]
        fun ω ↦ (dom.D * (d : ℝ) * β * δe / 2) * (A t).indicator (fun _ ↦ (1 : ℝ)) ω := by
      filter_upwards [hpull, hce_sub, hbias] with ω hp hs hb
      by_cases h : ω ∈ A t
      · simp only [Set.indicator_of_mem h, mul_one]
        rw [hp, hs, inner_neg_left]
        have hcs := abs_real_inner_le_norm
          (P[fun ω ↦ smoothnessBias d (f t).fn (f t).grad (yt t ω)
            (v t ω : EuclideanSpace ℝ (Fin d)) δe | F t] ω) (yt t ω - u' t)
        have hneg : -⟪P[fun ω ↦ smoothnessBias d (f t).fn (f t).grad (yt t ω)
            (v t ω : EuclideanSpace ℝ (Fin d)) δe | F t] ω, yt t ω - u' t⟫_ℝ ≤
            (((d : ℝ) / 2) * β * δe) * dom.D :=
          (neg_le_abs _).trans (hcs.trans (mul_le_mul hb
            (dom.norm_sub_le_D (hyt_X t ht ω) (hu' t ht)) (norm_nonneg _) (by positivity)))
        linarith
      · simp [Set.indicator_of_notMem h]
    have h1 := integral_mono_ae (integrable_condExp.indicator (hA_mΩ t ht))
      (((integrable_const (1 : ℝ)).indicator (hA_mΩ t ht)).const_mul _) hle_ae
    rw [← integral_congr_ae hind, integral_condExp (F.le t), integral_const_mul] at h1
    exact h1
  have hrew_L : (fun ω ↦ ∑ t ∈ phaseEpochRounds step Smin d a s₀ b e ω,
      ⟪(f t).grad (y t ω) -
        tpvrGradEst d (f t).fn (y t ω) (m t ω) (v t ω : EuclideanSpace ℝ (Fin d)) δe,
        y t ω - u' t⟫_ℝ) =
      fun ω ↦ ∑ t ∈ Finset.Ico a b, (A t).indicator (term t) ω := by
    ext1 ω
    rw [phaseEpochRounds_def, Finset.sum_filter]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [Finset.mem_Ico] at ht
    by_cases h : phaseRunEpoch step Smin d a s₀ t ω = e
    · have hmem : ω ∈ A t := by simp [A, ht.1, ht.2, h]
      simp [h, hmem, term, yt, mt, Set.piecewise]
    · have hnot : ω ∉ A t := by simp [A, ht.1, ht.2, h]
      simp [h, Set.indicator_of_notMem hnot]
  have hrew_R : (fun ω ↦ ((phaseEpochRounds step Smin d a s₀ b e ω).card : ℝ)) =
      fun ω ↦ ∑ t ∈ Finset.Ico a b, (A t).indicator (fun _ ↦ (1 : ℝ)) ω := by
    ext1 ω
    rw [phaseEpochRounds_def, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [Finset.mem_Ico] at ht
    by_cases h : phaseRunEpoch step Smin d a s₀ t ω = e
    · have hmem : ω ∈ A t := by simp [A, ht.1, ht.2, h]
      simp [h, Set.indicator_of_mem hmem]
    · have hnot : ω ∉ A t := by simp [A, ht.1, ht.2, h]
      simp [h, Set.indicator_of_notMem hnot]
  rw [hrew_L, hrew_R,
    integral_finsetSum _ (fun t ht ↦ (hterm_int t ht).indicator (hA_mΩ t ht)),
    integral_finsetSum _ (fun t ht ↦ (integrable_const (1 : ℝ)).indicator (hA_mΩ t ht)),
    Finset.mul_sum]
  exact Finset.sum_le_sum hper_t

/-- Corollary of `expected_epochRounds_bias_le` with `δ_e = adaptiveDelta dom β H S_e`
and `b - a ≤ H`: the expected epoch-wide bias inner product is at most
`(dom.D / 2) * √(phaseBudget Smin e)`. -/
lemma expected_epochRounds_bias_le_sqrt {α Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} [NeZero d] (F : Filtration ℕ mΩ)
    {v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hv_meas : ∀ t, Measurable[mΩ] (v t))
    (hv_law : ∀ t, HasLaw (v t)
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) P)
    (hv_indep : ∀ t, Indep (F t) (MeasurableSpace.comap (v t) inferInstance) P)
    (dom : BcoDomain d) {L β : ℝ} (f : ℕ → SmoothConvexLoss dom.X L β) (hβ : 0 < β)
    {H : ℕ} (hH : 1 ≤ H) (step : ℕ → ℕ → α → Ω → (α × ℝ)) {Smin : ℝ} (hSmin : 0 < Smin)
    (a : ℕ) (s₀ : α) {b : ℕ} (hbH : b - a ≤ H) (e : ℕ)
    (hep_meas : ∀ t ∈ Finset.Ico a b, Measurable[F t] (phaseRunEpoch step Smin d a s₀ t))
    (y m : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (hy_meas : ∀ t ∈ Finset.Ico a b, Measurable[F t] (y t))
    (hy_mem : ∀ t ∈ Finset.Ico a b, ∀ ω,
      t ∈ phaseEpochRounds step Smin d a s₀ b e ω →
        y t ω ∈ dom.shrunkSet (adaptiveDelta dom β H (phaseBudget Smin e) / dom.r))
    (hm_meas : ∀ t ∈ Finset.Ico a b, Measurable[F t] (m t))
    (hm_bdd : ∀ t ∈ Finset.Ico a b, ∀ ω, ‖m t ω‖ ≤ L)
    (u' : ℕ → EuclideanSpace ℝ (Fin d)) (hu' : ∀ t ∈ Finset.Ico a b, u' t ∈ dom.X) :
    let δe := adaptiveDelta dom β H (phaseBudget Smin e)
    ∫ ω, ∑ t ∈ phaseEpochRounds step Smin d a s₀ b e ω,
        ⟪(f t).grad (y t ω) -
            tpvrGradEst d (f t).fn (y t ω) (m t ω) (v t ω : EuclideanSpace ℝ (Fin d)) δe,
          y t ω - u' t⟫_ℝ ∂P ≤
      (dom.D / 2) * Real.sqrt (phaseBudget Smin e) := by
  intro δe
  have hδ0 : 0 < δe := adaptiveDelta_pos dom hβ hH (phaseBudget_pos hSmin e)
  have hδr : δe ≤ dom.r := adaptiveDelta_le_r dom β H _
  have h1 := expected_epochRounds_bias_le F hv_meas hv_law hv_indep dom f hβ.le
    step Smin a s₀ b e hep_meas hδ0 hδr y m hy_meas hy_mem hm_meas hm_bdd u' hu'
  have hcard_int : Integrable (fun ω ↦ ((phaseEpochRounds step Smin d a s₀ b e ω).card : ℝ)) P := by
    have hrew : (fun ω ↦ ((phaseEpochRounds step Smin d a s₀ b e ω).card : ℝ)) =
        fun ω ↦ ∑ t ∈ Finset.Ico a b,
          {ω' | t ∈ phaseEpochRounds step Smin d a s₀ b e ω'}.indicator (fun _ ↦ (1 : ℝ)) ω := by
      ext1 ω; rw [phaseEpochRounds_def, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      rw [Finset.mem_Ico] at ht
      by_cases h : phaseRunEpoch step Smin d a s₀ t ω = e <;> simp [h, ht.1, ht.2]
    rw [hrew]
    refine integrable_finsetSum _ fun t ht ↦ (integrable_const (1 : ℝ)).indicator ?_
    exact F.le t _ (measurableSet_mem_phaseEpochRounds_of_epoch step Smin d a s₀ b e t
      (hep_meas t ht))
  have hcard_le : ∫ ω, ((phaseEpochRounds step Smin d a s₀ b e ω).card : ℝ) ∂P ≤ (H : ℝ) := by
    have hle := integral_mono hcard_int (integrable_const (H : ℝ)) fun ω ↦ by
      have hc : (phaseEpochRounds step Smin d a s₀ b e ω).card ≤ H :=
        ((Finset.card_le_card (phaseEpochRounds_subset_Ico step Smin d a s₀ b e ω)).trans_eq
          (Nat.card_Ico a b)).trans hbH
      exact_mod_cast hc
    simpa [integral_const, probReal_univ] using hle
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 (NeZero.pos d)
  have hH' : (0 : ℝ) < H := by exact_mod_cast hH
  have hD : 0 ≤ dom.D := dom.D_nonneg
  have hδH : δe * (H : ℝ) ≤ Real.sqrt (phaseBudget Smin e) / ((d : ℝ) * β) := by
    calc δe * (H : ℝ)
        ≤ (Real.sqrt (phaseBudget Smin e) / ((d : ℝ) * β * (H : ℝ))) * (H : ℝ) :=
          mul_le_mul_of_nonneg_right (adaptiveDelta_le_sqrt_div dom β H _) hH'.le
      _ = Real.sqrt (phaseBudget Smin e) / ((d : ℝ) * β) := by field_simp [hd.ne', hβ.ne', hH'.ne']
  calc ∫ ω, ∑ t ∈ phaseEpochRounds step Smin d a s₀ b e ω,
          ⟪(f t).grad (y t ω) -
              tpvrGradEst d (f t).fn (y t ω) (m t ω) (v t ω : EuclideanSpace ℝ (Fin d)) δe,
            y t ω - u' t⟫_ℝ ∂P
      ≤ (dom.D * (d : ℝ) * β * δe / 2) * (H : ℝ) :=
        h1.trans (mul_le_mul_of_nonneg_left hcard_le (by positivity))
    _ = (dom.D * (d : ℝ) * β / 2) * (δe * (H : ℝ)) := by ring
    _ ≤ (dom.D * (d : ℝ) * β / 2) * (Real.sqrt (phaseBudget Smin e) / ((d : ℝ) * β)) :=
        mul_le_mul_of_nonneg_left hδH (by positivity)
    _ = (dom.D / 2) * Real.sqrt (phaseBudget Smin e) := by field_simp [hd.ne', hβ.ne']

/-- Pathwise trigger-round inner-product bound for epoch `e`. -/
lemma sum_trigger_inner_le {α Ω : Type*} {d : ℕ} (dom : BcoDomain d) {L β : ℝ}
    (f : ℕ → SmoothConvexLoss dom.X L β)
    (step : ℕ → ℕ → α → Ω → (α × ℝ)) (Smin : ℝ) (a : ℕ) (s₀ : α) (b e : ℕ) (ω : Ω)
    (y m gHat : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (u' : ℕ → EuclideanSpace ℝ (Fin d))
    (hy_X : ∀ t ∈ phaseEpochTrigger step Smin d a s₀ b e ω, y t ω ∈ dom.X)
    (hm_bdd : ∀ t ∈ phaseEpochTrigger step Smin d a s₀ b e ω, ‖m t ω‖ ≤ L)
    (hu' : ∀ t ∈ phaseEpochTrigger step Smin d a s₀ b e ω, u' t ∈ dom.X) :
    ∑ t ∈ phaseEpochTrigger step Smin d a s₀ b e ω,
        ⟪gHat t ω - (f t).grad (y t ω), y t ω - u' t⟫_ℝ ≤
      dom.D * (∑ t ∈ phaseEpochTrigger step Smin d a s₀ b e ω, ‖gHat t ω - m t ω‖) +
        2 * L * dom.D * ((phaseEpochTrigger step Smin d a s₀ b e ω).card : ℝ) := by
  have hstep : ∀ t ∈ phaseEpochTrigger step Smin d a s₀ b e ω,
      ⟪gHat t ω - (f t).grad (y t ω), y t ω - u' t⟫_ℝ ≤
        dom.D * ‖gHat t ω - m t ω‖ + 2 * L * dom.D := fun t ht ↦ by
    have hsplit : gHat t ω - (f t).grad (y t ω) =
        (gHat t ω - m t ω) + (m t ω - (f t).grad (y t ω)) := by abel
    have hnorm : ‖gHat t ω - (f t).grad (y t ω)‖ ≤ ‖gHat t ω - m t ω‖ + 2 * L := by
      rw [hsplit]
      have h2 : ‖m t ω - (f t).grad (y t ω)‖ ≤ 2 * L :=
        (norm_sub_le _ _).trans (by linarith [hm_bdd t ht, (f t).grad_norm_le _ (hy_X t ht)])
      exact (norm_add_le _ _).trans (add_le_add le_rfl h2)
    have hcs := (le_abs_self _).trans (abs_real_inner_le_norm
      (gHat t ω - (f t).grad (y t ω)) (y t ω - u' t))
    have hnn : 0 ≤ ‖gHat t ω - m t ω‖ + 2 * L := by
      linarith [norm_nonneg (gHat t ω - m t ω), hm_bdd t ht, norm_nonneg (m t ω)]
    have hprod := mul_le_mul hnorm (dom.norm_sub_le_D (hy_X t ht) (hu' t ht)) (norm_nonneg _) hnn
    linarith
  calc ∑ t ∈ phaseEpochTrigger step Smin d a s₀ b e ω,
          ⟪gHat t ω - (f t).grad (y t ω), y t ω - u' t⟫_ℝ
      ≤ ∑ t ∈ phaseEpochTrigger step Smin d a s₀ b e ω,
          (dom.D * ‖gHat t ω - m t ω‖ + 2 * L * dom.D) := Finset.sum_le_sum hstep
    _ = dom.D * (∑ t ∈ phaseEpochTrigger step Smin d a s₀ b e ω, ‖gHat t ω - m t ω‖) +
          2 * L * dom.D * ((phaseEpochTrigger step Smin d a s₀ b e ω).card : ℝ) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]; ring

/-- Phase-wide Cauchy–Schwarz trigger bound: summing `‖gHat t ω - m t ω‖` over trigger rounds in
epochs `0, ..., M - 1` is at most `√(M * phaseObsResidual)`. -/
lemma sum_trigger_norm_le_sqrt {α Ω : Type*} {d : ℕ}
    (step : ℕ → ℕ → α → Ω → (α × ℝ)) (Smin : ℝ) (a : ℕ) (s₀ : α) (b M : ℕ) (ω : Ω)
    (gHat m : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (hres0 : ∀ t ∈ Finset.Ico a b, 0 ≤ phaseStepRes step Smin d a s₀ t ω)
    (hstepRes : ∀ t ∈ Finset.Ico a b, ‖gHat t ω - m t ω‖ ^ 2 ≤ phaseStepRes step Smin d a s₀ t ω) :
    ∑ e ∈ Finset.range M, ∑ t ∈ phaseEpochTrigger step Smin d a s₀ b e ω, ‖gHat t ω - m t ω‖ ≤
      Real.sqrt ((M : ℝ) * phaseObsResidual step Smin d a s₀ b ω) := by
  let U : Finset ℕ := (Finset.range M).biUnion (fun e ↦ phaseEpochTrigger step Smin d a s₀ b e ω)
  have hdisj : Set.PairwiseDisjoint (Finset.range M : Set ℕ)
      (fun e ↦ phaseEpochTrigger step Smin d a s₀ b e ω) := by
    intro e₁ _ e₂ _ he
    exact ((phaseEpochRounds_pairwiseDisjoint step Smin d a s₀ b ω) trivial trivial he).mono
      (phaseEpochTrigger_subset step Smin d a s₀ b e₁ ω)
      (phaseEpochTrigger_subset step Smin d a s₀ b e₂ ω)
  have hU_sub : U ⊆ Finset.Ico a b := Finset.biUnion_subset.2 fun e _ ↦
    (phaseEpochTrigger_subset step Smin d a s₀ b e ω).trans
      (phaseEpochRounds_subset_Ico step Smin d a s₀ b e ω)
  have hU_card : U.card ≤ M := by
    rw [Finset.card_biUnion hdisj]
    calc ∑ e ∈ Finset.range M, (phaseEpochTrigger step Smin d a s₀ b e ω).card
        ≤ ∑ _ ∈ Finset.range M, 1 := Finset.sum_le_sum fun e _ ↦
          phaseEpochTrigger_card_le step Smin d a s₀ b e ω
      _ = M := by simp
  have hsum_eq : ∑ e ∈ Finset.range M,
      ∑ t ∈ phaseEpochTrigger step Smin d a s₀ b e ω, ‖gHat t ω - m t ω‖ =
      ∑ t ∈ U, ‖gHat t ω - m t ω‖ := (Finset.sum_biUnion hdisj).symm
  rw [hsum_eq]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq U (fun _ ↦ (1 : ℝ)) (fun t ↦ ‖gHat t ω - m t ω‖)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  have hsq_le : ∑ t ∈ U, ‖gHat t ω - m t ω‖ ^ 2 ≤ phaseObsResidual step Smin d a s₀ b ω := by
    rw [phaseObsResidual_eq]
    exact (Finset.sum_le_sum fun t ht ↦ hstepRes t (hU_sub ht)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hU_sub fun t ht _ ↦ hres0 t ht)
  have hprod_le : (∑ t ∈ U, ‖gHat t ω - m t ω‖) ^ 2 ≤
      (M : ℝ) * phaseObsResidual step Smin d a s₀ b ω :=
    hcs.trans (mul_le_mul (by exact_mod_cast hU_card) hsq_le
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg M))
  exact Real.le_sqrt_of_sq_le hprod_le

end StoppingRoundBias

/-! ### Counterexample to Unadjusted `J^\circ` Conditioning (`app_two_point.tex:699`) -/

section Counterexample

/-- Genuine-carrier counterexample to the `J^\circ`-conditioned bias inequality claimed in the
proofs of `lem:epoch-regret-anytime` (`app_two_point.tex:699`) and `lem:dyn-epoch`
(`app_implications.tex:192`). On `d = 9`, `dom = unitBallDomain 9`, `L = 1`, `H = 1`,
`S = adaptiveSmin 1 = 1`, linear loss `f_0(x) = ⟪e_0, x⟫`, `y_0 = 0`, `m_0 = 0`, and
`xStar = -e_0`, there exists `β > 0` such that the single-round epoch with
`δ = adaptiveDelta dom β 1 S` has strictly larger expected `J^\circ`-restricted bias inner product
than `(dom.D * 9 * β * δ / 2) * E[|J^\circ|]`. -/
theorem exists_goodPrefix_condBias_exceeds :
    let dom := unitBallDomain 9
    let S := adaptiveSmin 1
    let e0 : EuclideanSpace ℝ (Fin 9) := EuclideanSpace.single 0 (1 : ℝ)
    let xStar : EuclideanSpace ℝ (Fin 9) := -e0
    ∃ β > (0 : ℝ), ∃ f : SmoothConvexLoss dom.X 1 β,
      let δ := adaptiveDelta dom β 1 S
      let yStar : EuclideanSpace ℝ (Fin 9) := (1 - δ / dom.r) • xStar
      let gHat : sphereSampleSpace 9 → EuclideanSpace ℝ (Fin 9) :=
        fun ω ↦ tpvrGradEst 9 f.fn 0 0 (ω 0 : EuclideanSpace ℝ (Fin 9)) δ
      let goodEvent : Set (sphereSampleSpace 9) :=
        {ω | ‖gHat ω‖ ^ 2 ≤ 8 * (9 : ℝ) * S}
      xStar ∈ dom.X ∧ yStar ∈ dom.shrunkSet (δ / dom.r) ∧
        (dom.D * (9 : ℝ) * β * δ / 2) * (sphereMeasure 9).real goodEvent <
          ∫ ω, goodEvent.indicator (fun ω ↦ ⟪f.grad 0 - gHat ω, 0 - yStar⟫_ℝ) ω
            ∂sphereMeasure 9 := by
  intro dom S e0 xStar
  let μ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 9))
  let A : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 9)) 1) :=
    {u | 8 / (9 : ℝ) < ((u : EuclideanSpace ℝ (Fin 9)) 0) ^ 2}
  let φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 9)) 1 → ℝ :=
    fun u ↦ 9 * ((u : EuclideanSpace ℝ (Fin 9)) 0) ^ 2 - 1
  have hcont_coord : Continuous
      (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 9)) 1 ↦
        (u : EuclideanSpace ℝ (Fin 9)) 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 9 ↦ ℝ) 0).comp continuous_subtype_val
  have hcont_φ : Continuous φ := (continuous_const.mul (hcont_coord.pow 2)).sub continuous_const
  have hA_open : IsOpen A := isOpen_lt continuous_const (hcont_coord.pow 2)
  have hA_meas : MeasurableSet A := hA_open.measurableSet
  have hφ_int : Integrable φ μ := hcont_φ.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace φ)
  have hφ_zero : ∫ u, φ u ∂μ = 0 := by
    have hsq_eq : (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 9)) 1 ↦
        ((u : EuclideanSpace ℝ (Fin 9)) 0) ^ 2) =
        fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 9)) 1 ↦
          (u : EuclideanSpace ℝ (Fin 9)) 0 * (u : EuclideanSpace ℝ (Fin 9)) 0 := by
      ext1 u; rw [sq]
    have hint_sq : Integrable (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 9)) 1 ↦
        9 * ((u : EuclideanSpace ℝ (Fin 9)) 0) ^ 2) μ :=
      (continuous_const.mul (hcont_coord.pow 2)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hφ_eq : φ = fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 9)) 1 ↦
        9 * ((u : EuclideanSpace ℝ (Fin 9)) 0) ^ 2 - 1 := rfl
    rw [hφ_eq, integral_sub hint_sq (integrable_const 1), integral_const_mul, hsq_eq,
      integral_sphere_coord_mul_coord (0 : Fin 9) (0 : Fin 9), integral_const, smul_eq_mul,
      probReal_univ, one_mul]
    simp
  let c0 : ℝ := ∫ u, A.indicator φ u ∂μ
  have hc0_pos : 0 < c0 := by
    let U : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 9)) 1) :=
      {u | (19 : ℝ) / 20 < (u : EuclideanSpace ℝ (Fin 9)) 0}
    have hU_open : IsOpen U := isOpen_lt continuous_const hcont_coord
    have he0_mem : (⟨e0, by simp [e0]⟩ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 9)) 1) ∈ U := by
      change (19 : ℝ) / 20 < (e0 : EuclideanSpace ℝ (Fin 9)) 0
      simp [e0]; norm_num
    have hU_pos : 0 < μ U := by
      have hsup : (⟨e0, by simp [e0]⟩ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 9)) 1) ∈
          μ.support := by
        rw [TauCeti.Probability.support_uniformSphereMeasure]; trivial
      rw [Measure.support_eq_forall_isOpen] at hsup
      exact hsup U he0_mem hU_open
    have hU_real_pos : 0 < μ.real U := ENNReal.toReal_pos hU_pos.ne' (measure_ne_top μ U)
    have hpw : ∀ u, U.indicator (fun _ ↦ (7 : ℝ)) u ≤ A.indicator φ u := fun u ↦ by
      by_cases hu : u ∈ U
      · have hcoord : (19 : ℝ) / 20 < (u : EuclideanSpace ℝ (Fin 9)) 0 := hu
        have hsq_gt : 8 / (9 : ℝ) < ((u : EuclideanSpace ℝ (Fin 9)) 0) ^ 2 := by nlinarith
        have hmemA : u ∈ A := hsq_gt
        simp only [Set.indicator_of_mem hu, Set.indicator_of_mem hmemA, φ]
        nlinarith
      · simp only [Set.indicator_of_notMem hu]
        by_cases hA : u ∈ A
        · simp only [Set.indicator_of_mem hA, φ]
          have hgt : 8 / (9 : ℝ) < ((u : EuclideanSpace ℝ (Fin 9)) 0) ^ 2 := hA
          linarith
        · simp [Set.indicator_of_notMem hA]
    have hle := integral_mono ((integrable_const (7 : ℝ)).indicator hU_open.measurableSet)
      (hφ_int.indicator hA_meas) hpw
    rw [integral_indicator_const _ hU_open.measurableSet, smul_eq_mul] at hle
    have h7 : 0 < μ.real U * 7 := by positivity
    exact h7.trans_le hle
  let β : ℝ := c0 / 18
  have hβ_pos : 0 < β := by dsimp only [β]; linarith
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  let f : SmoothConvexLoss dom.X 1 β :=
    { fn := fun x ↦ ⟪e0, x⟫_ℝ
      grad := fun _ ↦ e0
      convex := (innerSL ℝ e0).toLinearMap.convexOn dom.convex
      hasFDeriv := fun _ ↦ (innerSL ℝ e0).hasFDerivAt
      lipschitzOn := by
        refine LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ ?_
        rw [Real.dist_eq, ← inner_sub_right, dist_eq_norm]
        simpa [he0_norm] using abs_real_inner_le_norm e0 (x - y)
      grad_norm_le := fun _ _ ↦ he0_norm.le
      smoothOn := fun _ _ _ _ ↦ by
        simp only [sub_self, norm_zero]
        exact mul_nonneg hβ_pos.le (norm_nonneg _) }
  refine ⟨β, hβ_pos, f, ?_⟩
  dsimp only
  set δ := adaptiveDelta dom β 1 S
  have hS : S = 1 := by simp [S]
  have hδ_pos : 0 < δ := adaptiveDelta_pos dom hβ_pos le_rfl (adaptiveSmin_pos 1)
  have hδ_half : δ ≤ (1 : ℝ) / 2 := by
    have h := adaptiveDelta_le_half_r dom β 1 S
    have hr : dom.r = 1 := rfl
    rwa [hr] at h
  have hxStar_mem : xStar ∈ dom.X := by
    change -e0 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 9)) 1
    rw [Metric.mem_closedBall, dist_zero_right, norm_neg, he0_norm]
  have hyStar_mem : (1 - δ / dom.r) • xStar ∈ dom.shrunkSet (δ / dom.r) :=
    dom.smul_mem_shrunkSet hxStar_mem
  refine ⟨hxStar_mem, hyStar_mem, ?_⟩
  have hgHat_eq : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 9)) 1,
      tpvrGradEst 9 f.fn 0 0 (u : EuclideanSpace ℝ (Fin 9)) δ =
        ((9 : ℝ) * (u : EuclideanSpace ℝ (Fin 9)) 0) • (u : EuclideanSpace ℝ (Fin 9)) := fun u ↦ by
    have hcd : centeredDiff f.fn 0 0 (u : EuclideanSpace ℝ (Fin 9)) δ =
        2 * δ * (u : EuclideanSpace ℝ (Fin 9)) 0 := by
      change f.fn (0 + δ • (u : EuclideanSpace ℝ (Fin 9))) -
          f.fn (0 - δ • (u : EuclideanSpace ℝ (Fin 9))) -
          2 * δ * ⟪0, (u : EuclideanSpace ℝ (Fin 9))⟫_ℝ = _
      simp only [zero_add, zero_sub, inner_zero_left, mul_zero, sub_zero, f, inner_smul_right,
        inner_neg_right, EuclideanSpace.inner_single_left, e0, RCLike.conj_to_real, one_mul]
      ring
    change 0 + ((9 : ℝ) / (2 * δ) * centeredDiff f.fn 0 0 (u : EuclideanSpace ℝ (Fin 9)) δ) •
        (u : EuclideanSpace ℝ (Fin 9)) = _
    rw [zero_add, hcd]
    congr 1; field_simp [hδ_pos.ne']
  have hgood_eq : {ω : sphereSampleSpace 9 |
      ‖tpvrGradEst 9 f.fn 0 0 (ω 0 : EuclideanSpace ℝ (Fin 9)) δ‖ ^ 2 ≤ 8 * (9 : ℝ) * S} =
      (fun ω : sphereSampleSpace 9 ↦ ω 0) ⁻¹' Aᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_compl_iff, A, hgHat_eq (ω 0), hS,
      mul_one]
    have hu1 : ‖(ω 0 : EuclideanSpace ℝ (Fin 9))‖ = 1 := by simp
    rw [norm_smul, Real.norm_eq_abs, hu1, mul_one, sq_abs, mul_pow]
    constructor <;> intro h <;> nlinarith
  have hinner_eq : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 9)) 1,
      ⟪f.grad 0 - tpvrGradEst 9 f.fn 0 0 (u : EuclideanSpace ℝ (Fin 9)) δ,
        0 - (1 - δ / dom.r) • xStar⟫_ℝ = -(1 - δ) * φ u := fun u ↦ by
    have hdom_r : dom.r = 1 := rfl
    rw [hgHat_eq u, hdom_r, div_one, zero_sub, show -((1 - δ) • xStar) = (1 - δ) • e0 by
      simp [xStar, smul_neg]]
    change ⟪e0 - ((9 : ℝ) * (u : EuclideanSpace ℝ (Fin 9)) 0) • (u : EuclideanSpace ℝ (Fin 9)),
      (1 - δ) • e0⟫_ℝ = _
    rw [inner_smul_right, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, he0_norm,
      one_pow, real_inner_comm e0 (u : EuclideanSpace ℝ (Fin 9)),
      EuclideanSpace.inner_single_left]
    simp only [RCLike.conj_to_real, one_mul, φ]; ring
  have hint_eq : ∫ ω, {ω' : sphereSampleSpace 9 |
      ‖tpvrGradEst 9 f.fn 0 0 (ω' 0 : EuclideanSpace ℝ (Fin 9)) δ‖ ^ 2 ≤ 8 * (9 : ℝ) * S}.indicator
        (fun ω' ↦ ⟪f.grad 0 - tpvrGradEst 9 f.fn 0 0 (ω' 0 : EuclideanSpace ℝ (Fin 9)) δ,
          0 - (1 - δ / dom.r) • xStar⟫_ℝ) ω ∂sphereMeasure 9 = (1 - δ) * c0 := by
    rw [hgood_eq]
    let ψ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 9)) 1 → ℝ :=
      Aᶜ.indicator (fun u ↦ -(1 - δ) * φ u)
    have hcomp : (fun ω : sphereSampleSpace 9 ↦
        ((fun ω' : sphereSampleSpace 9 ↦ ω' 0) ⁻¹' Aᶜ).indicator
          (fun ω' ↦ ⟪f.grad 0 - tpvrGradEst 9 f.fn 0 0 (ω' 0 : EuclideanSpace ℝ (Fin 9)) δ,
            0 - (1 - δ / dom.r) • xStar⟫_ℝ) ω) = ψ ∘ (fun ω : sphereSampleSpace 9 ↦ ω 0) := by
      ext1 ω
      by_cases h : ω 0 ∈ Aᶜ
      · have hpre : ω ∈ (fun ω' : sphereSampleSpace 9 ↦ ω' 0) ⁻¹' Aᶜ := h
        rw [Set.indicator_of_mem hpre, Function.comp_apply]
        dsimp only [ψ]; rw [Set.indicator_of_mem h, hinner_eq (ω 0)]
      · have hpre : ω ∉ (fun ω' : sphereSampleSpace 9 ↦ ω' 0) ⁻¹' Aᶜ := h
        rw [Set.indicator_of_notMem hpre, Function.comp_apply]
        dsimp only [ψ]; rw [Set.indicator_of_notMem h]
    have hψ_meas : AEStronglyMeasurable ψ μ :=
      ((continuous_const.mul hcont_φ).measurable.indicator hA_meas.compl).aestronglyMeasurable
    rw [hcomp, (hasLaw_eval_sphereMeasure 9 0).integral_comp hψ_meas]
    have hsplit_ind : ∀ u, ψ u = (-(1 - δ)) * (φ u - A.indicator φ u) := fun u ↦ by
      by_cases h : u ∈ A
      · have hnot : u ∉ Aᶜ := by simpa using h
        simp [ψ, Set.indicator_of_notMem hnot, Set.indicator_of_mem h]
      · have hmem : u ∈ Aᶜ := h
        simp [ψ, Set.indicator_of_mem hmem, Set.indicator_of_notMem h]
    simp_rw [hsplit_ind]
    rw [integral_const_mul, integral_sub hφ_int (hφ_int.indicator hA_meas), hφ_zero]
    dsimp only [c0]; ring
  rw [hint_eq]
  have hprob_le : (sphereMeasure 9).real {ω : sphereSampleSpace 9 |
      ‖tpvrGradEst 9 f.fn 0 0 (ω 0 : EuclideanSpace ℝ (Fin 9)) δ‖ ^ 2 ≤ 8 * (9 : ℝ) * S} ≤ 1 :=
    measureReal_le_one
  have hdom_D : dom.D = 2 := rfl
  rw [hdom_D]
  have hupper : (2 * (9 : ℝ) * β * δ / 2) * (sphereMeasure 9).real {ω : sphereSampleSpace 9 |
      ‖tpvrGradEst 9 f.fn 0 0 (ω 0 : EuclideanSpace ℝ (Fin 9)) δ‖ ^ 2 ≤ 8 * (9 : ℝ) * S} ≤
      (9 / 2) * β := by
    have h1 : 2 * (9 : ℝ) * β * δ / 2 ≤ (9 / 2) * β := by nlinarith
    have h2 : 0 ≤ (9 / 2) * β := by linarith
    have h3 : (2 * (9 : ℝ) * β * δ / 2) * (sphereMeasure 9).real {ω : sphereSampleSpace 9 |
        ‖tpvrGradEst 9 f.fn 0 0 (ω 0 : EuclideanSpace ℝ (Fin 9)) δ‖ ^ 2 ≤ 8 * (9 : ℝ) * S} ≤
        ((9 / 2) * β) * 1 :=
      mul_le_mul h1 hprob_le measureReal_nonneg h2
    linarith
  have hlower : c0 / 2 ≤ (1 - δ) * c0 := by nlinarith
  have hstrict : (9 / 2) * β < c0 / 2 := by dsimp only [β]; linarith
  linarith

end Counterexample

end Papers.arxiv_2605_22191

end
