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

public import Papers.arxiv_2605_22191.AdaptiveAux

import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Adaptive Phase and Cumulative Regret Guarantees for `TP-VR-Opt+`

Complete formalization of the phase regret bound (`lem:phase-regret`), cumulative horizon-free
adaptive regret guarantee (`thm:tp-vr-adaptive`), and intended-domain two-phase non-vacuity
witness for `TP-VR-Opt+` (`alg:tp-vr-adaptive`) in `arXiv:2605.22191v1`.

## Main declarations

- `Papers.arxiv_2605_22191.maxPhaseEpochs`,
  `Papers.arxiv_2605_22191.phase_staticRegret_le`,
  `Papers.arxiv_2605_22191.phase_regret_le`: deterministic epoch-count cap and expected phase
  regret bounds (`lem:phase-regret`).
- `Papers.arxiv_2605_22191.tpvr_adaptive_staticRegret_le`,
  `Papers.arxiv_2605_22191.tpvr_adaptive_regret_phases`,
  `Papers.arxiv_2605_22191.tpvr_adaptive_regret`: horizon-free adaptive static regret bounds
  for `TP-VR-Opt+` (`thm:tp-vr-adaptive`).
- `Papers.arxiv_2605_22191.tpvr_adaptive_nonvacuous`: concrete intended-domain two-phase
  non-vacuity witness on `unitBallDomain 2` at `T = 2`.

## Source correspondence

Corresponds to `arXiv:2605.22191v1`, `sec:tp-vr-adaptive` (`twopoint_vr.tex` lines 298–312) and
`app_two_point.tex` lines 1169–1251:
- Lemma `lem:phase-regret`: `phase_staticRegret_le`, `phase_regret_le`.
- Theorem `thm:tp-vr-adaptive`: `tpvr_adaptive_staticRegret_le`, `tpvr_adaptive_regret_phases`,
  `tpvr_adaptive_regret`.

## Formalization Notes

See `README.md#formalization-notes` for the stopping-round conditioning repair on
`lem:epoch-regret-anytime` (`app_two_point.tex:699`) and the `S_{\min} = \max\{1, L^2\}`
initialization in `lem:phase-regret` (`app_two_point.tex:1170`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2605_22191

/-! ### Lemma `lem:phase-regret` (`app_two_point.tex:1169–1205`) -/

section PhaseRegret

private lemma meas_mono_adapt {Ω α : Type*} [MeasurableSpace α] {m mΩ : MeasurableSpace Ω}
    (hm : m ≤ mΩ) {f : Ω → α} (hf : Measurable[m] f) : Measurable[mΩ] f :=
  hf.mono hm le_rfl

private lemma integrable_sum_epoch_indicator {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (a b : ℕ) {S : Ω → Finset ℕ}
    (hsub : ∀ ω, S ω ⊆ Finset.Ico a b)
    (hmeas_set : ∀ t ∈ Finset.Ico a b, MeasurableSet[mΩ] {ω | t ∈ S ω})
    {g : ℕ → Ω → ℝ} (hg_meas : ∀ t ∈ Finset.Ico a b, Measurable[mΩ] (g t))
    {B : ℝ} (hg_bdd : ∀ t ∈ Finset.Ico a b, ∀ ω, |g t ω| ≤ B) :
    Integrable (fun ω ↦ ∑ t ∈ S ω, g t ω) P := by
  have hrew : (fun ω ↦ ∑ t ∈ S ω, g t ω) =
      fun ω ↦ ∑ t ∈ Finset.Ico a b, {ω' | t ∈ S ω'}.indicator (g t) ω := by
    ext1 ω
    have hfilt : S ω = (Finset.Ico a b).filter (fun t ↦ t ∈ S ω) := by
      ext t; simp only [Finset.mem_filter]
      exact ⟨fun h ↦ ⟨hsub ω h, h⟩, fun h ↦ h.2⟩
    conv_lhs => rw [hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    by_cases h : t ∈ S ω <;> simp [h]
  rw [hrew]
  refine integrable_finsetSum _ fun t ht ↦ ?_
  refine (Integrable.of_bound (hg_meas t ht).aestronglyMeasurable B
    (Eventually.of_forall fun ω ↦ ?_)).indicator (hmeas_set t ht)
  rw [Real.norm_eq_abs]; exact hg_bdd t ht ω

/-- Elementary `Real.sqrt` Jensen inequality `∫ ω, √(X ω) ∂P ≤ √(∫ ω, X ω ∂P)` on a probability
space via `√x ≤ x / (2 c) + c / 2` for `c > 0`. -/
private lemma integral_sqrt_le_sqrt_integral {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX0 : ∀ ω, 0 ≤ X ω) (hX_int : Integrable X P) :
    ∫ ω, Real.sqrt (X ω) ∂P ≤ Real.sqrt (∫ ω, X ω ∂P) := by
  have hpw_c : ∀ {c : ℝ}, 0 < c → ∀ ω, Real.sqrt (X ω) ≤ X ω / (2 * c) + c / 2 := by
    intro c hc ω
    have hsq : 0 ≤ (Real.sqrt (X ω) - c) ^ 2 := sq_nonneg _
    have hexp : (Real.sqrt (X ω) - c) ^ 2 =
        X ω - 2 * c * Real.sqrt (X ω) + c ^ 2 := by
      rw [sub_sq, Real.sq_sqrt (hX0 ω)]; ring
    have hmul : 2 * c * Real.sqrt (X ω) ≤ X ω + c ^ 2 := by linarith
    calc Real.sqrt (X ω)
        = (2 * c * Real.sqrt (X ω)) / (2 * c) := by field_simp [hc.ne']
      _ ≤ (X ω + c ^ 2) / (2 * c) := div_le_div_of_nonneg_right hmul (by positivity)
      _ = X ω / (2 * c) + c / 2 := by field_simp [hc.ne']
  have hsq_int : Integrable (fun ω ↦ Real.sqrt (X ω)) P := by
    refine Integrable.mono' ((hX_int.div_const 2).add (integrable_const (1 / 2)))
      (Real.continuous_sqrt.comp_aestronglyMeasurable hX_int.1) (Eventually.of_forall fun ω ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    simpa using hpw_c one_pos ω
  have h_bound : ∀ {c : ℝ}, 0 < c →
      ∫ ω, Real.sqrt (X ω) ∂P ≤ (∫ ω, X ω ∂P) / (2 * c) + c / 2 := by
    intro c hc
    have hf1_int : Integrable (fun ω ↦ X ω / (2 * c)) P := hX_int.div_const (2 * c)
    have hf2_int : Integrable (fun _ : Ω ↦ c / 2) P := integrable_const (c / 2)
    have h1 : ∫ ω, Real.sqrt (X ω) ∂P ≤ ∫ ω, (X ω / (2 * c) + c / 2) ∂P :=
      integral_mono hsq_int (hf1_int.add hf2_int) (hpw_c hc)
    rw [integral_add hf1_int hf2_int, integral_div, integral_const, smul_eq_mul,
      probReal_univ, one_mul] at h1
    exact h1
  have hI0 : 0 ≤ ∫ ω, X ω ∂P := integral_nonneg hX0
  rcases hI0.eq_or_lt with hzero | hpos
  · rw [← hzero, Real.sqrt_zero]
    by_contra hgt
    have hc : 0 < ∫ ω, Real.sqrt (X ω) ∂P := lt_of_not_ge hgt
    have hb := h_bound hc
    rw [← hzero, zero_div, zero_add] at hb
    linarith
  · have hc : 0 < Real.sqrt (∫ ω, X ω ∂P) := Real.sqrt_pos.2 hpos
    refine (h_bound hc).trans_eq ?_
    have heq : (∫ ω, X ω ∂P) / (2 * Real.sqrt (∫ ω, X ω ∂P)) =
        Real.sqrt (∫ ω, X ω ∂P) / 2 := by
      rw [div_eq_div_iff (by positivity) two_ne_zero]
      nlinarith [Real.sq_sqrt hpos.le]
    linarith

/-- Deterministic upper bound `⌈log₂(d H + 2)⌉` on the number of active sensitivity epochs in a
phase of length `H`. -/
def maxPhaseEpochs (d H : ℕ) : ℕ :=
  Nat.clog 2 (d * H + 2)

lemma maxPhaseEpochs_def : maxPhaseEpochs = fun d H ↦ Nat.clog 2 (d * H + 2) := by rfl

@[simp] lemma maxPhaseEpochs_apply (d H : ℕ) :
    maxPhaseEpochs d H = Nat.clog 2 (d * H + 2) := by rfl

lemma maxPhaseEpochs_mono_right (d : ℕ) {H₁ H₂ : ℕ} (h : H₁ ≤ H₂) :
    maxPhaseEpochs d H₁ ≤ maxPhaseEpochs d H₂ :=
  Nat.clog_mono_right 2 (by nlinarith)

lemma maxPhaseEpochs_le_log {d H : ℕ} (hd : 1 ≤ d) (hH : 1 ≤ H) :
    (maxPhaseEpochs d H : ℝ) ≤ Real.log (2 * (d : ℝ) * H) / Real.log 2 + 2 :=
  clog_mul_add_two_le_log hd hH

private lemma tpvrPlus_phaseLastEpoch_lt {Ω : Type*} {d : ℕ} [NeZero d] (dom : BcoDomain d)
    {L β : ℝ} (f : ℕ → SmoothConvexLoss dom.X L β) (hβ : 0 < β)
    {m : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hm_bdd : ∀ t ω, ‖m t ω‖ ≤ L)
    (v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (y0 : EuclideanSpace ℝ (Fin d)) {k b : ℕ} (hb : b ≤ phaseStart (k + 1)) (ω : Ω) :
    phaseLastEpoch (tpvrPlusPhaseStep dom L β (fun t ↦ (f t).fn) m v y0 k)
      (adaptiveSmin L) d (phaseStart k) 0 b ω < maxPhaseEpochs d (phaseLen k) := by
  have hbH : b - phaseStart k ≤ phaseLen k := by have := phaseStart_succ k; omega
  refine phaseLastEpoch_lt_bound _ (adaptiveSmin_pos L) (sq_le_adaptiveSmin L)
    (NeZero.one_le (n := d)) (phaseLen_pos k) (phaseStart k) 0 hbH (ω := ω)
    (fun t ht ↦ ?_) (fun t ht ↦ ?_)
  · have hIco : t ∈ Finset.Ico (phaseStart k) (phaseStart (k + 1)) :=
      Finset.mem_Ico.2 ⟨(Finset.mem_Ico.1 ht).1, (Finset.mem_Ico.1 ht).2.trans_le hb⟩
    rw [tpvrPlusStepRes_eq_of_mem dom L β (fun s ↦ (f s).fn) m v y0 hIco ω]
    positivity
  · have hIco : t ∈ Finset.Ico (phaseStart k) (phaseStart (k + 1)) :=
      Finset.mem_Ico.2 ⟨(Finset.mem_Ico.1 ht).1, (Finset.mem_Ico.1 ht).2.trans_le hb⟩
    rw [tpvrPlusStepRes_eq_of_mem dom L β (fun s ↦ (f s).fn) m v y0 hIco ω]
    exact (pow_le_pow_left₀ (norm_nonneg _)
      (norm_tpvrPlusGrad_sub_le dom f hβ hm_bdd v y0 t ω) 2).trans_eq (by ring)

/-- **Lemma `lem:phase-regret` (against a fixed comparator `xStar ∈ dom.X`)**: in phase `k` over
horizon `T`, with `Λ_k = Sbar_k + 2 S_min`, the expected phase regret of `TP-VR-Opt+` is bounded
by explicit logarithmic factors times `D √(d Λ_k)`. -/
theorem phase_staticRegret_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} [NeZero d] (F : Filtration ℕ mΩ)
    {v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hv_adapt : ∀ t, Measurable[F (t + 1)] (v t))
    (hv_law : ∀ t, HasLaw (v t)
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) P)
    (hv_indep : ∀ t, Indep (F t) (MeasurableSpace.comap (v t) inferInstance) P)
    (dom : BcoDomain d) {L β : ℝ} (f : ℕ → SmoothConvexLoss dom.X L β) (hβ : 0 < β)
    {m : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hm_adapt : ∀ t, Measurable[F t] (m t))
    (hm_bdd : ∀ t ω, ‖m t ω‖ ≤ L) (y0 : EuclideanSpace ℝ (Fin d))
    (T k : ℕ) {xStar : EuclideanSpace ℝ (Fin d)} (hxStar : xStar ∈ dom.X) :
    let fFn := fun t ↦ (f t).fn
    let x := tpvrPlusPlay dom L β fFn m v y0
    let Sbar_k := ∫ ω, ∑ t ∈ phaseRounds T k, ‖(f t).grad (x t ω) - m t ω‖ ^ 2 ∂P
    let Λ_k := Sbar_k + 2 * adaptiveSmin L
    let M := maxPhaseEpochs d (phaseLen k)
    ∫ ω, finsetStaticRegret fFn (fun t ↦ x t ω) xStar (phaseRounds T k) ∂P ≤
      (12 * Real.sqrt 2 * dom.D * Real.sqrt d + 2 * dom.D +
          4 * (L + L * dom.D / dom.r) / ((d : ℝ) * β)) * Real.sqrt ((8 / 7) * Λ_k) +
        4 * dom.D * Real.sqrt ((M : ℝ) * (d : ℝ) * Λ_k) +
        3 * L * dom.D * (M : ℝ) := by
  intro fFn x Sbar_k Λ_k M
  let b := min T (phaseStart (k + 1))
  have hb : b ≤ phaseStart (k + 1) := min_le_right T (phaseStart (k + 1))
  have hbH : b - phaseStart k ≤ phaseLen k := by have := phaseStart_succ k; omega
  have hIco_eq : phaseRounds T k = Finset.Ico (phaseStart k) b := phaseRounds_eq T k
  have hL : 0 ≤ L := (f 0).nonneg_L_of_nonempty dom.nonempty
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 (NeZero.pos d)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast NeZero.one_le (n := d)
  have hH1 : (1 : ℝ) ≤ phaseLen k := by exact_mod_cast phaseLen_pos k
  have hH_pos : (0 : ℝ) < phaseLen k := by linarith
  have hSmin_pos : 0 < adaptiveSmin L := adaptiveSmin_pos L
  have hf_meas : ∀ t, Measurable (f t).fn := fun t ↦ (f t).measurable_fn
  have hv_meas : ∀ t, Measurable[mΩ] (v t) := fun t ↦ meas_mono_adapt (F.le (t + 1)) (hv_adapt t)
  let step_k := tpvrPlusPhaseStep dom L β fFn m v y0 k
  let y := tpvrPlusCenter dom L β fFn m v y0
  let gHat := tpvrPlusGrad dom L β fFn m v y0
  let J : ℕ → Ω → Finset ℕ := fun e ω ↦
    phaseEpochRounds step_k (adaptiveSmin L) d (phaseStart k) 0 b e ω
  let O_trig : ℕ → Ω → Finset ℕ := fun e ω ↦
    phaseEpochTrigger step_k (adaptiveSmin L) d (phaseStart k) 0 b e ω
  let E : Ω → ℕ := phaseLastEpoch step_k (adaptiveSmin L) d (phaseStart k) 0 b
  let S_e : ℕ → ℝ := phaseBudget (adaptiveSmin L)
  let δ_e : ℕ → ℝ := fun e ↦ adaptiveDelta dom β (phaseLen k) (S_e e)
  let yStar_e : ℕ → EuclideanSpace ℝ (Fin d) := fun e ↦ (1 - δ_e e / dom.r) • xStar
  have hE_lt : ∀ ω, E ω < M := tpvrPlus_phaseLastEpoch_lt dom f hβ hm_bdd v y0 hb
  have hbiU : ∀ ω, (Finset.range M).biUnion (fun e ↦ J e ω) = Finset.Ico (phaseStart k) b :=
    fun ω ↦ biUnion_phaseEpochRounds_of_lt step_k (adaptiveSmin L) d (phaseStart k) 0 ω
      (fun _ ↦ hE_lt ω)
  have hreg_decomp : ∀ ω, finsetStaticRegret fFn (fun t ↦ x t ω) xStar (phaseRounds T k) =
      ∑ e ∈ Finset.range M, finsetStaticRegret fFn (fun t ↦ x t ω) xStar (J e ω) := fun ω ↦ by
    rw [hIco_eq]
    change ∑ t ∈ Finset.Ico (phaseStart k) b, (fFn t (x t ω) - fFn t xStar) =
      ∑ e ∈ Finset.range M, ∑ t ∈ J e ω, (fFn t (x t ω) - fFn t xStar)
    rw [← hbiU ω, Finset.sum_biUnion]
    exact (phaseEpochRounds_pairwiseDisjoint step_k (adaptiveSmin L)
      d (phaseStart k) 0 b ω).subset (Set.subset_univ _)
  obtain ⟨hstep1', hstep2'⟩ := tpvrPlusStep_adapted F dom L β hf_meas hm_adapt hv_adapt k
    (measurable_tpvrPlusPhaseInit F dom L β hf_meas hm_adapt hv_adapt y0 k)
  have hstep1 : ∀ t ≥ phaseStart k, ∀ e ≤ t - phaseStart k,
      ∀ st : Ω → EuclideanSpace ℝ (Fin d), Measurable[F t] st →
        Measurable[F (t + 1)] (fun ω ↦ (step_k t e (st ω) ω).1) := by
    dsimp only [step_k]; rw [tpvrPlusPhaseStep_def]; exact hstep1'
  have hstep2 : ∀ t ≥ phaseStart k, ∀ e ≤ t - phaseStart k,
      ∀ st : Ω → EuclideanSpace ℝ (Fin d), Measurable[F t] st →
        Measurable[F (t + 1)] (fun ω ↦ (step_k t e (st ω) ω).2) := by
    dsimp only [step_k]; rw [tpvrPlusPhaseStep_def]; exact hstep2'
  have hx_X : ∀ t ω, x t ω ∈ dom.X := fun t ω ↦ tpvrPlusPlay_mem_X dom L hβ.le fFn m v y0 t ω
  have hy_X : ∀ t ω, y t ω ∈ dom.X := fun t ω ↦ by
    have hm_sh := tpvrPlusCenter_mem_shrunkSet dom L β fFn m v y0 t ω
    exact dom.shrunkSet_subset_X
      (div_nonneg (adaptiveDelta_nonneg dom hβ.le) dom.r_pos.le)
      ((div_le_one dom.r_pos).2 (adaptiveDelta_le_r dom β _ _)) hm_sh
  have hyStar_X : ∀ e, yStar_e e ∈ dom.X := fun e ↦
    dom.shrunkSet_subset_X
      (div_nonneg (adaptiveDelta_nonneg dom hβ.le) dom.r_pos.le)
      ((div_le_one dom.r_pos).2 (adaptiveDelta_le_r dom β _ _))
      (dom.smul_mem_shrunkSet hxStar)
  have hJ_meas : ∀ e, ∀ t ∈ Finset.Ico (phaseStart k) b, MeasurableSet[mΩ] {ω | t ∈ J e ω} :=
    fun e t _ ↦ F.le t _ (measurableSet_mem_phaseEpochRounds F step_k (adaptiveSmin L)
      d (phaseStart k) 0 hstep1 hstep2 b e t)
  have hO_meas : ∀ e, ∀ t ∈ Finset.Ico (phaseStart k) b, MeasurableSet[mΩ] {ω | t ∈ O_trig e ω} :=
    fun e t _ ↦ F.le (t + 1) _ (measurableSet_mem_phaseEpochTrigger F step_k (adaptiveSmin L)
      d (phaseStart k) 0 hstep1 hstep2 b e t)
  have hreg_e_int : ∀ e, Integrable
      (fun ω ↦ finsetStaticRegret fFn (fun t ↦ x t ω) xStar (J e ω)) P := fun e ↦
    integrable_sum_epoch_indicator (phaseStart k) b
      (fun ω ↦ phaseEpochRounds_subset_Ico _ _ _ _ _ b e ω) (hJ_meas e)
      (fun t _ ↦ ((f t).measurable_fn.comp (meas_mono_adapt (F.le (t + 1))
        (measurable_tpvrPlusPlay F dom L β hf_meas hm_adapt hv_adapt y0 t))).sub_const _)
      (B := L * dom.D) (fun t _ ω ↦ ((f t).abs_sub_le_of_mem hL (hx_X t ω) hxStar).trans
        (mul_le_mul_of_nonneg_left (dom.norm_sub_le_D (hx_X t ω) hxStar) hL))
  have hbias_e_int : ∀ e, Integrable
      (fun ω ↦ ∑ t ∈ J e ω, ⟪(f t).grad (y t ω) - gHat t ω, y t ω - yStar_e e⟫_ℝ) P := fun e ↦
    integrable_sum_epoch_indicator (phaseStart k) b
      (fun ω ↦ phaseEpochRounds_subset_Ico _ _ _ _ _ b e ω) (hJ_meas e)
      (fun t _ ↦ by
        let _ : MeasurableSpace Ω := mΩ
        have hy0 := meas_mono_adapt (F.le t)
          (measurable_tpvrPlusCenter F dom L β hf_meas hm_adapt hv_adapt y0 t)
        have hg0 := meas_mono_adapt (F.le (t + 1))
          (measurable_tpvrPlusGrad F dom L β hf_meas hm_adapt hv_adapt y0 t)
        exact measurable_inner_of (((f t).measurable_grad.comp hy0).sub hg0)
          (hy0.sub_const (yStar_e e)))
      (B := (2 * L + 2 * (d : ℝ) * L) * dom.D) (fun t _ ω ↦ by
        have hsplit : (f t).grad (y t ω) - gHat t ω =
            ((f t).grad (y t ω) - m t ω) - (gHat t ω - m t ω) := by abel
        have hnorm : ‖(f t).grad (y t ω) - gHat t ω‖ ≤ 2 * L + 2 * (d : ℝ) * L := by
          rw [hsplit]
          have h1 : ‖(f t).grad (y t ω) - m t ω‖ ≤ 2 * L :=
            (norm_sub_le _ _).trans (by linarith [(f t).grad_norm_le _ (hy_X t ω), hm_bdd t ω])
          have h2 := norm_tpvrPlusGrad_sub_le dom f hβ hm_bdd v y0 t ω
          exact (norm_sub_le _ _).trans (add_le_add h1 h2)
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul hnorm (dom.norm_sub_le_D (hy_X t ω) (hyStar_X e)) (norm_nonneg _)
            (by positivity)))
  have hcardJ_int : ∀ e, Integrable (fun ω ↦ ((J e ω).card : ℝ)) P := fun e ↦ by
    have heq : (fun ω ↦ ((J e ω).card : ℝ)) = fun ω ↦ ∑ _ ∈ J e ω, (1 : ℝ) := by ext1 ω; simp
    rw [heq]
    exact integrable_sum_epoch_indicator (phaseStart k) b
      (fun ω ↦ phaseEpochRounds_subset_Ico _ _ _ _ _ b e ω) (hJ_meas e)
      (fun _ _ ↦ measurable_const) (B := 1) (fun _ _ _ ↦ by norm_num)
  have hE_meas : Measurable[mΩ] E := by
    have heq : E = phaseRunEpoch step_k (adaptiveSmin L) d (phaseStart k) 0 (b - 1) := by
      ext1 ω; exact phaseLastEpoch_eq _ _ _ _ _ b ω
    rw [heq]
    exact meas_mono_adapt (F.le (b - 1))
      (measurable_tpvrPlusPhaseEpoch F dom L β hf_meas hm_adapt hv_adapt y0 k (b - 1))
  have hbud_int : Integrable (fun ω ↦ S_e (E ω)) P :=
    Integrable.of_bound ((measurable_of_countable S_e).comp hE_meas).aestronglyMeasurable
      (S_e M) (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (phaseBudget_nonneg hSmin_pos.le _)]
        exact phaseBudget_mono hSmin_pos.le (hE_lt ω).le)
  have hsqbud_int : Integrable (fun ω ↦ Real.sqrt (S_e (E ω))) P :=
    Integrable.of_bound
      ((Real.continuous_sqrt.measurable.comp
        ((measurable_of_countable S_e).comp hE_meas))).aestronglyMeasurable
      (Real.sqrt (S_e M)) (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact Real.sqrt_le_sqrt (phaseBudget_mono hSmin_pos.le (hE_lt ω).le))
  have hobs_meas : Measurable[mΩ]
      (phaseObsResidual step_k (adaptiveSmin L) d (phaseStart k) 0 b) :=
    meas_mono_adapt (F.le b)
      (measurable_phaseObsResidual F step_k (adaptiveSmin L) d (phaseStart k) 0 hstep1 hstep2 b)
  have hobs_nn : ∀ ω, 0 ≤ phaseObsResidual step_k (adaptiveSmin L) d (phaseStart k) 0 b ω :=
    fun ω ↦ by
      rw [phaseObsResidual_eq]
      refine Finset.sum_nonneg fun t ht ↦ ?_
      have hIco : t ∈ Finset.Ico (phaseStart k) (phaseStart (k + 1)) :=
        Finset.mem_Ico.2 ⟨(Finset.mem_Ico.1 ht).1, (Finset.mem_Ico.1 ht).2.trans_le hb⟩
      rw [tpvrPlusStepRes_eq_of_mem dom L β fFn m v y0 hIco ω]; positivity
  have hobs_int : Integrable
      (phaseObsResidual step_k (adaptiveSmin L) d (phaseStart k) 0 b) P := by
    refine Integrable.of_bound hobs_meas.aestronglyMeasurable
      ((b - phaseStart k : ℕ) * (4 * (d : ℝ) ^ 2 * L ^ 2)) (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hobs_nn ω), phaseObsResidual_eq]
    calc ∑ t ∈ Finset.Ico (phaseStart k) b,
            phaseStepRes step_k (adaptiveSmin L) d (phaseStart k) 0 t ω
        ≤ ∑ _ ∈ Finset.Ico (phaseStart k) b, (4 * (d : ℝ) ^ 2 * L ^ 2) :=
          Finset.sum_le_sum fun t ht ↦ by
            have hIco : t ∈ Finset.Ico (phaseStart k) (phaseStart (k + 1)) :=
              Finset.mem_Ico.2 ⟨(Finset.mem_Ico.1 ht).1, (Finset.mem_Ico.1 ht).2.trans_le hb⟩
            rw [tpvrPlusStepRes_eq_of_mem dom L β fFn m v y0 hIco ω]
            exact (pow_le_pow_left₀ (norm_nonneg _)
              (norm_tpvrPlusGrad_sub_le dom f hβ hm_bdd v y0 t ω) 2).trans_eq (by ring)
      _ = (b - phaseStart k : ℕ) * (4 * (d : ℝ) ^ 2 * L ^ 2) := by simp
  have hsqobs_int : Integrable (fun ω ↦ Real.sqrt
      ((M : ℝ) * phaseObsResidual step_k (adaptiveSmin L) d (phaseStart k) 0 b ω)) P := by
    refine Integrable.mono'
      ((((hobs_int.const_mul (M : ℝ)).div_const 2)).add (integrable_const (1 / 2)))
      ((Real.continuous_sqrt.measurable.comp
        (measurable_const.mul hobs_meas))).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hnn : 0 ≤ (M : ℝ) * phaseObsResidual step_k (adaptiveSmin L) d (phaseStart k) 0 b ω :=
      mul_nonneg (Nat.cast_nonneg M) (hobs_nn ω)
    have hsq : 0 ≤ (Real.sqrt ((M : ℝ) *
        phaseObsResidual step_k (adaptiveSmin L) d (phaseStart k) 0 b ω) - 1) ^ 2 := sq_nonneg _
    rw [sub_sq, Real.sq_sqrt hnn] at hsq
    linarith
  let cA : ℝ := 3 * Real.sqrt 2 * dom.D * Real.sqrt d +
    (L + L * dom.D / dom.r) / ((d : ℝ) * β)
  have hcA_nn : 0 ≤ cA := by dsimp only [cA]; positivity [dom.D_nonneg, dom.r_pos]
  have hpw_phase : ∀ ω, finsetStaticRegret fFn (fun t ↦ x t ω) xStar (phaseRounds T k) ≤
      (4 * cA * Real.sqrt (S_e (E ω)) +
        ∑ e ∈ Finset.range M, ∑ t ∈ J e ω,
          ⟪(f t).grad (y t ω) - gHat t ω, y t ω - yStar_e e⟫_ℝ) +
      dom.D * Real.sqrt
        ((M : ℝ) * phaseObsResidual step_k (adaptiveSmin L) d (phaseStart k) 0 b ω) +
      3 * L * dom.D * (M : ℝ) := fun ω ↦ by
    rw [hreg_decomp ω]
    have hsum_ep := Finset.sum_le_sum fun e (_ : e ∈ Finset.range M) ↦
      pathwise_epoch_regret_le dom f hβ hm_bdd v y0 hb hxStar ω (e := e)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_ep
    have hdet_le : ∑ e ∈ Finset.range M,
        (if (J e ω).Nonempty then
          3 * Real.sqrt 2 * dom.D * Real.sqrt ((d : ℝ) * S_e e) +
            (L + L * dom.D / dom.r) * Real.sqrt (S_e e) / ((d : ℝ) * β)
        else 0) ≤ 4 * cA * Real.sqrt (S_e (E ω)) := by
      have hterm_eq : ∀ e, 3 * Real.sqrt 2 * dom.D * Real.sqrt ((d : ℝ) * S_e e) +
          (L + L * dom.D / dom.r) * Real.sqrt (S_e e) / ((d : ℝ) * β) =
          cA * Real.sqrt (S_e e) := fun e ↦ by
        rw [Real.sqrt_mul (Nat.cast_nonneg d)]; dsimp only [cA]; ring
      simp_rw [hterm_eq]
      have hsub_E : Finset.range (E ω + 1) ⊆ Finset.range M :=
        Finset.range_mono (Nat.succ_le_of_lt (hE_lt ω))
      have hle_ind : ∑ e ∈ Finset.range M,
          (if (J e ω).Nonempty then cA * Real.sqrt (S_e e) else 0) ≤
          ∑ e ∈ Finset.range M,
            (if e ∈ Finset.range (E ω + 1) then cA * Real.sqrt (S_e e) else 0) := by
        refine Finset.sum_le_sum fun e _ ↦ ?_
        by_cases hne : (J e ω).Nonempty
        · have he_le : e ≤ E ω := by
            by_contra hgt
            exact hne.ne_empty (phaseEpochRounds_eq_empty_of_gt step_k (adaptiveSmin L)
              d (phaseStart k) 0 ω (Nat.lt_of_not_ge hgt))
          have hmem : e ∈ Finset.range (E ω + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le he_le)
          simp [hne, hmem]
        · simp only [hne, ↓reduceIte]
          split_ifs <;> positivity
      have hfilt : ∑ e ∈ Finset.range M,
          (if e ∈ Finset.range (E ω + 1) then cA * Real.sqrt (S_e e) else 0) =
          cA * ∑ e ∈ Finset.range (E ω + 1), Real.sqrt (S_e e) := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.2 hsub_E, ← Finset.mul_sum]
      calc ∑ e ∈ Finset.range M, (if (J e ω).Nonempty then cA * Real.sqrt (S_e e) else 0)
          ≤ cA * ∑ e ∈ Finset.range (E ω + 1), Real.sqrt (S_e e) := hle_ind.trans_eq hfilt
        _ ≤ cA * (4 * Real.sqrt (S_e (E ω))) :=
            mul_le_mul_of_nonneg_left (sum_sqrt_phaseBudget_le hSmin_pos.le (E ω)) hcA_nn
        _ = 4 * cA * Real.sqrt (S_e (E ω)) := by ring
    have htrig_cs : ∑ e ∈ Finset.range M, ∑ t ∈ O_trig e ω, ‖gHat t ω - m t ω‖ ≤
        Real.sqrt ((M : ℝ) * phaseObsResidual step_k (adaptiveSmin L) d (phaseStart k) 0 b ω) :=
      sum_trigger_norm_le_sqrt step_k (adaptiveSmin L) (phaseStart k) 0 b M ω gHat m
        (fun t ht ↦ by
          have hIco : t ∈ Finset.Ico (phaseStart k) (phaseStart (k + 1)) :=
            Finset.mem_Ico.2 ⟨(Finset.mem_Ico.1 ht).1, (Finset.mem_Ico.1 ht).2.trans_le hb⟩
          rw [tpvrPlusStepRes_eq_of_mem dom L β fFn m v y0 hIco ω]; positivity)
        (fun t ht ↦ by
          have hIco : t ∈ Finset.Ico (phaseStart k) (phaseStart (k + 1)) :=
            Finset.mem_Ico.2 ⟨(Finset.mem_Ico.1 ht).1, (Finset.mem_Ico.1 ht).2.trans_le hb⟩
          rw [tpvrPlusStepRes_eq_of_mem dom L β fFn m v y0 hIco ω])
    have htrig_card : ∑ e ∈ Finset.range M, ((O_trig e ω).card : ℝ) ≤ (M : ℝ) := by
      calc ∑ e ∈ Finset.range M, ((O_trig e ω).card : ℝ)
          ≤ ∑ _ ∈ Finset.range M, (1 : ℝ) := Finset.sum_le_sum fun e _ ↦ by
            have hc : (O_trig e ω).card ≤ 1 :=
              phaseEpochTrigger_card_le step_k (adaptiveSmin L) d (phaseStart k)
                (0 : EuclideanSpace ℝ (Fin d)) b e ω
            exact_mod_cast hc
        _ = (M : ℝ) := by simp
    have hD_nn := dom.D_nonneg
    have hm1 := mul_le_mul_of_nonneg_left htrig_cs hD_nn
    have hm2 := mul_le_mul_of_nonneg_left htrig_card (by positivity : 0 ≤ 3 * L * dom.D)
    linarith
  have hreg_phase_int : Integrable
      (fun ω ↦ finsetStaticRegret fFn (fun t ↦ x t ω) xStar (phaseRounds T k)) P := by
    have heq : (fun ω ↦ finsetStaticRegret fFn (fun t ↦ x t ω) xStar (phaseRounds T k)) =
        fun ω ↦ ∑ e ∈ Finset.range M, finsetStaticRegret fFn (fun t ↦ x t ω) xStar (J e ω) :=
      funext hreg_decomp
    rw [heq]; exact integrable_finsetSum _ fun e _ ↦ hreg_e_int e
  let g1 : Ω → ℝ := fun ω ↦ 4 * cA * Real.sqrt (S_e (E ω)) +
    ∑ e ∈ Finset.range M, ∑ t ∈ J e ω, ⟪(f t).grad (y t ω) - gHat t ω, y t ω - yStar_e e⟫_ℝ
  let g2 : Ω → ℝ := fun ω ↦ dom.D *
    Real.sqrt ((M : ℝ) * phaseObsResidual step_k (adaptiveSmin L) d (phaseStart k) 0 b ω)
  let g3 : Ω → ℝ := fun _ ↦ 3 * L * dom.D * (M : ℝ)
  have hg1_int : Integrable g1 P :=
    (hsqbud_int.const_mul (4 * cA)).add
      (integrable_finsetSum (Finset.range M) fun e _ ↦ hbias_e_int e)
  have hg2_int : Integrable g2 P := hsqobs_int.const_mul dom.D
  have hg3_int : Integrable g3 P := integrable_const _
  have hg12_int : Integrable (fun ω ↦ g1 ω + g2 ω) P := hg1_int.add hg2_int
  have hint_phase : ∫ ω, finsetStaticRegret fFn (fun t ↦ x t ω) xStar (phaseRounds T k) ∂P ≤
      ∫ ω, ((g1 ω + g2 ω) + g3 ω) ∂P :=
    integral_mono hreg_phase_int (hg12_int.add hg3_int) hpw_phase
  rw [integral_add hg12_int hg3_int, integral_add hg1_int hg2_int] at hint_phase
  dsimp only [g1, g2, g3] at hint_phase
  have hg1a_int : Integrable (fun ω ↦ 4 * cA * Real.sqrt (S_e (E ω))) P :=
    hsqbud_int.const_mul (4 * cA)
  have hg1b_int : Integrable (fun ω ↦ ∑ e ∈ Finset.range M,
      ∑ t ∈ J e ω, ⟪(f t).grad (y t ω) - gHat t ω, y t ω - yStar_e e⟫_ℝ) P :=
    integrable_finsetSum (Finset.range M) fun e _ ↦ hbias_e_int e
  rw [integral_add hg1a_int hg1b_int,
    integral_const_mul, integral_finsetSum _ fun e _ ↦ hbias_e_int e,
    integral_const_mul, integral_const, smul_eq_mul, probReal_univ, one_mul] at hint_phase
  have hbias_sum_le : ∑ e ∈ Finset.range M,
      ∫ ω, (∑ t ∈ J e ω, ⟪(f t).grad (y t ω) - gHat t ω, y t ω - yStar_e e⟫_ℝ) ∂P ≤
      2 * dom.D * ∫ ω, Real.sqrt (S_e (E ω)) ∂P := by
    have hper_e : ∀ e ∈ Finset.range M,
        ∫ ω, (∑ t ∈ J e ω, ⟪(f t).grad (y t ω) - gHat t ω, y t ω - yStar_e e⟫_ℝ) ∂P ≤
        ∫ ω, (dom.D * (d : ℝ) * β * δ_e e / 2) * ((J e ω).card : ℝ) ∂P := by
      intro e _
      have heq_g : ∫ ω, (∑ t ∈ J e ω, ⟪(f t).grad (y t ω) - gHat t ω, y t ω - yStar_e e⟫_ℝ) ∂P =
          ∫ ω, (∑ t ∈ J e ω, ⟪(f t).grad (y t ω) -
            tpvrGradEst d (f t).fn (y t ω) (m t ω) (v t ω : EuclideanSpace ℝ (Fin d)) (δ_e e),
            y t ω - yStar_e e⟫_ℝ) ∂P := by
        refine integral_congr_ae (Eventually.of_forall fun ω ↦ Finset.sum_congr rfl fun t ht ↦ ?_)
        have h1 := (mem_phaseEpochRounds _ _ _ _ _ _ _ _ _).1 ht
        have hIco : t ∈ Finset.Ico (phaseStart k) (phaseStart (k + 1)) :=
          Finset.mem_Ico.2 ⟨h1.1, h1.2.1.trans_le hb⟩
        have hge : gHat t ω = tpvrGradEst d (f t).fn (y t ω) (m t ω)
            (v t ω : EuclideanSpace ℝ (Fin d)) (δ_e e) := by
          dsimp only [gHat, y]
          rw [tpvrPlusGrad_def]
          dsimp only
          rw [phaseOfRound_eq_of_mem_Ico hIco,
            tpvrPlusEpoch_eq_of_mem _ _ _ _ _ _ _ hIco ω, h1.2.2]
        rw [hge]
      rw [heq_g, integral_const_mul]
      exact expected_epochRounds_bias_le F hv_meas hv_law hv_indep dom f hβ.le step_k
        (adaptiveSmin L) (phaseStart k) 0 b e
        (fun t _ ↦ measurable_tpvrPlusPhaseEpoch F dom L β hf_meas hm_adapt hv_adapt y0 k t)
        (adaptiveDelta_pos dom hβ (phaseLen_pos k) (phaseBudget_pos hSmin_pos e))
        (adaptiveDelta_le_r dom β (phaseLen k) (S_e e)) y m
        (fun t _ ↦ measurable_tpvrPlusCenter F dom L β hf_meas hm_adapt hv_adapt y0 t)
        (fun t _ ω ht ↦ by
          have h1 := (mem_phaseEpochRounds _ _ _ _ _ _ _ _ _).1 ht
          have hIco : t ∈ Finset.Ico (phaseStart k) (phaseStart (k + 1)) :=
            Finset.mem_Ico.2 ⟨h1.1, h1.2.1.trans_le hb⟩
          have hm_sh := tpvrPlusCenter_mem_shrunkSet dom L β fFn m v y0 t ω
          dsimp only at hm_sh
          rwa [phaseOfRound_eq_of_mem_Ico hIco, tpvrPlusEpoch_eq_of_mem _ _ _ _ _ _ _ hIco ω,
            h1.2.2] at hm_sh)
        (fun t _ ↦ hm_adapt t) (fun t _ ω ↦ hm_bdd t ω)
        (fun _ ↦ yStar_e e) (fun _ _ ↦ hyStar_X e)
    calc ∑ e ∈ Finset.range M,
            ∫ ω, (∑ t ∈ J e ω, ⟪(f t).grad (y t ω) - gHat t ω, y t ω - yStar_e e⟫_ℝ) ∂P
        ≤ ∑ e ∈ Finset.range M,
            ∫ ω, (dom.D * (d : ℝ) * β * δ_e e / 2) * ((J e ω).card : ℝ) ∂P :=
          Finset.sum_le_sum hper_e
      _ = ∫ ω, ∑ e ∈ Finset.range M,
            (dom.D * (d : ℝ) * β * δ_e e / 2) * ((J e ω).card : ℝ) ∂P :=
          (integral_finsetSum _ fun e _ ↦ (hcardJ_int e).const_mul _).symm
      _ ≤ ∫ ω, 2 * dom.D * Real.sqrt (S_e (E ω)) ∂P := by
          refine integral_mono
            (integrable_finsetSum _ fun e _ ↦ (hcardJ_int e).const_mul _)
            (hsqbud_int.const_mul (2 * dom.D)) fun ω ↦ ?_
          have hsub_E : Finset.range (E ω + 1) ⊆ Finset.range M :=
            Finset.range_mono (Nat.succ_le_of_lt (hE_lt ω))
          have hterm_le : ∀ e ∈ Finset.range M,
              (dom.D * (d : ℝ) * β * δ_e e / 2) * ((J e ω).card : ℝ) ≤
                if e ∈ Finset.range (E ω + 1) then (dom.D / 2) * Real.sqrt (S_e e) else 0 := by
            intro e _
            by_cases he : e ∈ Finset.range (E ω + 1)
            · simp only [he, ↓reduceIte]
              have hc : ((J e ω).card : ℝ) ≤ (phaseLen k : ℝ) := by
                have hc1 : (J e ω).card ≤ b - phaseStart k :=
                  (Finset.card_le_card (phaseEpochRounds_subset_Ico _ _ _ _ _ b e ω)).trans_eq
                    (Nat.card_Ico _ _)
                exact_mod_cast hc1.trans hbH
              have hδH : δ_e e * ((J e ω).card : ℝ) ≤ Real.sqrt (S_e e) / ((d : ℝ) * β) := by
                calc δ_e e * ((J e ω).card : ℝ)
                    ≤ δ_e e * (phaseLen k : ℝ) :=
                      mul_le_mul_of_nonneg_left hc (adaptiveDelta_nonneg dom hβ.le)
                  _ ≤ (Real.sqrt (S_e e) / ((d : ℝ) * β * (phaseLen k : ℝ))) * (phaseLen k : ℝ) :=
                      mul_le_mul_of_nonneg_right (adaptiveDelta_le_sqrt_div dom β (phaseLen k) _)
                        hH_pos.le
                  _ = Real.sqrt (S_e e) / ((d : ℝ) * β) := by
                      field_simp [hd_pos.ne', hβ.ne', hH_pos.ne']
              calc (dom.D * (d : ℝ) * β * δ_e e / 2) * ((J e ω).card : ℝ)
                  = (dom.D * (d : ℝ) * β / 2) * (δ_e e * ((J e ω).card : ℝ)) := by ring
                _ ≤ (dom.D * (d : ℝ) * β / 2) * (Real.sqrt (S_e e) / ((d : ℝ) * β)) :=
                    mul_le_mul_of_nonneg_left hδH (by positivity [dom.D_nonneg])
                _ = (dom.D / 2) * Real.sqrt (S_e e) := by field_simp [hd_pos.ne', hβ.ne']
            · have he_gt : E ω < e := by rw [Finset.mem_range] at he; omega
              have hemp := phaseEpochRounds_eq_empty_of_gt step_k (adaptiveSmin L)
                d (phaseStart k) 0 ω he_gt
              dsimp only [J]
              rw [hemp]
              simp [he]
          calc ∑ e ∈ Finset.range M, (dom.D * (d : ℝ) * β * δ_e e / 2) * ((J e ω).card : ℝ)
              ≤ ∑ e ∈ Finset.range M,
                  (if e ∈ Finset.range (E ω + 1) then (dom.D / 2) * Real.sqrt (S_e e) else 0) :=
                Finset.sum_le_sum hterm_le
            _ = (dom.D / 2) * ∑ e ∈ Finset.range (E ω + 1), Real.sqrt (S_e e) := by
                rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
                  Finset.inter_eq_right.2 hsub_E, ← Finset.mul_sum]
            _ ≤ (dom.D / 2) * (4 * Real.sqrt (S_e (E ω))) :=
                mul_le_mul_of_nonneg_left (sum_sqrt_phaseBudget_le hSmin_pos.le (E ω))
                  (by positivity [dom.D_nonneg])
            _ = 2 * dom.D * Real.sqrt (S_e (E ω)) := by ring
      _ = 2 * dom.D * ∫ ω, Real.sqrt (S_e (E ω)) ∂P := integral_const_mul _ _
  have hSbar_eq : Sbar_k = ∫ ω, ∑ t ∈ Finset.Ico (phaseStart k) b,
      ‖(f t).grad (y t ω + adaptiveDelta dom β (phaseLen k)
        (phaseBudget (adaptiveSmin L)
          (phaseRunEpoch step_k (adaptiveSmin L) d (phaseStart k) 0 t ω)) •
        (v t ω : EuclideanSpace ℝ (Fin d))) - m t ω‖ ^ 2 ∂P := by
    dsimp only [Sbar_k]
    rw [hIco_eq]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ Finset.sum_congr rfl fun t ht ↦ ?_)
    have hIco : t ∈ Finset.Ico (phaseStart k) (phaseStart (k + 1)) :=
      Finset.mem_Ico.2 ⟨(Finset.mem_Ico.1 ht).1, (Finset.mem_Ico.1 ht).2.trans_le hb⟩
    have hx_eq : x t ω = y t ω + adaptiveDelta dom β (phaseLen k)
        (phaseBudget (adaptiveSmin L)
          (phaseRunEpoch step_k (adaptiveSmin L) d (phaseStart k) 0 t ω)) •
        (v t ω : EuclideanSpace ℝ (Fin d)) := by
      dsimp only [x, y]
      rw [tpvrPlusPlay_def]
      dsimp only
      rw [phaseOfRound_eq_of_mem_Ico hIco, tpvrPlusEpoch_eq_of_mem _ _ _ _ _ _ _ hIco ω]
    rw [hx_eq]
  have hy_mem_lyap : ∀ t ∈ Finset.Ico (phaseStart k) b, ∀ ω,
      y t ω ∈ dom.shrunkSet (adaptiveDelta dom β (phaseLen k)
        (phaseBudget (adaptiveSmin L)
          (phaseRunEpoch step_k (adaptiveSmin L) d (phaseStart k) 0 t ω)) / dom.r) := by
    intro t ht ω
    have hIco : t ∈ Finset.Ico (phaseStart k) (phaseStart (k + 1)) :=
      Finset.mem_Ico.2 ⟨(Finset.mem_Ico.1 ht).1, (Finset.mem_Ico.1 ht).2.trans_le hb⟩
    have hm_sh := tpvrPlusCenter_mem_shrunkSet dom L β fFn m v y0 t ω
    dsimp only at hm_sh
    rwa [phaseOfRound_eq_of_mem_Ico hIco, tpvrPlusEpoch_eq_of_mem _ _ _ _ _ _ _ hIco ω] at hm_sh
  have hstepRes_lyap : ∀ t ∈ Finset.Ico (phaseStart k) b, ∀ ω,
      phaseStepRes step_k (adaptiveSmin L) d (phaseStart k) 0 t ω =
        ‖tpvrGradEst d (f t).fn (y t ω) (m t ω) (v t ω : EuclideanSpace ℝ (Fin d))
          (adaptiveDelta dom β (phaseLen k) (phaseBudget (adaptiveSmin L)
            (phaseRunEpoch step_k (adaptiveSmin L) d (phaseStart k) 0 t ω))) - m t ω‖ ^ 2 := by
    intro t ht ω
    have hIco : t ∈ Finset.Ico (phaseStart k) (phaseStart (k + 1)) :=
      Finset.mem_Ico.2 ⟨(Finset.mem_Ico.1 ht).1, (Finset.mem_Ico.1 ht).2.trans_le hb⟩
    rw [tpvrPlusStepRes_eq_of_mem dom L β fFn m v y0 hIco ω]
    dsimp only [y]
    rw [tpvrPlusGrad_def]
    dsimp only
    rw [phaseOfRound_eq_of_mem_Ico hIco, tpvrPlusEpoch_eq_of_mem _ _ _ _ _ _ _ hIco ω]
  have hbud_lyap := expected_finalBudget_le_const F hv_meas hv_law hv_indep dom f hβ
    (phaseLen_pos k) hbH step_k hSmin_pos 0
    (fun t _ ↦ measurable_tpvrPlusPhaseEpoch F dom L β hf_meas hm_adapt hv_adapt y0 k t)
    y m (fun t _ ↦ measurable_tpvrPlusCenter F dom L β hf_meas hm_adapt hv_adapt y0 t)
    hy_mem_lyap (fun t _ ↦ hm_adapt t) (fun t _ ω ↦ hm_bdd t ω) hstepRes_lyap
  have hobs_lyap := expected_phaseObsResidual_le_const F hv_meas hv_law hv_indep dom f hβ
    (phaseLen_pos k) hbH step_k hSmin_pos 0
    (fun t _ ↦ measurable_tpvrPlusPhaseEpoch F dom L β hf_meas hm_adapt hv_adapt y0 k t)
    y m (fun t _ ↦ measurable_tpvrPlusCenter F dom L β hf_meas hm_adapt hv_adapt y0 t)
    hy_mem_lyap (fun t _ ↦ hm_adapt t) (fun t _ ω ↦ hm_bdd t ω) hstepRes_lyap
  dsimp only at hbud_lyap hobs_lyap
  rw [← hSbar_eq] at hbud_lyap hobs_lyap
  have hSbar_nn : 0 ≤ Sbar_k := integral_nonneg fun ω ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hbud_Λ : ∫ ω, S_e (E ω) ∂P ≤ (8 / 7) * Λ_k := by
    dsimp only [S_e, E, Λ_k]; linarith
  have hobs_Λ : ∫ ω, phaseObsResidual step_k (adaptiveSmin L) d (phaseStart k) 0 b ω ∂P ≤
      16 * (d : ℝ) * Λ_k := by
    have h1 : adaptiveSmin L / (phaseLen k : ℝ) ≤ (d : ℝ) * adaptiveSmin L := by
      have hd_s : adaptiveSmin L / (phaseLen k : ℝ) ≤ adaptiveSmin L :=
        div_le_self hSmin_pos.le hH1
      exact hd_s.trans (le_mul_of_one_le_left hSmin_pos.le hd1)
    dsimp only [Λ_k]; nlinarith
  have hjensen_bud : ∫ ω, Real.sqrt (S_e (E ω)) ∂P ≤ Real.sqrt ((8 / 7) * Λ_k) :=
    (integral_sqrt_le_sqrt_integral (fun ω ↦ phaseBudget_nonneg hSmin_pos.le (E ω)) hbud_int).trans
      (Real.sqrt_le_sqrt hbud_Λ)
  have hjensen_obs : ∫ ω, Real.sqrt
      ((M : ℝ) * phaseObsResidual step_k (adaptiveSmin L) d (phaseStart k) 0 b ω) ∂P ≤
      4 * Real.sqrt ((M : ℝ) * (d : ℝ) * Λ_k) := by
    have hj := integral_sqrt_le_sqrt_integral
      (fun ω ↦ mul_nonneg (Nat.cast_nonneg M) (hobs_nn ω)) (hobs_int.const_mul (M : ℝ))
    rw [integral_const_mul] at hj
    have hmul : (M : ℝ) * ∫ ω, phaseObsResidual step_k (adaptiveSmin L)
        d (phaseStart k) 0 b ω ∂P ≤ (4 : ℝ) ^ 2 * ((M : ℝ) * (d : ℝ) * Λ_k) := by
      calc (M : ℝ) * ∫ ω, phaseObsResidual step_k (adaptiveSmin L) d (phaseStart k) 0 b ω ∂P
          ≤ (M : ℝ) * (16 * (d : ℝ) * Λ_k) :=
            mul_le_mul_of_nonneg_left hobs_Λ (Nat.cast_nonneg M)
        _ = (4 : ℝ) ^ 2 * ((M : ℝ) * (d : ℝ) * Λ_k) := by ring
    exact hj.trans ((Real.sqrt_le_sqrt hmul).trans_eq
      (by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]))
  have hcomb1 : (4 * cA + 2 * dom.D) * ∫ ω, Real.sqrt (S_e (E ω)) ∂P ≤
      (12 * Real.sqrt 2 * dom.D * Real.sqrt d + 2 * dom.D +
        4 * (L + L * dom.D / dom.r) / ((d : ℝ) * β)) * Real.sqrt ((8 / 7) * Λ_k) := by
    have heq_c : 4 * cA + 2 * dom.D = 12 * Real.sqrt 2 * dom.D * Real.sqrt d + 2 * dom.D +
        4 * (L + L * dom.D / dom.r) / ((d : ℝ) * β) := by dsimp only [cA]; ring
    rw [← heq_c]
    exact mul_le_mul_of_nonneg_left hjensen_bud (by positivity [dom.D_nonneg])
  have hcomb2 : dom.D * ∫ ω, Real.sqrt
      ((M : ℝ) * phaseObsResidual step_k (adaptiveSmin L) d (phaseStart k) 0 b ω) ∂P ≤
      4 * dom.D * Real.sqrt ((M : ℝ) * (d : ℝ) * Λ_k) :=
    (mul_le_mul_of_nonneg_left hjensen_obs dom.D_nonneg).trans_eq (by ring)
  linarith

/-- **Lemma `lem:phase-regret` (minimax phase regret form)**: expected worst-case static regret
over `u ∈ dom.X` in phase `k` is bounded by explicit logarithmic factors times `D √(d Λ_k)`. -/
theorem phase_regret_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} [NeZero d] (F : Filtration ℕ mΩ)
    {v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hv_adapt : ∀ t, Measurable[F (t + 1)] (v t))
    (hv_law : ∀ t, HasLaw (v t)
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) P)
    (hv_indep : ∀ t, Indep (F t) (MeasurableSpace.comap (v t) inferInstance) P)
    (dom : BcoDomain d) {L β : ℝ} (f : ℕ → SmoothConvexLoss dom.X L β) (hβ : 0 < β)
    {m : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hm_adapt : ∀ t, Measurable[F t] (m t))
    (hm_bdd : ∀ t ω, ‖m t ω‖ ≤ L) (y0 : EuclideanSpace ℝ (Fin d)) (T k : ℕ) :
    let fFn := fun t ↦ (f t).fn
    let x := tpvrPlusPlay dom L β fFn m v y0
    let Sbar_k := ∫ ω, ∑ t ∈ phaseRounds T k, ‖(f t).grad (x t ω) - m t ω‖ ^ 2 ∂P
    let Λ_k := Sbar_k + 2 * adaptiveSmin L
    let M := maxPhaseEpochs d (phaseLen k)
    ∫ ω, sSup ((fun u ↦ finsetStaticRegret fFn (fun t ↦ x t ω) u (phaseRounds T k)) '' dom.X) ∂P ≤
      (12 * Real.sqrt 2 * dom.D * Real.sqrt d + 2 * dom.D +
          4 * (L + L * dom.D / dom.r) / ((d : ℝ) * β)) * Real.sqrt ((8 / 7) * Λ_k) +
        4 * dom.D * Real.sqrt ((M : ℝ) * (d : ℝ) * Λ_k) +
        3 * L * dom.D * (M : ℝ) := by
  intro fFn x Sbar_k Λ_k M
  let Fsum : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦ ∑ t ∈ phaseRounds T k, (f t).fn u
  have hFcont : Continuous Fsum := by
    have := fun t ↦ (f t).continuous_fn
    fun_prop
  obtain ⟨xStar, hxStar, hmin⟩ := dom.isCompact.exists_isMinOn dom.nonempty hFcont.continuousOn
  have hle : ∀ ω u, u ∈ dom.X →
      finsetStaticRegret fFn (fun t ↦ x t ω) u (phaseRounds T k) ≤
        finsetStaticRegret fFn (fun t ↦ x t ω) xStar (phaseRounds T k) := fun ω u hu ↦ by
    change ∑ t ∈ phaseRounds T k, ((f t).fn (x t ω) - (f t).fn u) ≤
      ∑ t ∈ phaseRounds T k, ((f t).fn (x t ω) - (f t).fn xStar)
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    exact sub_le_sub_left (hmin hu) _
  have heq : ∀ ω,
      sSup ((fun u ↦ finsetStaticRegret fFn (fun t ↦ x t ω) u (phaseRounds T k)) '' dom.X) =
        finsetStaticRegret fFn (fun t ↦ x t ω) xStar (phaseRounds T k) := fun ω ↦
    le_antisymm
      (csSup_le ⟨_, xStar, hxStar, rfl⟩ fun _ ⟨u, hu, he⟩ ↦ he ▸ hle ω u hu)
      (le_csSup ⟨finsetStaticRegret fFn (fun t ↦ x t ω) xStar (phaseRounds T k),
        fun _ ⟨u, hu, he⟩ ↦ he ▸ hle ω u hu⟩ ⟨xStar, hxStar, rfl⟩)
  simp_rw [heq]
  exact phase_staticRegret_le F hv_adapt hv_law hv_indep dom f hβ hm_adapt hm_bdd y0 T k hxStar

end PhaseRegret

/-! ### Theorem `thm:tp-vr-adaptive` (`twopoint_vr.tex:298–305`, `app_two_point.tex:1207–1250`) -/

section AdaptiveRegret

/-- **Theorem `thm:tp-vr-adaptive` (fixed-comparator phase-count form)**: over any unknown horizon
`T : ℕ` (`K = numPhases T`, `E_T = maxPhaseEpochs d T`), `TP-VR-Opt+` achieves adaptive expected
static regret against any `xStar ∈ dom.X` scaling with `D √(d S_bar_T)`. -/
theorem tpvr_adaptive_staticRegret_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} [NeZero d] (F : Filtration ℕ mΩ)
    {v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hv_adapt : ∀ t, Measurable[F (t + 1)] (v t))
    (hv_law : ∀ t, HasLaw (v t)
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) P)
    (hv_indep : ∀ t, Indep (F t) (MeasurableSpace.comap (v t) inferInstance) P)
    (dom : BcoDomain d) {L β : ℝ} (f : ℕ → SmoothConvexLoss dom.X L β) (hβ : 0 < β)
    {m : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hm_adapt : ∀ t, Measurable[F t] (m t))
    (hm_bdd : ∀ t ω, ‖m t ω‖ ≤ L) (y0 : EuclideanSpace ℝ (Fin d)) (T : ℕ)
    {xStar : EuclideanSpace ℝ (Fin d)} (hxStar : xStar ∈ dom.X) :
    let fFn := fun t ↦ (f t).fn
    let x := tpvrPlusPlay dom L β fFn m v y0
    let S := expectedPredError P (fun t ↦ (f t).grad) x m T
    let Smin := adaptiveSmin L
    let K := numPhases T
    let E_T := maxPhaseEpochs d T
    ∫ ω, staticRegret fFn (fun t ↦ x t ω) xStar T ∂P ≤
      (28 + 12 * L / (dom.r * β) + 4 * Real.sqrt (E_T : ℝ)) * dom.D *
        Real.sqrt ((d : ℝ) * (K : ℝ) * (S + 2 * (K : ℝ) * Smin)) +
      3 * L * dom.D * (K : ℝ) * (E_T : ℝ) := by
  intro fFn x S Smin K E_T
  have hL : 0 ≤ L := (f 0).nonneg_L_of_nonempty dom.nonempty
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast NeZero.one_le (n := d)
  have hd_pos : (0 : ℝ) < d := by linarith
  have hSmin_pos : 0 < Smin := adaptiveSmin_pos L
  have hf_meas : ∀ t, Measurable (f t).fn := fun t ↦ (f t).measurable_fn
  have hx_X : ∀ t ω, x t ω ∈ dom.X := fun t ω ↦ tpvrPlusPlay_mem_X dom L hβ.le fFn m v y0 t ω
  have hloss_int : ∀ t, Integrable (fun ω ↦ (f t).fn (x t ω) - (f t).fn xStar) P := fun t ↦
    Integrable.of_bound (((f t).measurable_fn.comp (meas_mono_adapt (F.le (t + 1))
      (measurable_tpvrPlusPlay F dom L β hf_meas hm_adapt hv_adapt y0 t))).sub_const
      ((f t).fn xStar)).aestronglyMeasurable (L * dom.D) (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]
        exact ((f t).abs_sub_le_of_mem hL (hx_X t ω) hxStar).trans
          (mul_le_mul_of_nonneg_left (dom.norm_sub_le_D (hx_X t ω) hxStar) hL))
  have herr_int : ∀ t, Integrable (fun ω ↦ ‖(f t).grad (x t ω) - m t ω‖ ^ 2) P := fun t ↦ by
    let _ : MeasurableSpace Ω := mΩ
    have hx0 := meas_mono_adapt (F.le (t + 1))
      (measurable_tpvrPlusPlay F dom L β hf_meas hm_adapt hv_adapt y0 t)
    have hm0 := meas_mono_adapt (F.le t) (hm_adapt t)
    refine Integrable.of_bound ((((f t).measurable_grad.comp hx0).sub hm0).norm.pow_const
      2).aestronglyMeasurable (4 * L ^ 2) (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have htri : ‖(f t).grad (x t ω) - m t ω‖ ≤ 2 * L :=
      (norm_sub_le _ _).trans (by linarith [(f t).grad_norm_le _ (hx_X t ω), hm_bdd t ω])
    exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans_eq (by ring)
  have hreg_sum : ∫ ω, staticRegret fFn (fun t ↦ x t ω) xStar T ∂P =
      ∑ k ∈ Finset.range K,
        ∫ ω, finsetStaticRegret fFn (fun t ↦ x t ω) xStar (phaseRounds T k) ∂P := by
    have hpw_eq : (fun ω ↦ staticRegret fFn (fun t ↦ x t ω) xStar T) =
        fun ω ↦ ∑ k ∈ Finset.range K,
          finsetStaticRegret fFn (fun t ↦ x t ω) xStar (phaseRounds T k) := by
      ext1 ω; exact sum_range_eq_sum_phases (fun t ↦ (f t).fn (x t ω) - (f t).fn xStar) T
    rw [hpw_eq]
    exact integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun t _ ↦ hloss_int t
  let Sbar_k : ℕ → ℝ := fun k ↦ ∫ ω, ∑ t ∈ phaseRounds T k, ‖(f t).grad (x t ω) - m t ω‖ ^ 2 ∂P
  let Λ_k : ℕ → ℝ := fun k ↦ Sbar_k k + 2 * Smin
  have hSbar_nn : ∀ k, 0 ≤ Sbar_k k :=
    fun _ ↦ integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hΛ_nn : ∀ k, 0 ≤ Λ_k k := fun k ↦ by dsimp only [Λ_k]; linarith [hSbar_nn k]
  have hS_sum : ∑ k ∈ Finset.range K, Sbar_k k = S := by
    change (∑ k ∈ Finset.range K, ∫ ω, ∑ t ∈ phaseRounds T k, ‖(f t).grad (x t ω) - m t ω‖ ^ 2 ∂P) =
      ∫ ω, predErrorSum (fun t ↦ (f t).grad) (fun t ↦ x t ω) (fun t ↦ m t ω) T ∂P
    have hpw_eq : (fun ω ↦ predErrorSum (fun t ↦ (f t).grad) (fun t ↦ x t ω) (fun t ↦ m t ω) T) =
        fun ω ↦ ∑ k ∈ Finset.range K,
          ∑ t ∈ phaseRounds T k, ‖(f t).grad (x t ω) - m t ω‖ ^ 2 := by
      ext1 ω; exact sum_range_eq_sum_phases (fun t ↦ ‖(f t).grad (x t ω) - m t ω‖ ^ 2) T
    rw [hpw_eq]
    exact (integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun t _ ↦ herr_int t).symm
  let C_coef : ℝ := 28 + 12 * L / (dom.r * β) + 4 * Real.sqrt (E_T : ℝ)
  have hC_nn : 0 ≤ C_coef := by dsimp only [C_coef]; positivity [dom.r_pos]
  have hsqrt2_le : Real.sqrt 2 ≤ 2 := by
    rw [← Real.sqrt_sq zero_le_two]; exact Real.sqrt_le_sqrt (by norm_num)
  have h1_le_sqd : 1 ≤ Real.sqrt d := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hd1
  have hper_k : ∀ k ∈ Finset.range K,
      ∫ ω, finsetStaticRegret fFn (fun t ↦ x t ω) xStar (phaseRounds T k) ∂P ≤
        C_coef * dom.D * Real.sqrt ((d : ℝ) * Λ_k k) + 3 * L * dom.D * (E_T : ℝ) := by
    intro k hk
    have hph := phase_staticRegret_le F hv_adapt hv_law hv_indep dom f hβ hm_adapt hm_bdd
      y0 T k hxStar
    dsimp only at hph
    have hH_le_T : phaseLen k ≤ T := by
      rw [phaseLen_apply]; exact two_pow_lt_of_lt_numPhases (Finset.mem_range.1 hk)
    have hM_le : maxPhaseEpochs d (phaseLen k) ≤ E_T := maxPhaseEpochs_mono_right d hH_le_T
    have hM_real : (maxPhaseEpochs d (phaseLen k) : ℝ) ≤ (E_T : ℝ) := by exact_mod_cast hM_le
    have hsq87 : Real.sqrt ((8 / 7) * Λ_k k) ≤ Real.sqrt 2 * Real.sqrt (Λ_k k) := by
      rw [← Real.sqrt_mul zero_le_two]
      exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by norm_num) (hΛ_nn k))
    have hsq_dΛ : Real.sqrt (Λ_k k) ≤ Real.sqrt ((d : ℝ) * Λ_k k) :=
      Real.sqrt_le_sqrt (le_mul_of_one_le_left (hΛ_nn k) hd1)
    have hsq_mul : Real.sqrt d * Real.sqrt (Λ_k k) = Real.sqrt ((d : ℝ) * Λ_k k) :=
      (Real.sqrt_mul hd_pos.le (Λ_k k)).symm
    have hdom_ratio : L + L * dom.D / dom.r ≤ (3 * L / (2 * dom.r)) * dom.D := by
      have h1 : (1 : ℝ) ≤ dom.D / (2 * dom.r) :=
        (one_le_div (by positivity [dom.r_pos])).2 dom.two_mul_r_le_D
      have h2 : 1 + dom.D / dom.r ≤ (3 / 2) * (dom.D / dom.r) := by
        linarith [show dom.D / (2 * dom.r) = (1 / 2) * (dom.D / dom.r) by ring]
      calc L + L * dom.D / dom.r = L * (1 + dom.D / dom.r) := by ring
        _ ≤ L * ((3 / 2) * (dom.D / dom.r)) := mul_le_mul_of_nonneg_left h2 hL
        _ = (3 * L / (2 * dom.r)) * dom.D := by ring
    have hfrac_L : 4 * (L + L * dom.D / dom.r) / ((d : ℝ) * β) ≤
        (6 * L / (dom.r * β)) * dom.D := by
      have h1 : 4 * (L + L * dom.D / dom.r) / ((d : ℝ) * β) ≤
          4 * ((3 * L / (2 * dom.r)) * dom.D) / (1 * β) :=
        div_le_div₀ (by positivity [dom.D_nonneg, dom.r_pos])
          (mul_le_mul_of_nonneg_left hdom_ratio (by norm_num)) (by positivity)
          (mul_le_mul_of_nonneg_right hd1 hβ.le)
      exact h1.trans_eq (by ring)
    have ht1 : (12 * Real.sqrt 2 * dom.D * Real.sqrt d + 2 * dom.D +
        4 * (L + L * dom.D / dom.r) / ((d : ℝ) * β)) * Real.sqrt ((8 / 7) * Λ_k k) ≤
        (28 + 12 * L / (dom.r * β)) * dom.D * Real.sqrt ((d : ℝ) * Λ_k k) := by
      have hc1 : 12 * Real.sqrt 2 * dom.D * Real.sqrt d + 2 * dom.D +
          4 * (L + L * dom.D / dom.r) / ((d : ℝ) * β) ≤
          (12 * Real.sqrt 2 + 2 + 6 * L / (dom.r * β)) * dom.D * Real.sqrt d := by
        have hD_sqd : dom.D ≤ dom.D * Real.sqrt d := le_mul_of_one_le_right dom.D_nonneg h1_le_sqd
        have hL_sqd : (6 * L / (dom.r * β)) * dom.D ≤
            (6 * L / (dom.r * β)) * dom.D * Real.sqrt d :=
          le_mul_of_one_le_right (by positivity [dom.D_nonneg, dom.r_pos]) h1_le_sqd
        linarith
      calc (12 * Real.sqrt 2 * dom.D * Real.sqrt d + 2 * dom.D +
              4 * (L + L * dom.D / dom.r) / ((d : ℝ) * β)) * Real.sqrt ((8 / 7) * Λ_k k)
          ≤ ((12 * Real.sqrt 2 + 2 + 6 * L / (dom.r * β)) * dom.D * Real.sqrt d) *
              (Real.sqrt 2 * Real.sqrt (Λ_k k)) :=
            mul_le_mul hc1 hsq87 (Real.sqrt_nonneg _) (by positivity [dom.D_nonneg, dom.r_pos])
        _ = ((12 * (Real.sqrt 2 * Real.sqrt 2) + 2 * Real.sqrt 2 +
              Real.sqrt 2 * (6 * L / (dom.r * β))) * dom.D) *
              (Real.sqrt d * Real.sqrt (Λ_k k)) := by ring
        _ ≤ ((28 + 12 * L / (dom.r * β)) * dom.D) * Real.sqrt ((d : ℝ) * Λ_k k) := by
            rw [Real.mul_self_sqrt zero_le_two, hsq_mul]
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ dom.D_nonneg)
              (Real.sqrt_nonneg _)
            have h6 : Real.sqrt 2 * (6 * L / (dom.r * β)) ≤ 12 * L / (dom.r * β) :=
              (mul_le_mul_of_nonneg_right hsqrt2_le (by positivity [dom.r_pos])).trans_eq (by ring)
            linarith
        _ = (28 + 12 * L / (dom.r * β)) * dom.D * Real.sqrt ((d : ℝ) * Λ_k k) := by ring
    have ht2 : 4 * dom.D * Real.sqrt ((maxPhaseEpochs d (phaseLen k) : ℝ) * (d : ℝ) * Λ_k k) ≤
        4 * Real.sqrt (E_T : ℝ) * dom.D * Real.sqrt ((d : ℝ) * Λ_k k) := by
      have hm : (maxPhaseEpochs d (phaseLen k) : ℝ) * (d : ℝ) * Λ_k k ≤
          (E_T : ℝ) * ((d : ℝ) * Λ_k k) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right hM_real (mul_nonneg hd_pos.le (hΛ_nn k))
      calc 4 * dom.D * Real.sqrt ((maxPhaseEpochs d (phaseLen k) : ℝ) * (d : ℝ) * Λ_k k)
          ≤ 4 * dom.D * Real.sqrt ((E_T : ℝ) * ((d : ℝ) * Λ_k k)) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hm) (by positivity [dom.D_nonneg])
        _ = 4 * Real.sqrt (E_T : ℝ) * dom.D * Real.sqrt ((d : ℝ) * Λ_k k) := by
            rw [Real.sqrt_mul (Nat.cast_nonneg E_T)]; ring
    have ht3 : 3 * L * dom.D * (maxPhaseEpochs d (phaseLen k) : ℝ) ≤ 3 * L * dom.D * (E_T : ℝ) :=
      mul_le_mul_of_nonneg_left hM_real (by positivity [dom.D_nonneg])
    have hexp_c : C_coef * dom.D * Real.sqrt ((d : ℝ) * Λ_k k) =
        (28 + 12 * L / (dom.r * β)) * dom.D * Real.sqrt ((d : ℝ) * Λ_k k) +
          4 * Real.sqrt (E_T : ℝ) * dom.D * Real.sqrt ((d : ℝ) * Λ_k k) := by
      dsimp only [C_coef]; ring
    linarith [hph]
  have hcs_phases : ∑ k ∈ Finset.range K, Real.sqrt ((d : ℝ) * Λ_k k) ≤
      Real.sqrt ((d : ℝ) * (K : ℝ) * (S + 2 * (K : ℝ) * Smin)) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range K)
      (fun _ ↦ (1 : ℝ)) (fun k ↦ Real.sqrt ((d : ℝ) * Λ_k k))
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one] at hcs
    have hsq_sum : ∑ k ∈ Finset.range K, (Real.sqrt ((d : ℝ) * Λ_k k)) ^ 2 =
        (d : ℝ) * (S + 2 * (K : ℝ) * Smin) := by
      have hcongr : ∑ k ∈ Finset.range K, (Real.sqrt ((d : ℝ) * Λ_k k)) ^ 2 =
          ∑ k ∈ Finset.range K, (d : ℝ) * (Sbar_k k + 2 * Smin) :=
        Finset.sum_congr rfl fun k _ ↦ Real.sq_sqrt (mul_nonneg hd_pos.le (hΛ_nn k))
      rw [hcongr, ← Finset.mul_sum, Finset.sum_add_distrib, hS_sum, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul]
      ring
    rw [hsq_sum] at hcs
    exact Real.le_sqrt_of_sq_le (hcs.trans_eq (by ring))
  rw [hreg_sum]
  calc ∑ k ∈ Finset.range K,
          ∫ ω, finsetStaticRegret fFn (fun t ↦ x t ω) xStar (phaseRounds T k) ∂P
      ≤ ∑ k ∈ Finset.range K,
          (C_coef * dom.D * Real.sqrt ((d : ℝ) * Λ_k k) + 3 * L * dom.D * (E_T : ℝ)) :=
        Finset.sum_le_sum hper_k
    _ = C_coef * dom.D * (∑ k ∈ Finset.range K, Real.sqrt ((d : ℝ) * Λ_k k)) +
          3 * L * dom.D * (K : ℝ) * (E_T : ℝ) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul]
        ring
    _ ≤ C_coef * dom.D * Real.sqrt ((d : ℝ) * (K : ℝ) * (S + 2 * (K : ℝ) * Smin)) +
          3 * L * dom.D * (K : ℝ) * (E_T : ℝ) := by
        have hm := mul_le_mul_of_nonneg_left hcs_phases
          (mul_nonneg hC_nn dom.D_nonneg)
        linarith

/-- **Theorem `thm:tp-vr-adaptive` (minimax phase-count form)**: expected worst-case static regret
over `u ∈ dom.X` for arbitrary `T : ℕ`. -/
theorem tpvr_adaptive_regret_phases {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} [NeZero d] (F : Filtration ℕ mΩ)
    {v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hv_adapt : ∀ t, Measurable[F (t + 1)] (v t))
    (hv_law : ∀ t, HasLaw (v t)
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) P)
    (hv_indep : ∀ t, Indep (F t) (MeasurableSpace.comap (v t) inferInstance) P)
    (dom : BcoDomain d) {L β : ℝ} (f : ℕ → SmoothConvexLoss dom.X L β) (hβ : 0 < β)
    {m : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hm_adapt : ∀ t, Measurable[F t] (m t))
    (hm_bdd : ∀ t ω, ‖m t ω‖ ≤ L) (y0 : EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    let fFn := fun t ↦ (f t).fn
    let x := tpvrPlusPlay dom L β fFn m v y0
    let S := expectedPredError P (fun t ↦ (f t).grad) x m T
    let Smin := adaptiveSmin L
    let K := numPhases T
    let E_T := maxPhaseEpochs d T
    ∫ ω, sSup ((fun u ↦ staticRegret fFn (fun t ↦ x t ω) u T) '' dom.X) ∂P ≤
      (28 + 12 * L / (dom.r * β) + 4 * Real.sqrt (E_T : ℝ)) * dom.D *
        Real.sqrt ((d : ℝ) * (K : ℝ) * (S + 2 * (K : ℝ) * Smin)) +
      3 * L * dom.D * (K : ℝ) * (E_T : ℝ) := by
  intro fFn x S Smin K E_T
  let Fsum : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦ ∑ t ∈ Finset.range T, (f t).fn u
  have hFcont : Continuous Fsum := by
    have := fun t ↦ (f t).continuous_fn
    fun_prop
  obtain ⟨xStar, hxStar, hmin⟩ := dom.isCompact.exists_isMinOn dom.nonempty hFcont.continuousOn
  have hle : ∀ ω u, u ∈ dom.X →
      staticRegret fFn (fun t ↦ x t ω) u T ≤
        staticRegret fFn (fun t ↦ x t ω) xStar T := fun ω u hu ↦ by
    change ∑ t ∈ Finset.range T, ((f t).fn (x t ω) - (f t).fn u) ≤
      ∑ t ∈ Finset.range T, ((f t).fn (x t ω) - (f t).fn xStar)
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    exact sub_le_sub_left (hmin hu) _
  have heq : ∀ ω, sSup ((fun u ↦ staticRegret fFn (fun t ↦ x t ω) u T) '' dom.X) =
      staticRegret fFn (fun t ↦ x t ω) xStar T := fun ω ↦
    le_antisymm
      (csSup_le ⟨_, xStar, hxStar, rfl⟩ fun _ ⟨u, hu, he⟩ ↦ he ▸ hle ω u hu)
      (le_csSup ⟨staticRegret fFn (fun t ↦ x t ω) xStar T,
        fun _ ⟨u, hu, he⟩ ↦ he ▸ hle ω u hu⟩ ⟨xStar, hxStar, rfl⟩)
  simp_rw [heq]
  exact tpvr_adaptive_staticRegret_le F hv_adapt hv_law hv_indep dom f hβ hm_adapt hm_bdd
    y0 T hxStar

/-- **Theorem `thm:tp-vr-adaptive` (explicit logarithmic bound)**: for any horizon `1 ≤ T`,
`TP-VR-Opt+` without prior knowledge of `T` or `S_bar_T` achieves expected minimax static regret
scaling with `D √(d S_bar_T)` up to explicit `log₂ T` and `log₂(2 d T)` factors. -/
theorem tpvr_adaptive_regret {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} [NeZero d] (F : Filtration ℕ mΩ)
    {v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hv_adapt : ∀ t, Measurable[F (t + 1)] (v t))
    (hv_law : ∀ t, HasLaw (v t)
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) P)
    (hv_indep : ∀ t, Indep (F t) (MeasurableSpace.comap (v t) inferInstance) P)
    (dom : BcoDomain d) {L β : ℝ} (f : ℕ → SmoothConvexLoss dom.X L β) (hβ : 0 < β)
    {m : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hm_adapt : ∀ t, Measurable[F t] (m t))
    (hm_bdd : ∀ t ω, ‖m t ω‖ ≤ L) (y0 : EuclideanSpace ℝ (Fin d)) {T : ℕ} (hT : 1 ≤ T) :
    let fFn := fun t ↦ (f t).fn
    let x := tpvrPlusPlay dom L β fFn m v y0
    let S := expectedPredError P (fun t ↦ (f t).grad) x m T
    let Smin := adaptiveSmin L
    let L_T := Real.log T / Real.log 2 + 1
    let L_dT := Real.log (2 * (d : ℝ) * T) / Real.log 2 + 2
    ∫ ω, sSup ((fun u ↦ staticRegret fFn (fun t ↦ x t ω) u T) '' dom.X) ∂P ≤
      (28 + 12 * L / (dom.r * β) + 4 * Real.sqrt L_dT) * dom.D *
        Real.sqrt ((d : ℝ) * L_T * (S + 2 * L_T * Smin)) +
      3 * L * dom.D * L_T * L_dT := by
  intro fFn x S Smin L_T L_dT
  have hL : 0 ≤ L := (f 0).nonneg_L_of_nonempty dom.nonempty
  have hS0 : 0 ≤ S := expectedPredError_nonneg P _ _ _ T
  have hSmin0 : 0 < Smin := adaptiveSmin_pos L
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hph := tpvr_adaptive_regret_phases F hv_adapt hv_law hv_indep dom f hβ hm_adapt hm_bdd y0 T
  dsimp only at hph
  have hK_le : (numPhases T : ℝ) ≤ L_T := numPhases_le_log hT
  have hE_le : (maxPhaseEpochs d T : ℝ) ≤ L_dT := maxPhaseEpochs_le_log (NeZero.one_le (n := d)) hT
  have hK_nn : (0 : ℝ) ≤ numPhases T := Nat.cast_nonneg _
  have hE_nn : (0 : ℝ) ≤ maxPhaseEpochs d T := Nat.cast_nonneg _
  have hLT_nn : 0 ≤ L_T := hK_nn.trans hK_le
  have hLdT_nn : 0 ≤ L_dT := hE_nn.trans hE_le
  have hcoef_le : 28 + 12 * L / (dom.r * β) + 4 * Real.sqrt (maxPhaseEpochs d T : ℝ) ≤
      28 + 12 * L / (dom.r * β) + 4 * Real.sqrt L_dT := by
    linarith [Real.sqrt_le_sqrt hE_le]
  have hinner_le : (d : ℝ) * (numPhases T : ℝ) * (S + 2 * (numPhases T : ℝ) * Smin) ≤
      (d : ℝ) * L_T * (S + 2 * L_T * Smin) := by
    have h1 : (d : ℝ) * (numPhases T : ℝ) ≤ (d : ℝ) * L_T := mul_le_mul_of_nonneg_left hK_le hd0
    have h2 : S + 2 * (numPhases T : ℝ) * Smin ≤ S + 2 * L_T * Smin := by nlinarith
    exact mul_le_mul h1 h2
      (add_nonneg hS0 (mul_nonneg (mul_nonneg zero_le_two hK_nn) hSmin0.le))
      (mul_nonneg hd0 hLT_nn)
  have ht1 : (28 + 12 * L / (dom.r * β) + 4 * Real.sqrt (maxPhaseEpochs d T : ℝ)) * dom.D *
      Real.sqrt ((d : ℝ) * (numPhases T : ℝ) * (S + 2 * (numPhases T : ℝ) * Smin)) ≤
      (28 + 12 * L / (dom.r * β) + 4 * Real.sqrt L_dT) * dom.D *
        Real.sqrt ((d : ℝ) * L_T * (S + 2 * L_T * Smin)) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hcoef_le dom.D_nonneg)
      (Real.sqrt_le_sqrt hinner_le) (Real.sqrt_nonneg _)
      (mul_nonneg (add_nonneg (by positivity [dom.r_pos])
        (mul_nonneg (by norm_num) (Real.sqrt_nonneg L_dT))) dom.D_nonneg)
  have ht2 : 3 * L * dom.D * (numPhases T : ℝ) * (maxPhaseEpochs d T : ℝ) ≤
      3 * L * dom.D * L_T * L_dT := by
    have hm : (numPhases T : ℝ) * (maxPhaseEpochs d T : ℝ) ≤ L_T * L_dT :=
      mul_le_mul hK_le hE_le hE_nn hLT_nn
    calc 3 * L * dom.D * (numPhases T : ℝ) * (maxPhaseEpochs d T : ℝ)
        = (3 * L * dom.D) * ((numPhases T : ℝ) * (maxPhaseEpochs d T : ℝ)) := by ring
      _ ≤ (3 * L * dom.D) * (L_T * L_dT) :=
          mul_le_mul_of_nonneg_left hm (by positivity [dom.D_nonneg])
      _ = 3 * L * dom.D * L_T * L_dT := by ring
  linarith

/-- Canonical `1`-Lipschitz `1`-smooth convex quadratic loss `x ↦ (1 / 2) ‖x‖ ^ 2` on
`unitBallDomain d`. -/
def quadUnitBallLoss (d : ℕ) [NeZero d] : SmoothConvexLoss (unitBallDomain d).X 1 1 where
  fn x := (1 / 2 : ℝ) * ‖x‖ ^ 2
  grad x := x
  convex := ⟨convex_closedBall 0 1, fun x _ y _ a b ha hb hab ↦ by
    simp only [smul_eq_mul]
    have h1 := norm_add_sq_real (a • x) (b • y)
    have h2 := norm_sub_sq_real x y
    simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb,
      inner_smul_left, inner_smul_right, conj_trivial] at h1
    have hlin : (a + b) * (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2) - ‖a • x + b • y‖ ^ 2 =
        a * b * ‖x - y‖ ^ 2 := by rw [h1, h2]; ring
    rw [hab, one_mul] at hlin
    linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg ‖x - y‖)]⟩
  hasFDeriv x := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have hid : ∀ h : EuclideanSpace ℝ (Fin d),
        (1 / 2 : ℝ) * ‖x + h‖ ^ 2 - (1 / 2 : ℝ) * ‖x‖ ^ 2 - (innerSL ℝ x) h =
          (1 / 2 : ℝ) * ‖h‖ ^ 2 := fun h ↦ by
      rw [norm_add_sq_real, innerSL_apply_apply]; ring
    simp_rw [hid]
    refine Asymptotics.isLittleO_iff.2 fun c hc ↦
      Filter.eventually_of_mem (Metric.ball_mem_nhds 0 (by positivity : 0 < 2 * c))
        fun h hh ↦ ?_
    rw [mem_ball_zero_iff] at hh
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    nlinarith [norm_nonneg h]
  lipschitzOn := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    have hR1 : (unitBallDomain d).R = 1 := rfl
    have hx1 : ‖x‖ ≤ 1 := by
      simpa [dist_zero_right, hR1] using
        Metric.mem_closedBall.mp ((unitBallDomain d).subset_ball hx)
    have hy1 : ‖y‖ ≤ 1 := by
      simpa [dist_zero_right, hR1] using
        Metric.mem_closedBall.mp ((unitBallDomain d).subset_ball hy)
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal 1 zero_le_one, one_mul,
      show (1 / 2 : ℝ) * ‖x‖ ^ 2 - (1 / 2 : ℝ) * ‖y‖ ^ 2 =
        ((‖x‖ + ‖y‖) / 2) * (‖x‖ - ‖y‖) by ring,
      abs_mul, abs_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le x y) (by positivity)).trans
      (by nlinarith [norm_nonneg (x - y)])
  grad_norm_le x hx := by
    have hR1 : (unitBallDomain d).R = 1 := rfl
    simpa [dist_zero_right, hR1] using
      Metric.mem_closedBall.mp ((unitBallDomain d).subset_ball hx)
  smoothOn _ _ _ _ := by simp

@[simp] lemma quadUnitBallLoss_fn (d : ℕ) [NeZero d] (x : EuclideanSpace ℝ (Fin d)) :
    (quadUnitBallLoss d).fn x = (1 / 2 : ℝ) * ‖x‖ ^ 2 := by rfl

@[simp] lemma quadUnitBallLoss_grad (d : ℕ) [NeZero d] (x : EuclideanSpace ℝ (Fin d)) :
    (quadUnitBallLoss d).grad x = x := by rfl

private lemma le_expectedPredError_of_zero {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} (F : Filtration ℕ mΩ)
    {v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hv_adapt : ∀ t, Measurable[F (t + 1)] (v t))
    (dom : BcoDomain d) {L β : ℝ} (f : ℕ → SmoothConvexLoss dom.X L β) (hβ : 0 ≤ β)
    {m : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hm_adapt : ∀ t, Measurable[F t] (m t))
    (hm_bdd : ∀ t ω, ‖m t ω‖ ≤ L) (y0 : EuclideanSpace ℝ (Fin d))
    {T : ℕ} (hT : 1 ≤ T) {c : ℝ}
    (hc : ∀ ω, c ≤ ‖(f 0).grad
      (tpvrPlusPlay dom L β (fun t ↦ (f t).fn) m v y0 0 ω) - m 0 ω‖ ^ 2) :
    c ≤ expectedPredError P (fun t ↦ (f t).grad)
      (tpvrPlusPlay dom L β (fun t ↦ (f t).fn) m v y0) m T := by
  have hL : 0 ≤ L := (f 0).nonneg_L_of_nonempty dom.nonempty
  have hf_meas : ∀ t, Measurable (f t).fn := fun t ↦ (f t).measurable_fn
  let x := tpvrPlusPlay dom L β (fun t ↦ (f t).fn) m v y0
  have hx_X : ∀ t ω, x t ω ∈ dom.X :=
    fun t ω ↦ tpvrPlusPlay_mem_X dom L hβ (fun t ↦ (f t).fn) m v y0 t ω
  have herr_int : ∀ t, Integrable (fun ω ↦ ‖(f t).grad (x t ω) - m t ω‖ ^ 2) P := fun t ↦ by
    let _ : MeasurableSpace Ω := mΩ
    have hx0 := meas_mono_adapt (F.le (t + 1))
      (measurable_tpvrPlusPlay F dom L β hf_meas hm_adapt hv_adapt y0 t)
    have hm0 := meas_mono_adapt (F.le t) (hm_adapt t)
    refine Integrable.of_bound ((((f t).measurable_grad.comp hx0).sub hm0).norm.pow_const
      2).aestronglyMeasurable (4 * L ^ 2) (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have htri : ‖(f t).grad (x t ω) - m t ω‖ ≤ 2 * L :=
      (norm_sub_le _ _).trans (by linarith [(f t).grad_norm_le _ (hx_X t ω), hm_bdd t ω])
    exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans_eq (by ring)
  have hpw : ∀ ω, c ≤ predErrorSum (fun t ↦ (f t).grad) (fun t ↦ x t ω) (fun t ↦ m t ω) T :=
    fun ω ↦ (hc ω).trans
      (Finset.single_le_sum (f := fun t ↦ ‖(f t).grad (x t ω) - m t ω‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_range.2 hT))
  have hmono := integral_mono (integrable_const c)
    (integrable_finsetSum (Finset.range T) fun t _ ↦ herr_int t) hpw
  rwa [integral_const, smul_eq_mul, probReal_univ, one_mul] at hmono

/-- Intended-domain two-phase non-vacuity witness for `tpvr_adaptive_regret` on `unitBallDomain 2`
at `T = 2` (spanning active phases `k = 0` and `k = 1`) with quadratic smooth convex losses
`f_t(x) = (1 / 2) ‖x‖^2` (`L = 1`, `β = 1`), zero prediction `m = 0`, and strictly positive
expected prediction sensitivity `S_bar_2 ≥ 1 / 4 > 0` on `sphereMeasure 2`. -/
theorem tpvr_adaptive_nonvacuous :
    let dom := unitBallDomain 2
    let f : ℕ → SmoothConvexLoss dom.X 1 1 := fun _ ↦ quadUnitBallLoss 2
    let x := tpvrPlusPlay dom 1 1 (fun t ↦ (f t).fn) (fun _ _ ↦ 0) (fun t ω ↦ ω t) 0
    let S := expectedPredError (sphereMeasure 2) (fun t ↦ (f t).grad) x (fun _ _ ↦ 0) 2
    let L_T := Real.log (2 : ℕ) / Real.log 2 + 1
    let L_dT := Real.log (2 * ((2 : ℕ) : ℝ) * (2 : ℕ)) / Real.log 2 + 2
    numPhases 2 = 2 ∧
      (phaseRounds 2 0).Nonempty ∧
      (phaseRounds 2 1).Nonempty ∧
      1 / 4 ≤ S ∧
      ∫ ω, sSup ((fun u ↦ staticRegret (fun t ↦ (f t).fn)
          (fun t ↦ x t ω) u 2) '' dom.X) ∂sphereMeasure 2 ≤
        (28 + 12 * 1 / (dom.r * 1) + 4 * Real.sqrt L_dT) * dom.D *
          Real.sqrt (((2 : ℕ) : ℝ) * L_T * (S + 2 * L_T * adaptiveSmin 1)) +
        3 * 1 * dom.D * L_T * L_dT := by
  intro dom f x S L_T L_dT
  have hK : numPhases 2 = 2 := by rw [numPhases_apply]; decide
  have hph0 : (phaseRounds 2 0).Nonempty := phaseRounds_nonempty (by rw [hK]; decide)
  have hph1 : (phaseRounds 2 1).Nonempty := phaseRounds_nonempty (by rw [hK]; decide)
  have hS_ge : (1 : ℝ) / 4 ≤ S := by
    have hr1 : dom.r = 1 := rfl
    have hδ0_eq : adaptiveDelta dom 1 (phaseLen 0)
        (phaseBudget (adaptiveSmin 1) 0) = 1 / 2 := by
      simp only [adaptiveDelta_apply, phaseLen_zero, phaseBudget_zero, adaptiveSmin_apply,
        one_pow, max_self, Real.sqrt_one, hr1]
      norm_num
    have hzero_proj : ∀ α : ℝ, dom.projShrunk α 0 = 0 := fun α ↦
      Optimization.metricProj_eq_self (dom.zero_mem_shrunkSet α)
    have hx0_sq : ∀ ω : sphereSampleSpace 2, ‖(f 0).grad (x 0 ω) - 0‖ ^ 2 = 1 / 4 := fun ω ↦ by
      have hk0 : phaseOfRound 0 = 0 := by rw [phaseOfRound_apply]; decide
      have hep0 : tpvrPlusEpoch dom 1 1 (fun t ↦ (f t).fn) (fun _ _ ↦ 0) (fun t ω ↦ ω t) 0 0 ω =
          0 := by
        rw [tpvrPlusEpoch_def, hk0]
        exact phaseRunEpoch_of_le _ _ _ _ _ phaseStart_zero.ge ω
      have haux0 : tpvrPlusAux dom 1 1 (fun t ↦ (f t).fn) (fun _ _ ↦ 0) (fun t ω ↦ ω t) 0 0 ω =
          0 := by
        rw [tpvrPlusAux_def]
        dsimp only
        rw [hk0, hep0, phaseStart_zero]
        simp only [↓reduceIte, tpvrPlusPhaseInit_zero]
        exact hzero_proj _
      have hc0 : tpvrPlusCenter dom 1 1 (fun t ↦ (f t).fn) (fun _ _ ↦ 0) (fun t ω ↦ ω t) 0 0 ω =
          0 := by
        rw [tpvrPlusCenter_def]
        dsimp only
        rw [hk0, hep0, haux0, smul_zero, sub_zero]
        exact hzero_proj _
      have hx0 : x 0 ω = (1 / 2 : ℝ) • (ω 0 : EuclideanSpace ℝ (Fin 2)) := by
        dsimp only [x]
        rw [tpvrPlusPlay_def]
        dsimp only
        rw [hk0, hep0, hc0, hδ0_eq, zero_add]
      rw [hx0]
      dsimp only [f]
      rw [quadUnitBallLoss_grad, sub_zero, norm_smul, Real.norm_eq_abs,
        norm_eq_of_mem_sphere, mul_one]
      norm_num
    exact le_expectedPredError_of_zero (sphereFiltration 2)
      (fun t ↦ measurable_eval_sphereFiltration 2 t) dom f zero_le_one
      (m := fun _ _ ↦ 0) (fun _ ↦ measurable_const) (fun _ _ ↦ by simp) 0
      (by decide : 1 ≤ 2) (fun ω ↦ (hx0_sq ω).ge)
  have hreg := tpvr_adaptive_regret (sphereFiltration 2)
    (fun t ↦ measurable_eval_sphereFiltration 2 t)
    (hasLaw_eval_sphereMeasure 2) (indep_sphereFiltration_eval 2)
    dom f one_pos (m := fun _ _ ↦ 0) (fun _ ↦ measurable_const) (fun _ _ ↦ by simp) 0
    (by decide : 1 ≤ 2)
  exact ⟨hK, hph0, hph1, hS_ge, hreg⟩

end AdaptiveRegret

end Papers.arxiv_2605_22191

end
